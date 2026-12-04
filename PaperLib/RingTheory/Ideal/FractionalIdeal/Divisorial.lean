module

public import PaperLib.RingTheory.MultiplicativeIdeal.StarOperation
public import TauCeti.RingTheory.IntegralOrder.LeftOrder

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# Residual Quotient Calculus, Multiplicator Orders, and Divisorial Closure of Fractional Ideals

Over an integral domain $R$ with fraction field $K$, this module develops the complete residual
quotient ($I / J$) and dual ($I^{-1} = 1 / I$) calculus on `FractionalIdeal R⁰ K`, the bridge
between the self-residual multiplicator fractional ideal $I / I$ and the left order
`Submodule.leftOrder` together with the Cayley–Hamilton triviality theorem $I / I = 1$ for nonzero
finitely generated fractional ideals over integrally closed domains, and extensions of the
divisorial ($v$-) closure `FractionalIdeal.vClosure` and `FractionalIdeal.IsDivisorial` from
`PaperLib.RingTheory.MultiplicativeIdeal.StarOperation` including unconditional residual
permanence, sharp dual-invertibility equivalence, Dedekind universality, and a concrete separation
witness on $\mathbb{Q}[X_0, X_1]$.

## Main declarations

- `PaperLib.FractionalIdeal.zero_div`, `PaperLib.FractionalIdeal.inv_zero`,
  `PaperLib.FractionalIdeal.mul_inv_le_div`, `PaperLib.FractionalIdeal.div_ne_zero`,
  `PaperLib.FractionalIdeal.div_eq_zero_iff`: unconditional zero, product-dual containment, and
  nonvanishing laws for residual quotients and duals of fractional ideals.
- `PaperLib.FractionalIdeal.mul_div_le`, `PaperLib.FractionalIdeal.div_mul_le`,
  `PaperLib.FractionalIdeal.le_mul_div_of_ne_zero`, `PaperLib.FractionalIdeal.div_mono_left`,
  `PaperLib.FractionalIdeal.div_antitone_right`,
  `PaperLib.FractionalIdeal.div_eq_mul_inv_of_isUnit`,
  `PaperLib.FractionalIdeal.mul_div_cancel_right_of_isUnit`,
  `PaperLib.FractionalIdeal.mul_div_cancel_left_of_isUnit`,
  `PaperLib.FractionalIdeal.isUnit_inv_of_isUnit`: evaluation, monotonicity, and invertible-ideal
  cancellation laws for $I / J$ and $I^{-1}$.
- `PaperLib.FractionalIdeal.inf_div`, `PaperLib.FractionalIdeal.div_add_of_ne_zero`,
  `PaperLib.FractionalIdeal.div_div`, `PaperLib.FractionalIdeal.div_mul_div_le`,
  `PaperLib.FractionalIdeal.spanSingleton_mul_div`,
  `PaperLib.FractionalIdeal.div_spanSingleton_mul`: lattice residuation, currying
  $(I / J) / L = I / (J L)$, composition submultiplicativity, and principal fractional ideal
  scaling laws.
- `PaperLib.FractionalIdeal.coe_div_self_eq_leftOrder`,
  `PaperLib.FractionalIdeal.mem_div_self_iff_mem_leftOrder`,
  `PaperLib.FractionalIdeal.div_self_mul_eq`, `PaperLib.FractionalIdeal.div_self_mul_self`,
  `PaperLib.FractionalIdeal.div_self_eq_one_of_isUnit`,
  `PaperLib.FractionalIdeal.div_self_eq_one_of_fg`,
  `PaperLib.FractionalIdeal.leftOrder_coeToSubmodule_eq_bot_of_fg`: identification of $I / I$ with
  `(I : Submodule R K).leftOrder`, idempotence of $I / I$, and triviality $I / I = 1$ for nonzero
  finitely generated fractional ideals over integrally closed domains.
- `PaperLib.FractionalIdeal.isClosed_vClosure_iff`,
  `PaperLib.FractionalIdeal.vClosure_eq_zero_iff`, `PaperLib.FractionalIdeal.vClosure_ne_zero`,
  `PaperLib.FractionalIdeal.mem_vClosure_iff_forall_mem_inv`,
  `PaperLib.FractionalIdeal.isDivisorial_iff_vClosure_le`,
  `PaperLib.FractionalIdeal.IsDivisorial.div`,
  `PaperLib.FractionalIdeal.IsDivisorial.spanSingleton_mul`,
  `PaperLib.FractionalIdeal.IsDivisorial.isUnit_inv_iff`,
  `PaperLib.FractionalIdeal.isDivisorial_of_isDedekindDomain`: closed-set bridge, nonvanishing,
  dual membership, unconditional residual permanence, sharp dual-invertibility criterion, and
  Dedekind universality extending `FractionalIdeal.vClosure` and `FractionalIdeal.IsDivisorial`.
- `PaperLib.FractionalIdeal.exists_ne_zero_ne_one_isDivisorial_int`,
  `PaperLib.FractionalIdeal.mvPolyOriginIdeal`, `PaperLib.FractionalIdeal.mvPolyOriginIdeal_def`,
  `PaperLib.FractionalIdeal.mvPolyOriginIdeal_fg`,
  `PaperLib.FractionalIdeal.mvPolyOriginIdeal_ne_bot`,
  `PaperLib.FractionalIdeal.mvPolyOriginIdeal_ne_top`,
  `PaperLib.FractionalIdeal.inv_coeIdeal_mvPolyOriginIdeal`,
  `PaperLib.FractionalIdeal.vClosure_coeIdeal_mvPolyOriginIdeal`,
  `PaperLib.FractionalIdeal.not_isDivisorial_coeIdeal_mvPolyOriginIdeal`,
  `PaperLib.FractionalIdeal.not_isUnit_coeIdeal_mvPolyOriginIdeal`,
  `PaperLib.FractionalIdeal.exists_fg_not_isDivisorial_and_isUnit_inv`: nontrivial divisorial
  witness over $\mathbb{Z}$ and non-divisorial, non-invertible maximal ideal $(X_0, X_1)$ of
  $\mathbb{Q}[X_0, X_1]$ whose dual is $1$.
-/

public section

open scoped nonZeroDivisors

namespace PaperLib.FractionalIdeal

open _root_.FractionalIdeal

/-! ### Residual Quotient and Dual Calculus -/

section ResidualCalculus

variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The residual quotient of the zero fractional ideal by any fractional ideal $J$ is zero. -/
@[simp]
theorem zero_div (J : FractionalIdeal R⁰ K) : (0 : FractionalIdeal R⁰ K) / J = 0 := by
  by_cases hJ : J = 0
  · rw [hJ, _root_.FractionalIdeal.div_zero]
  · rw [eq_zero_iff]
    intro x hx
    obtain ⟨r, hr0, hrJ⟩ := exists_ne_zero_mem_isInteger hJ
    have hmul : x * algebraMap R K r = 0 :=
      (mem_zero_iff R⁰).mp ((mem_div_iff_of_ne_zero hJ).mp hx _ hrJ)
    have hrK : algebraMap R K r ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr0
    exact (mul_eq_zero.mp hmul).resolve_right hrK

/-- The dual of the zero fractional ideal is zero. -/
@[simp]
theorem inv_zero : (0 : FractionalIdeal R⁰ K)⁻¹ = 0 :=
  inv_zero' K

/-- For any fractional ideals $I$ and $J$, the product $I J^{-1}$ is contained in the residual
quotient $I / J$. -/
theorem mul_inv_le_div (I J : FractionalIdeal R⁰ K) : I * J⁻¹ ≤ I / J := by
  by_cases hJ : J = 0
  · simp [hJ]
  · rw [le_div_iff_mul_le hJ, mul_assoc, mul_comm J⁻¹ J, inv_eq]
    calc
      I * (J * (1 / J)) ≤ I * 1 := by gcongr; exact mul_one_div_le_one
      _ = I := mul_one I

/-- The residual quotient $I / J$ of two nonzero fractional ideals $I$ and $J$ over an integral
domain is nonzero. -/
theorem div_ne_zero {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0) : I / J ≠ 0 := by
  have hmul : I * J⁻¹ ≠ 0 := mul_ne_zero hI (inv_ne_zero hJ)
  exact fun h ↦ hmul (nonpos_iff_eq_zero.mp (h ▸ mul_inv_le_div I J))

/-- A residual quotient $I / J$ of fractional ideals vanishes if and only if $I = 0$ or
$J = 0$. -/
@[simp]
theorem div_eq_zero_iff {I J : FractionalIdeal R⁰ K} : I / J = 0 ↔ I = 0 ∨ J = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    exact div_ne_zero hne.1 hne.2 h
  · rintro (rfl | rfl)
    · exact zero_div J
    · exact div_zero

/-- Right evaluation inequality $(I / J) J \le I$ for residual quotients of fractional ideals,
holding unconditionally for all $I$ and $J$. -/
theorem mul_div_le (I J : FractionalIdeal R⁰ K) : (I / J) * J ≤ I := by
  by_cases hJ : J = 0
  · simp [hJ]
  · exact (le_div_iff_mul_le hJ).mp le_rfl

/-- Left evaluation inequality $J (I / J) \le I$ for residual quotients of fractional ideals,
holding unconditionally for all $I$ and $J$. -/
theorem div_mul_le (I J : FractionalIdeal R⁰ K) : J * (I / J) ≤ I := by
  rw [mul_comm]
  exact mul_div_le I J

/-- Unit of the residuation adjunction: $I \le (I J) / J$ whenever $J \ne 0$. -/
theorem le_mul_div_of_ne_zero (I : FractionalIdeal R⁰ K) {J : FractionalIdeal R⁰ K} (hJ : J ≠ 0) :
    I ≤ (I * J) / J :=
  (le_div_iff_mul_le hJ).mpr le_rfl

/-- Residual quotient $I / J$ is covariant in the numerator $I$ for every fractional ideal $J$. -/
theorem div_mono_left {I₁ I₂ : FractionalIdeal R⁰ K} (h : I₁ ≤ I₂) (J : FractionalIdeal R⁰ K) :
    I₁ / J ≤ I₂ / J := by
  by_cases hJ : J = 0
  · simp [hJ]
  · exact (le_div_iff_mul_le hJ).mpr ((mul_div_le I₁ J).trans h)

/-- Residual quotient $I / J$ is contravariant in nonzero denominators: if $0 \ne J_1 \le J_2$,
then $I / J_2 \le I / J_1$. -/
theorem div_antitone_right (I : FractionalIdeal R⁰ K) {J₁ J₂ : FractionalIdeal R⁰ K}
    (hJ₁ : J₁ ≠ 0) (h : J₁ ≤ J₂) : I / J₂ ≤ I / J₁ := by
  rw [le_div_iff_mul_le hJ₁]
  calc
    (I / J₂) * J₁ ≤ (I / J₂) * J₂ := by gcongr
    _ ≤ I := mul_div_le I J₂

/-- When $J$ is an invertible fractional ideal (`IsUnit J`), the residual quotient $I / J$ agrees
with the product $I J^{-1}$. -/
theorem div_eq_mul_inv_of_isUnit (I : FractionalIdeal R⁰ K) {J : FractionalIdeal R⁰ K}
    (hJ : IsUnit J) : I / J = I * J⁻¹ := by
  have hJinv : J * J⁻¹ = 1 := (mul_inv_cancel_iff_isUnit K).mpr hJ
  refine le_antisymm ?_ (mul_inv_le_div I J)
  calc
    I / J = (I / J) * (J * J⁻¹) := by rw [hJinv, mul_one]
    _ = ((I / J) * J) * J⁻¹ := (mul_assoc _ _ _).symm
    _ ≤ I * J⁻¹ := by gcongr; exact mul_div_le I J

/-- Multiplying a fractional ideal $I$ on the right by an invertible fractional ideal $J$ and
taking the residual quotient by $J$ recovers $I$. -/
theorem mul_div_cancel_right_of_isUnit (I : FractionalIdeal R⁰ K) {J : FractionalIdeal R⁰ K}
    (hJ : IsUnit J) : (I * J) / J = I := by
  rw [div_eq_mul_inv_of_isUnit _ hJ, mul_assoc, (mul_inv_cancel_iff_isUnit K).mpr hJ, mul_one]

/-- Multiplying a fractional ideal $I$ on the left by an invertible fractional ideal $J$ and
taking the residual quotient by $J$ recovers $I$. -/
theorem mul_div_cancel_left_of_isUnit {J : FractionalIdeal R⁰ K} (hJ : IsUnit J)
    (I : FractionalIdeal R⁰ K) : (J * I) / J = I := by
  rw [mul_comm J I, mul_div_cancel_right_of_isUnit I hJ]

/-- The dual $I^{-1}$ of an invertible fractional ideal $I$ is again invertible. -/
theorem isUnit_inv_of_isUnit {I : FractionalIdeal R⁰ K} (hI : IsUnit I) : IsUnit I⁻¹ := by
  have h : I⁻¹ * I = 1 := by rw [mul_comm, (mul_inv_cancel_iff_isUnit K).mpr hI]
  exact .of_mul_eq_one I h

/-- Residual quotient preserves binary intersections in the numerator unconditionally:
$(I_1 \sqcap I_2) / J = (I_1 / J) \sqcap (I_2 / J)$. -/
theorem inf_div (I₁ I₂ J : FractionalIdeal R⁰ K) :
    (I₁ ⊓ I₂) / J = (I₁ / J) ⊓ (I₂ / J) := by
  by_cases hJ : J = 0
  · simp [hJ]
  · refine le_antisymm (le_inf (div_mono_left inf_le_left J) (div_mono_left inf_le_right J)) ?_
    rw [le_div_iff_mul_le hJ]
    refine le_inf ?_ ?_
    · calc
        (I₁ / J ⊓ I₂ / J) * J ≤ (I₁ / J) * J := by gcongr; exact inf_le_left
        _ ≤ I₁ := mul_div_le I₁ J
    · calc
        (I₁ / J ⊓ I₂ / J) * J ≤ (I₂ / J) * J := by gcongr; exact inf_le_right
        _ ≤ I₂ := mul_div_le I₂ J

/-- Residual quotient converts sums of nonzero denominators into intersections:
$I / (J_1 + J_2) = (I / J_1) \sqcap (I / J_2)$ when $J_1 \ne 0$ and $J_2 \ne 0$. -/
theorem div_add_of_ne_zero (I : FractionalIdeal R⁰ K) {J₁ J₂ : FractionalIdeal R⁰ K}
    (hJ₁ : J₁ ≠ 0) (hJ₂ : J₂ ≠ 0) : I / (J₁ + J₂) = (I / J₁) ⊓ (I / J₂) := by
  have hJ₁₂ : J₁ + J₂ ≠ 0 := fun h ↦ hJ₁ (nonpos_iff_eq_zero.mp (h ▸ le_self_add))
  refine le_antisymm
    (le_inf (div_antitone_right I hJ₁ le_self_add) (div_antitone_right I hJ₂ le_add_self)) ?_
  rw [le_div_iff_mul_le hJ₁₂, mul_add, ← sup_eq_add]
  refine sup_le ?_ ?_
  · calc
      (I / J₁ ⊓ I / J₂) * J₁ ≤ (I / J₁) * J₁ := by gcongr; exact inf_le_left
      _ ≤ I := mul_div_le I J₁
  · calc
      (I / J₁ ⊓ I / J₂) * J₂ ≤ (I / J₂) * J₂ := by gcongr; exact inf_le_right
      _ ≤ I := mul_div_le I J₂

/-- Unconditional currying identity $(I / J) / L = I / (J L)$ for fractional ideals over an
integral domain. -/
theorem div_div (I J L : FractionalIdeal R⁰ K) : (I / J) / L = I / (J * L) := by
  by_cases hL : L = 0
  · simp [hL]
  by_cases hJ : J = 0
  · simp [hJ]
  have hJL : J * L ≠ 0 := mul_ne_zero hJ hL
  refine le_antisymm ?_ ?_
  · rw [le_div_iff_mul_le hJL, mul_comm J L, ← mul_assoc]
    exact (le_div_iff_mul_le hJ).mp ((le_div_iff_mul_le hL).mp le_rfl)
  · rw [le_div_iff_mul_le hL, le_div_iff_mul_le hJ, mul_assoc, mul_comm L J]
    exact mul_div_le I (J * L)

/-- Submultiplicative composition law $(I / J)(J / L) \le I / L$ for residual quotients of
fractional ideals, holding unconditionally for all $I, J, L$. -/
theorem div_mul_div_le (I J L : FractionalIdeal R⁰ K) : (I / J) * (J / L) ≤ I / L := by
  by_cases hL : L = 0
  · simp [hL]
  by_cases hJ : J = 0
  · simp [hJ]
  rw [le_div_iff_mul_le hL, mul_assoc]
  calc
    (I / J) * ((J / L) * L) ≤ (I / J) * J := by gcongr; exact mul_div_le J L
    _ ≤ I := mul_div_le I J

private lemma spanSingleton_mul_div_ge (a : K) (I J : FractionalIdeal R⁰ K) :
    spanSingleton R⁰ a * (I / J) ≤ (spanSingleton R⁰ a * I) / J := by
  by_cases hJ : J = 0
  · simp [hJ]
  · rw [le_div_iff_mul_le hJ, mul_assoc]
    gcongr
    exact mul_div_le I J

/-- Scaling the numerator of a residual quotient by a principal fractional ideal `(a)` pulls out
unconditionally: $((a) I) / J = (a) (I / J)$. -/
theorem spanSingleton_mul_div (a : K) (I J : FractionalIdeal R⁰ K) :
    (spanSingleton R⁰ a * I) / J = spanSingleton R⁰ a * (I / J) := by
  by_cases ha : a = 0
  · simp [ha]
  refine le_antisymm ?_ (spanSingleton_mul_div_ge a I J)
  have hinv : spanSingleton R⁰ a⁻¹ * ((spanSingleton R⁰ a * I) / J) ≤ I / J := by
    calc
      spanSingleton R⁰ a⁻¹ * ((spanSingleton R⁰ a * I) / J)
        ≤ (spanSingleton R⁰ a⁻¹ * (spanSingleton R⁰ a * I)) / J :=
          spanSingleton_mul_div_ge a⁻¹ (spanSingleton R⁰ a * I) J
      _ = I / J := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  calc
    (spanSingleton R⁰ a * I) / J
      = spanSingleton R⁰ a * (spanSingleton R⁰ a⁻¹ * ((spanSingleton R⁰ a * I) / J)) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
    _ ≤ spanSingleton R⁰ a * (I / J) := by gcongr

/-- Scaling the denominator of a residual quotient by a principal fractional ideal `(a)` pulls out
as `(a⁻¹)` unconditionally: $I / ((a) J) = (a^{-1}) (I / J)$. -/
theorem div_spanSingleton_mul (a : K) (I J : FractionalIdeal R⁰ K) :
    I / (spanSingleton R⁰ a * J) = spanSingleton R⁰ a⁻¹ * (I / J) := by
  rw [mul_comm, ← div_div, div_spanSingleton]

end ResidualCalculus

/-! ### Multiplicator Ring $I / I$, Left Order Bridge, and Cayley–Hamilton Triviality -/

section Multiplicator

variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- For a nonzero fractional ideal $I$, the underlying $R$-submodule of the self-residual
multiplicator fractional ideal $I / I$ coincides with the left order `(I : Submodule R K).leftOrder`
viewed as an $R$-submodule of $K$. -/
theorem coe_div_self_eq_leftOrder {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ((I / I : FractionalIdeal R⁰ K) : Submodule R K) =
      (I : Submodule R K).leftOrder.toSubmodule := by
  ext x
  rw [coeToSubmodule_div hI, Submodule.mem_div_iff_forall_mul_mem, Subalgebra.mem_toSubmodule,
    Submodule.mem_leftOrder_iff]

/-- For a nonzero fractional ideal $I$, an element $x \in K$ belongs to $I / I$ if and only if $x$
belongs to the left order `(I : Submodule R K).leftOrder`. -/
theorem mem_div_self_iff_mem_leftOrder {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {x : K} :
    x ∈ I / I ↔ x ∈ (I : Submodule R K).leftOrder := by
  rw [← mem_coeToSubmodule, coe_div_self_eq_leftOrder hI, Subalgebra.mem_toSubmodule]

private lemma one_le_div_self_of_ne_zero {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) : 1 ≤ I / I := by
  rw [le_div_iff_mul_le hI, one_mul]

/-- Acting on $I$ by its self-residual multiplicator $I / I$ reproduces $I$ for every fractional
ideal $I$ (including $I = 0$). -/
theorem div_self_mul_eq (I : FractionalIdeal R⁰ K) : (I / I) * I = I := by
  by_cases hI : I = 0
  · simp [hI]
  · refine le_antisymm (mul_div_le I I) ?_
    calc
      I = 1 * I := (one_mul I).symm
      _ ≤ (I / I) * I := by gcongr; exact one_le_div_self_of_ne_zero hI

/-- The self-residual multiplicator $I / I$ is idempotent under fractional ideal multiplication for
every fractional ideal $I$ (including $I = 0$). -/
theorem div_self_mul_self (I : FractionalIdeal R⁰ K) : (I / I) * (I / I) = I / I := by
  by_cases hI : I = 0
  · simp [hI]
  · refine le_antisymm (div_mul_div_le I I I) ?_
    calc
      I / I = 1 * (I / I) := (one_mul _).symm
      _ ≤ (I / I) * (I / I) := by gcongr; exact one_le_div_self_of_ne_zero hI

/-- Every invertible fractional ideal $I$ has trivial multiplicator ring $I / I = 1$. -/
theorem div_self_eq_one_of_isUnit {I : FractionalIdeal R⁰ K} (hI : IsUnit I) : I / I = 1 := by
  rw [div_eq_mul_inv_of_isUnit I hI, (mul_inv_cancel_iff_isUnit K).mpr hI]

/-- Over an integrally closed domain $R$, every nonzero finitely generated fractional ideal $I$ has
trivial multiplicator fractional ideal $I / I = 1$ by the Cayley–Hamilton determinant trick. -/
theorem div_self_eq_one_of_fg [IsIntegrallyClosed R] {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (hfg : (I : Submodule R K).FG) : I / I = 1 := by
  refine le_antisymm (fun x hx ↦ ?_) (one_le_div_self_of_ne_zero hI)
  have hN : (I : Submodule R K) ≠ ⊥ := by
    rwa [ne_eq, ← coeToSubmodule_zero, coeToSubmodule_inj]
  have hint : IsIntegral R x :=
    isIntegral_of_smul_mem_submodule (I : Submodule R K) hN hfg x fun y hy ↦ by
      simpa only [smul_eq_mul, mem_coeToSubmodule] using (mem_div_iff_of_ne_zero hI).mp hx y hy
  exact (mem_one_iff R⁰).mpr (IsIntegrallyClosed.isIntegral_iff.mp hint)

/-- Over an integrally closed domain $R$, the left order `(I : Submodule R K).leftOrder` of any
nonzero finitely generated fractional ideal $I$ is the base $R$-subalgebra $\bot$ of $K$. -/
theorem leftOrder_coeToSubmodule_eq_bot_of_fg [IsIntegrallyClosed R] {I : FractionalIdeal R⁰ K}
    (hI : I ≠ 0) (hfg : (I : Submodule R K).FG) :
    (I : Submodule R K).leftOrder = ⊥ := by
  apply Subalgebra.toSubmodule_injective
  rw [← coe_div_self_eq_leftOrder hI, div_self_eq_one_of_fg hI hfg, coeToSubmodule_one,
    Algebra.toSubmodule_bot]

end Multiplicator

/-! ### Divisorial Closure Extensions and Dedekind Universality -/

section Divisorial

variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Closedness for `FractionalIdeal.vClosure R K` coincides with `FractionalIdeal.IsDivisorial`. -/
theorem isClosed_vClosure_iff {I : FractionalIdeal R⁰ K} :
    (vClosure R K).IsClosed I ↔ I.IsDivisorial := by
  rw [ClosureOperator.isClosed_iff, isDivisorial_iff_vClosure_eq]
  rfl

/-- The divisorial closure `vClosure R K I` vanishes if and only if $I$ vanishes. -/
@[grind =]
theorem vClosure_eq_zero_iff {I : FractionalIdeal R⁰ K} :
    vClosure R K I = 0 ↔ I = 0 := by
  rw [vClosure_apply, inv_eq_zero_iff, inv_eq_zero_iff]

/-- The divisorial closure `vClosure R K I` of a nonzero fractional ideal $I$ is nonzero. -/
theorem vClosure_ne_zero {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) : vClosure R K I ≠ 0 :=
  mt vClosure_eq_zero_iff.mp hI

/-- Elementwise dual characterization of the divisorial closure of a nonzero fractional ideal $I$:
an element $x \in K$ lies in `vClosure R K I` if and only if $y x \in 1$ for every $y \in I^{-1}$.
-/
theorem mem_vClosure_iff_forall_mem_inv {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {x : K} :
    x ∈ vClosure R K I ↔ ∀ y ∈ I⁻¹, y * x ∈ (1 : FractionalIdeal R⁰ K) := by
  rw [vClosure_apply, mem_inv_iff (inv_ne_zero hI)]
  exact forall₂_congr fun y _ ↦ by rw [mul_comm]

/-- A fractional ideal $I$ is divisorial if and only if `vClosure R K I ≤ I`. -/
theorem isDivisorial_iff_vClosure_le {I : FractionalIdeal R⁰ K} :
    I.IsDivisorial ↔ vClosure R K I ≤ I := by
  rw [← isClosed_vClosure_iff, ClosureOperator.isClosed_iff_closure_le]

/-- Any residual quotient $I / J$ with divisorial numerator $I$ is divisorial unconditionally for
all fractional ideals $J$ (including $J = 0$). -/
theorem IsDivisorial.div {I : FractionalIdeal R⁰ K} (hI : I.IsDivisorial)
    (J : FractionalIdeal R⁰ K) : (I / J).IsDivisorial := by
  have hIJ : I / J = (I⁻¹ * J)⁻¹ := by
    nth_rw 1 [← isDivisorial_iff.mp hI]
    rw [inv_eq, div_div, ← inv_eq]
  rw [hIJ]
  exact isDivisorial_inv (I⁻¹ * J)

/-- Scaling a divisorial fractional ideal $I$ by any principal fractional ideal `(a)` yields a
divisorial fractional ideal. -/
theorem IsDivisorial.spanSingleton_mul {I : FractionalIdeal R⁰ K} (hI : I.IsDivisorial) (a : K) :
    (spanSingleton R⁰ a * I).IsDivisorial := by
  rw [isDivisorial_iff_vClosure_eq, vClosure_spanSingleton_mul,
    isDivisorial_iff_vClosure_eq.mp hI]

/-- For a divisorial fractional ideal $I$, the dual $I^{-1}$ is invertible if and only if $I$
itself is invertible. -/
theorem IsDivisorial.isUnit_inv_iff {I : FractionalIdeal R⁰ K} (hI : I.IsDivisorial) :
    IsUnit I⁻¹ ↔ IsUnit I := by
  refine ⟨fun hinv ↦ ?_, isUnit_inv_of_isUnit⟩
  have hdiv : IsUnit (I⁻¹)⁻¹ := isUnit_inv_of_isUnit hinv
  rwa [isDivisorial_iff.mp hI] at hdiv

end Divisorial

section DedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Over a Dedekind domain $R$, every fractional ideal $I$ in a fraction field $K$ is
divisorial. -/
theorem isDivisorial_of_isDedekindDomain (I : FractionalIdeal R⁰ K) : I.IsDivisorial := by
  by_cases hI : I = 0
  · rw [hI]
    exact isDivisorial_zero
  · exact ((mul_inv_cancel_iff_isUnit K).mp
      (isDedekindDomain_iff_mul_inv_cancel.mp ‹_› I hI)).isDivisorial

end DedekindDomain

/-! ### Non-Vacuity and Bivariate Polynomial Separation Witnesses -/

section SeparationWitnesses

/-- Concrete nontrivial witness over $\mathbb{Z}$: the principal fractional ideal $2\mathbb{Z}$ in
$\mathbb{Q}$ is nonzero, distinct from $\mathbb{Z}$, and divisorial. -/
theorem exists_ne_zero_ne_one_isDivisorial_int :
    ∃ I : FractionalIdeal ℤ⁰ ℚ, I ≠ 0 ∧ I ≠ 1 ∧ I.IsDivisorial := by
  refine ⟨spanSingleton ℤ⁰ (2 : ℚ), spanSingleton_ne_zero_iff.mpr (by norm_num), ?_,
    isDivisorial_spanSingleton 2⟩
  intro h1
  have hmem : (1 : ℚ) ∈ spanSingleton ℤ⁰ (2 : ℚ) := by
    rw [h1]
    exact one_mem_one ℤ⁰
  obtain ⟨z, hz⟩ := (mem_spanSingleton ℤ⁰).mp hmem
  have hz' : (z : ℚ) * 2 = 1 := by simpa [zsmul_eq_mul] using hz
  have hz_int : z * 2 = 1 := by exact_mod_cast hz'
  omega

/-- The maximal origin ideal $(X_0, X_1)$ in the two-variable polynomial ring
$\mathbb{Q}[X_0, X_1]$, serving as the canonical finitely generated non-divisorial, non-invertible
integral ideal over an integrally closed Noetherian UFD of Krull dimension $2$. -/
noncomputable def mvPolyOriginIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- Explicit unfolding equation for `PaperLib.FractionalIdeal.mvPolyOriginIdeal`. -/
theorem mvPolyOriginIdeal_def :
    mvPolyOriginIdeal = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
  rfl

/-- The origin ideal $(X_0, X_1)$ of $\mathbb{Q}[X_0, X_1]$ is finitely generated. -/
theorem mvPolyOriginIdeal_fg : mvPolyOriginIdeal.FG :=
  ⟨{MvPolynomial.X 0, MvPolynomial.X 1}, by simp [mvPolyOriginIdeal_def]⟩

/-- The origin ideal $(X_0, X_1)$ of $\mathbb{Q}[X_0, X_1]$ is nonzero. -/
theorem mvPolyOriginIdeal_ne_bot : mvPolyOriginIdeal ≠ ⊥ := by
  rw [mvPolyOriginIdeal_def, ne_eq, Ideal.span_eq_bot]
  intro h
  exact MvPolynomial.X_ne_zero (0 : Fin 2) (h _ (Set.mem_insert _ _))

/-- The origin ideal $(X_0, X_1)$ of $\mathbb{Q}[X_0, X_1]$ is a proper ideal. -/
theorem mvPolyOriginIdeal_ne_top : mvPolyOriginIdeal ≠ ⊤ := by
  rw [mvPolyOriginIdeal_def, ne_eq, Ideal.eq_top_iff_one]
  intro h1
  have h0 : ∀ p ∈ Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℚ)),
      MvPolynomial.constantCoeff p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (map_zero _)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro _ (rfl | rfl) <;> simp
  have h10 : (1 : ℚ) = 0 := by simpa using h0 1 h1
  exact one_ne_zero h10

/-- Viewed as a fractional ideal in any fraction field $K$ of $\mathbb{Q}[X_0, X_1]$, the dual of
the origin ideal $(X_0, X_1)$ is $1$ because coprime indeterminates $X_0, X_1$ admit no common
nonconstant denominator. -/
@[grind =]
theorem inv_coeIdeal_mvPolyOriginIdeal {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] :
    (mvPolyOriginIdeal : FractionalIdeal (MvPolynomial (Fin 2) ℚ)⁰ K)⁻¹ = 1 := by
  set R := MvPolynomial (Fin 2) ℚ
  have hI0 : (mvPolyOriginIdeal : FractionalIdeal R⁰ K) ≠ 0 :=
    coeIdeal_ne_zero.mpr mvPolyOriginIdeal_ne_bot
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [mem_inv_iff hI0] at hx
    have hX0 : algebraMap R K (MvPolynomial.X 0) ∈ (mvPolyOriginIdeal : FractionalIdeal R⁰ K) :=
      mem_coeIdeal_of_mem R⁰ (Ideal.subset_span (Set.mem_insert _ _))
    have hX1 : algebraMap R K (MvPolynomial.X 1) ∈ (mvPolyOriginIdeal : FractionalIdeal R⁰ K) :=
      mem_coeIdeal_of_mem R⁰ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    obtain ⟨f, hf⟩ := (mem_one_iff R⁰).mp (hx _ hX0)
    obtain ⟨g, hg⟩ := (mem_one_iff R⁰).mp (hx _ hX1)
    have hfg : f * MvPolynomial.X 1 = g * MvPolynomial.X 0 := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_mul, hf, hg, mul_right_comm]
    have hdvd : (MvPolynomial.X 0 : R) ∣ f * MvPolynomial.X 1 :=
      ⟨g, by rw [hfg, mul_comm]⟩
    have hnot : ¬ ((MvPolynomial.X 0 : R) ∣ MvPolynomial.X 1) := by
      rw [MvPolynomial.X_dvd_X]
      decide
    obtain ⟨q, rfl⟩ := (MvPolynomial.X_dvd_mul_iff.mp hdvd).resolve_right hnot
    have hX0_ne : algebraMap R K (MvPolynomial.X 0) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (MvPolynomial.X_ne_zero 0)
    have hxq : x = algebraMap R K q := by
      apply mul_right_cancel₀ hX0_ne
      rw [← hf, map_mul, mul_comm]
    exact (mem_one_iff R⁰).mpr ⟨q, hxq.symm⟩
  · rw [_root_.FractionalIdeal.one_le]
    exact one_mem_inv_coeIdeal mvPolyOriginIdeal_ne_bot

/-- The divisorial closure of the origin ideal $(X_0, X_1)$ in $\mathbb{Q}[X_0, X_1]$ is the unit
fractional ideal $1$. -/
@[grind =]
theorem vClosure_coeIdeal_mvPolyOriginIdeal {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] :
    vClosure (MvPolynomial (Fin 2) ℚ) K
      (mvPolyOriginIdeal : FractionalIdeal (MvPolynomial (Fin 2) ℚ)⁰ K) = 1 := by
  rw [vClosure_apply, inv_coeIdeal_mvPolyOriginIdeal, inv_one]

/-- The origin ideal $(X_0, X_1)$ of $\mathbb{Q}[X_0, X_1]$ is not divisorial as a fractional ideal
in any fraction field $K$. -/
theorem not_isDivisorial_coeIdeal_mvPolyOriginIdeal {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] :
    ¬ (mvPolyOriginIdeal : FractionalIdeal (MvPolynomial (Fin 2) ℚ)⁰ K).IsDivisorial := by
  rw [isDivisorial_iff_vClosure_eq, vClosure_coeIdeal_mvPolyOriginIdeal, eq_comm, coeIdeal_eq_one,
    Ideal.one_eq_top]
  exact mvPolyOriginIdeal_ne_top

/-- The origin ideal $(X_0, X_1)$ of $\mathbb{Q}[X_0, X_1]$ is not invertible as a fractional ideal
in any fraction field $K$. -/
theorem not_isUnit_coeIdeal_mvPolyOriginIdeal {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] :
    ¬ IsUnit (mvPolyOriginIdeal : FractionalIdeal (MvPolynomial (Fin 2) ℚ)⁰ K) :=
  fun h ↦ not_isDivisorial_coeIdeal_mvPolyOriginIdeal h.isDivisorial

/-- Separation witness over the $2$-dimensional integrally closed UFD $\mathbb{Q}[X_0, X_1]$: there
exists a nonzero finitely generated fractional ideal $I$ that is neither divisorial nor invertible,
even though its dual $I^{-1} = 1$ is invertible (showing in particular that the divisorial
hypothesis in `PaperLib.FractionalIdeal.IsDivisorial.isUnit_inv_iff` cannot be dropped). -/
theorem exists_fg_not_isDivisorial_and_isUnit_inv :
    ∃ I : FractionalIdeal (MvPolynomial (Fin 2) ℚ)⁰ (FractionRing (MvPolynomial (Fin 2) ℚ)),
      I ≠ 0 ∧
        (I : Submodule (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))).FG ∧
        ¬ I.IsDivisorial ∧ IsUnit I⁻¹ ∧ ¬ IsUnit I := by
  set R := MvPolynomial (Fin 2) ℚ
  set K := FractionRing R
  refine ⟨(mvPolyOriginIdeal : FractionalIdeal R⁰ K),
    coeIdeal_ne_zero.mpr mvPolyOriginIdeal_ne_bot,
    (coeIdeal_fg R⁰ (IsFractionRing.injective R K) mvPolyOriginIdeal).mpr mvPolyOriginIdeal_fg,
    not_isDivisorial_coeIdeal_mvPolyOriginIdeal,
    by rw [inv_coeIdeal_mvPolyOriginIdeal]; exact isUnit_one,
    not_isUnit_coeIdeal_mvPolyOriginIdeal⟩

end SeparationWitnesses

end PaperLib.FractionalIdeal
