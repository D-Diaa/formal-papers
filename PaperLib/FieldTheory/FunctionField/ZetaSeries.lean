module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hasse–Weil Zeta Series and $L$-Polynomial of an Algebraic Function Field

This module develops the effective divisor counts $A_n$, the formal Hasse–Weil zeta series
$Z_{F/k}(T) = \sum_{n \ge 0} A_n T^n \in \mathbb{Z}\llbracket T \rrbracket$, the cleared series
$(1 - T)(1 - q T) Z_{F/k}(T)$, and the numerator $L$-polynomial
$P_1(F/k, T) = L_{F/k}(T) \in \mathbb{Z}[T]$ of an algebraic function field $F/k$ over a finite
exact constant field $k$ of cardinality $q = |k|$.

## Main definitions

- `PaperLib.FunctionField.effectiveDivisorsOfDegree`: the set of effective divisors of degree $n$.
- `PaperLib.FunctionField.effectiveDivisorCount`: the count $A_n$ of effective divisors of
  degree $n$.
- `PaperLib.FunctionField.classDim`: the Riemann–Roch dimension $\dim \mathcal{L}(c)$ descended
  to the divisor class group.
- `PaperLib.FunctionField.projectivizationEquivCompleteLinearSystem`: the bijection
  $\mathbb{P}_k(\mathcal{L}(A)) \simeq |A|$ over an exact constant field $k$.
- `PaperLib.FunctionField.zetaSeries`: the formal power series
  $Z_{F/k}(T) = \sum_{n \ge 0} A_n T^n \in \mathbb{Z}\llbracket T \rrbracket$.
- `PaperLib.FunctionField.clearedZetaSeries`: $(1 - T)(1 - q T) Z_{F/k}(T)$.
- `PaperLib.FunctionField.zetaPolynomial`: the degree-$2g$ truncation
  $L_{F/k}(T) \in \mathbb{Z}[T]$.

## Main results

- `PaperLib.FunctionField.effectiveDivisorCount_zero`: $A_0 = 1$.
- `PaperLib.FunctionField.effectiveDivisorCount_one`: $A_1 = \#\{P \mid \deg P = 1\}$.
- `PaperLib.FunctionField.coe_zetaPolynomial`: rationality $(1 - T)(1 - q T) Z_{F/k}(T) =
  L_{F/k}(T)$ in $\mathbb{Z}\llbracket T \rrbracket$.
- `PaperLib.FunctionField.coeff_zero_zetaPolynomial`: $L_{F/k}(0) = 1$.
- `PaperLib.FunctionField.coeff_one_zetaPolynomial`: $[T^1] L_{F/k}(T) = A_1 - (q + 1)$.
- `PaperLib.FunctionField.eval_one_zetaPolynomial`: $L_{F/k}(1) = h_F$.
- `PaperLib.FunctionField.pow_mul_coeff_zetaPolynomial_sub`: functional equation
  $q^i L_{2g - i} = q^g L_i$ for all $0 \le i \le 2g$.
- `PaperLib.FunctionField.natDegree_zetaPolynomial`: $\deg L_{F/k} = 2g$.
- `PaperLib.FunctionField.ratFunc_zetaPolynomial_eq_one`: $L_{\mathbb{F}_q(t)/\mathbb{F}_q} = 1$.

## References

- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer, 2009, Chapter 5 (Section 5.1, Theorem 5.1.15).
-/

public section

open Polynomial PowerSeries TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators LinearAlgebra.Projectivization

namespace PaperLib.FunctionField

section EffectiveDivisors

/-- The set of effective divisors of $F/k$ of degree $n$. -/
def effectiveDivisorsOfDegree (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) :
    Set (TauCeti.Divisor k F) :=
  {D | 0 ≤ D ∧ TauCeti.Divisor.degree D = (n : ℤ)}

/-- The count $A_n = \#\{D \ge 0 \mid \deg D = n\}$ of effective divisors of degree $n$. -/
noncomputable def effectiveDivisorCount (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) :
    ℕ :=
  Nat.card ↥(effectiveDivisorsOfDegree k F n)

/-- Cardinality characterization of `effectiveDivisorCount`. -/
theorem effectiveDivisorCount_eq_natCard (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) :
    effectiveDivisorCount k F n = Nat.card ↥(effectiveDivisorsOfDegree k F n) := by
  rw [effectiveDivisorCount]

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

@[simp]
theorem mem_effectiveDivisorsOfDegree_iff {n : ℕ} {D : TauCeti.Divisor k F} :
    D ∈ effectiveDivisorsOfDegree k F n ↔ 0 ≤ D ∧ TauCeti.Divisor.degree D = (n : ℤ) :=
  Iff.rfl

/-- The only effective divisor of degree $0$ is $0$. -/
theorem effectiveDivisorsOfDegree_zero (hF : TauCeti.IsFunctionField k F) :
    effectiveDivisorsOfDegree k F 0 = {0} := by
  ext D
  simp only [mem_effectiveDivisorsOfDegree_iff, Nat.cast_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, hdeg⟩
    exact (TauCeti.Divisor.degree_eq_zero_iff hF h0).mp hdeg
  · rintro rfl
    exact ⟨le_rfl, TauCeti.Divisor.degree_zero⟩

/-- Over a finite constant field $k$, there are finitely many effective divisors of degree $n$. -/
theorem finite_effectiveDivisorsOfDegree (hF : TauCeti.IsFunctionField k F) [Finite k] (n : ℕ) :
    (effectiveDivisorsOfDegree k F n).Finite :=
  (TauCeti.Divisor.finite_setOf_nonneg_degree_le hF n).subset fun _ ⟨h0, hdeg⟩ ↦
    ⟨h0, le_of_eq hdeg⟩

/-- $A_0 = 1$. -/
theorem effectiveDivisorCount_zero (hF : TauCeti.IsFunctionField k F) :
    effectiveDivisorCount k F 0 = 1 := by
  rw [effectiveDivisorCount, effectiveDivisorsOfDegree_zero hF, Nat.card_eq_fintype_card]
  simp

/-- $A_1 = \#\{P \mid \deg P = 1\}$: effective divisors of degree $1$ correspond bijectively to
rational places of degree $1$. -/
theorem effectiveDivisorCount_one (hF : TauCeti.IsFunctionField k F) :
    effectiveDivisorCount k F 1 = Nat.card {P : TauCeti.Place k F // P.degree = 1} := by
  let e : {P : TauCeti.Place k F // P.degree = 1} ≃ ↥(effectiveDivisorsOfDegree k F 1) :=
    { toFun := fun ⟨P, hP⟩ ↦
        ⟨WeilDivisor.ofPoint P, WeilDivisor.ofPoint_nonneg P, by
          rw [TauCeti.Divisor.degree_ofPoint, hP, Nat.cast_one]⟩
      invFun := fun ⟨D, hD0, hDdeg⟩ ↦
        let h := TauCeti.Divisor.exists_eq_ofPoint_of_degree_eq_one hF hD0 hDdeg
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun ⟨P, hP⟩ ↦ by
        apply Subtype.ext
        let h := TauCeti.Divisor.exists_eq_ofPoint_of_degree_eq_one hF
          (WeilDivisor.ofPoint_nonneg P) (by rw [TauCeti.Divisor.degree_ofPoint, hP, Nat.cast_one])
        exact (WeilDivisor.ofPoint_injective h.choose_spec.2).symm
      right_inv := fun ⟨D, hD0, hDdeg⟩ ↦ by
        apply Subtype.ext
        exact (TauCeti.Divisor.exists_eq_ofPoint_of_degree_eq_one hF hD0 hDdeg).choose_spec.2.symm }
  exact (Nat.card_congr e).symm

/-- The Riemann–Roch dimension $\dim \mathcal{L}(c)$ descended to the divisor class group
`(Place.orderSystem hF).ClassGroup`. -/
noncomputable def classDim (hF : TauCeti.IsFunctionField k F)
    (c : (TauCeti.Place.orderSystem hF).ClassGroup) : ℕ :=
  TauCeti.Divisor.dim ((TauCeti.Place.orderSystem hF).divisorClass_surjective c).choose

@[simp]
theorem classDim_divisorClass (hF : TauCeti.IsFunctionField k F) (D : TauCeti.Divisor k F) :
    classDim hF ((TauCeti.Place.orderSystem hF).divisorClass D) = TauCeti.Divisor.dim D :=
  TauCeti.Divisor.dim_eq_of_linearlyEquivalent hF
    ((TauCeti.Place.orderSystem hF).divisorClass_eq_iff.mp
      ((TauCeti.Place.orderSystem hF).divisorClass_surjective _).choose_spec)

private noncomputable def linSysUnit (hF : TauCeti.IsFunctionField k F)
    (A E : TauCeti.Divisor k F)
    (hE : E ∈ (TauCeti.Place.orderSystem hF).completeLinearSystem A) : Fˣ :=
  Additive.toMul
    (((TauCeti.Place.orderSystem hF).mem_completeLinearSystem_iff_exists_principalDivisor).mp
      hE).2.choose

private theorem linSysUnit_spec (hF : TauCeti.IsFunctionField k F)
    (A E : TauCeti.Divisor k F)
    (hE : E ∈ (TauCeti.Place.orderSystem hF).completeLinearSystem A) :
    E = A + TauCeti.Divisor.principal hF (linSysUnit hF A E hE) := by
  have h :=
    (((TauCeti.Place.orderSystem hF).mem_completeLinearSystem_iff_exists_principalDivisor).mp
      hE).2.choose_spec
  rwa [TauCeti.Divisor.principalDivisor_eq] at h

private noncomputable def linSysRawToFun (hF : TauCeti.IsFunctionField k F)
    (A : TauCeti.Divisor k F) :
    {v : ↥(TauCeti.riemannRochSpace A) // v ≠ 0} →
      ↥((TauCeti.Place.orderSystem hF).completeLinearSystem A) :=
  fun ⟨v, hv⟩ ↦
    let z : Fˣ := Units.mk0 v.1 (Subtype.coe_injective.ne hv)
    ⟨TauCeti.Divisor.principal hF z + A, by
      rw [(TauCeti.Place.orderSystem hF).mem_completeLinearSystem_iff_exists_principalDivisor]
      refine ⟨(TauCeti.mem_riemannRochSpace_units_iff hF).mp v.2, Additive.ofMul z, ?_⟩
      rw [TauCeti.Divisor.principalDivisor_eq, add_comm]
      rfl⟩

private theorem linSysRawToFun_wd (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (A : TauCeti.Divisor k F)
    (x y : {v : ↥(TauCeti.riemannRochSpace A) // v ≠ 0}) (c : k) (hc : x.1 = c • y.1) :
    linSysRawToFun hF A x = linSysRawToFun hF A y := by
  rcases x with ⟨v, hv⟩
  rcases y with ⟨w, hw⟩
  apply Subtype.ext
  dsimp only [linSysRawToFun]
  dsimp only at hc
  have hc0 : c ≠ 0 := fun h0 ↦ hv (by rw [hc, h0, zero_smul])
  have hvw : (v : F) = c • (w : F) := congrArg Subtype.val hc
  let zv : Fˣ := Units.mk0 v.1 (Subtype.coe_injective.ne hv)
  let zw : Fˣ := Units.mk0 w.1 (Subtype.coe_injective.ne hw)
  have hcz : algebraMap k F c ≠ 0 := fun h0 ↦
    hc0 ((RingHom.injective (algebraMap k F)) (h0.trans (map_zero _).symm))
  have hz : zv = Units.mk0 (algebraMap k F c) hcz * zw := by
    apply Units.ext
    change (v : F) = algebraMap k F c * (w : F)
    rw [hvw, Algebra.smul_def]
  change TauCeti.Divisor.principal hF zv + A = TauCeti.Divisor.principal hF zw + A
  rw [hz, TauCeti.Divisor.principal_mul,
    (TauCeti.Divisor.principal_eq_zero_iff hF hex _).mpr ⟨c, rfl⟩, zero_add]

/-- Explicit bijection $\mathbb{P}_k(\mathcal{L}(A)) \simeq |A|$ between the projectivization of
the Riemann–Roch space and the complete linear system over an exact constant field $k$. -/
noncomputable def projectivizationEquivCompleteLinearSystem
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (A : TauCeti.Divisor k F) :
    ℙ k ↥(TauCeti.riemannRochSpace A) ≃
      ↥((TauCeti.Place.orderSystem hF).completeLinearSystem A) where
  toFun := Projectivization.lift (linSysRawToFun hF A) (linSysRawToFun_wd hF hex A)
  invFun := fun ⟨E, hE⟩ ↦
    let z : Fˣ := linSysUnit hF A E hE
    have hz_mem : (z : F) ∈ TauCeti.riemannRochSpace A := by
      have h1 :=
        (((TauCeti.Place.orderSystem hF).mem_completeLinearSystem_iff_exists_principalDivisor).mp
          hE).1
      exact (TauCeti.mem_riemannRochSpace_units_iff hF).mpr
        (by rw [add_comm, ← linSysUnit_spec hF A E hE]; exact h1)
    Projectivization.mk k ⟨(z : F), hz_mem⟩ (fun h0 ↦ z.ne_zero (congrArg Subtype.val h0))
  left_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    rw [Projectivization.lift_mk]
    set z₀ : Fˣ := Units.mk0 v.1 (Subtype.coe_injective.ne hv)
    set E : TauCeti.Divisor k F := (linSysRawToFun hF A ⟨v, hv⟩).1
    have hE : E ∈ (TauCeti.Place.orderSystem hF).completeLinearSystem A :=
      (linSysRawToFun hF A ⟨v, hv⟩).2
    set z : Fˣ := linSysUnit hF A E hE
    have hz_eq : E = A + TauCeti.Divisor.principal hF z := linSysUnit_spec hF A E hE
    have hE_eq : E = TauCeti.Divisor.principal hF z₀ + A := rfl
    have hprin : TauCeti.Divisor.principal hF (z * z₀⁻¹) = 0 := by
      rw [TauCeti.Divisor.principal_mul, TauCeti.Divisor.principal_inv]
      have hEq : TauCeti.Divisor.principal hF z = TauCeti.Divisor.principal hF z₀ :=
        add_left_cancel (by rw [← hz_eq, hE_eq, add_comm])
      rw [hEq, add_neg_cancel]
    obtain ⟨c, hc⟩ := (TauCeti.Divisor.principal_eq_zero_iff hF hex (z * z₀⁻¹)).mp hprin
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, map_zero] at hc
      exact Units.ne_zero (z * z₀⁻¹) hc.symm
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 c hc_ne, Subtype.ext ?_⟩
    change (c : k) • (v : F) = (z : F)
    rw [Algebra.smul_def, hc]
    change ((z : F) * (v : F)⁻¹) * (v : F) = (z : F)
    rw [mul_assoc, inv_mul_cancel₀ (Subtype.coe_injective.ne hv), mul_one]
  right_inv := fun ⟨E, hE⟩ ↦ by
    rw [Projectivization.lift_mk]
    apply Subtype.ext
    change TauCeti.Divisor.principal hF (Units.mk0 (linSysUnit hF A E hE : F) _) + A = E
    have hzu : Units.mk0 ((linSysUnit hF A E hE : F)) (linSysUnit hF A E hE).ne_zero =
        linSysUnit hF A E hE := Units.ext rfl
    rw [hzu, add_comm, ← linSysUnit_spec hF A E hE]

@[simp]
theorem coe_projectivizationEquivCompleteLinearSystem_mk
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (A : TauCeti.Divisor k F) (v : ↥(TauCeti.riemannRochSpace A)) (hv : v ≠ 0) :
    ((projectivizationEquivCompleteLinearSystem hF hex A (Projectivization.mk k v hv) :
        TauCeti.Divisor k F)) =
      TauCeti.Divisor.principal hF (Units.mk0 v.1 (Subtype.coe_injective.ne hv)) + A := by
  rw [projectivizationEquivCompleteLinearSystem, Equiv.coe_fn_mk, Projectivization.lift_mk]
  rfl

/-- Cardinality of the projectivization of a finite-dimensional vector space $V$ over a finite
field $k$: $(|k| - 1) \cdot \#\mathbb{P}_k(V) = |k|^{\dim_k V} - 1$. -/
private theorem card_units_mul_card_projectivization [Finite k]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    (Nat.card k - 1) * Nat.card (ℙ k V) = Nat.card k ^ Module.finrank k V - 1 := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have : Finite V := Module.finite_of_finite k
  have : Fintype V := Fintype.ofFinite V
  have hsmul_inj : ∀ {p q : ℙ k V} {c d : kˣ}, q = p →
      (d : k) • q.rep = (c : k) • p.rep → d = c := by
    intro p q c d hq hd
    subst hq
    apply Units.ext
    have hsub : ((d : k) - (c : k)) • q.rep = 0 := by rw [sub_smul, hd, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right q.rep_ne_zero)
  let e : kˣ × ℙ k V ≃ {v : V // v ≠ 0} :=
    { toFun := fun ⟨c, p⟩ ↦ ⟨(c : k) • p.rep, smul_ne_zero c.ne_zero p.rep_ne_zero⟩
      invFun := fun ⟨v, hv⟩ ↦
        let p := Projectivization.mk k v hv
        let h := (Projectivization.mk_eq_mk_iff k v p.rep hv p.rep_ne_zero).mp
          (Projectivization.mk_rep p).symm
        (h.choose, p)
      left_inv := fun ⟨c, p⟩ ↦ by
        have hp : Projectivization.mk k ((c : k) • p.rep) (smul_ne_zero c.ne_zero p.rep_ne_zero) =
            p := by
          conv_rhs => rw [← Projectivization.mk_rep p]
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨c, rfl⟩
        refine Prod.ext ?_ hp
        dsimp only
        have hspec :=
          ((Projectivization.mk_eq_mk_iff k _ _ _ _).mp
            (Projectivization.mk_rep (Projectivization.mk k ((c : k) • p.rep)
              (smul_ne_zero c.ne_zero p.rep_ne_zero))).symm).choose_spec
        exact hsmul_inj hp hspec
      right_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        exact ((Projectivization.mk_eq_mk_iff k v _ hv _).mp
          (Projectivization.mk_rep (Projectivization.mk k v hv)).symm).choose_spec }
  have hcard := Nat.card_congr e
  rw [Nat.card_prod] at hcard
  have h1 : Nat.card kˣ = Nat.card k - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have h2 : Nat.card {v : V // v ≠ 0} = Nat.card k ^ Module.finrank k V - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Module.card_eq_pow_finrank (K := k), Nat.card_eq_fintype_card]
  rw [h1, h2] at hcard
  exact hcard

/-- Cardinality of a complete linear system over a finite exact constant field $k$:
$(|k| - 1) \cdot \#|A| = |k|^{\dim \mathcal{L}(A)} - 1$. -/
private theorem card_units_mul_card_completeLinearSystem
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k]
    (A : TauCeti.Divisor k F) :
    (Nat.card k - 1) * Nat.card ↥((TauCeti.Place.orderSystem hF).completeLinearSystem A) =
      Nat.card k ^ TauCeti.Divisor.dim A - 1 := by
  have : FiniteDimensional k ↥(TauCeti.riemannRochSpace A) :=
    TauCeti.finiteDimensional_riemannRochSpace hF A
  rw [← Nat.card_congr (projectivizationEquivCompleteLinearSystem hF hex A),
    card_units_mul_card_projectivization, TauCeti.Divisor.dim_def]

/-- Exact class-by-class decomposition of $A_n$:
$(q - 1) A_n = \sum_{c \in \mathrm{Cl}^n(F)} (q^{\dim \mathcal{L}(c)} - 1)$. -/
theorem card_sub_one_mul_effectiveDivisorCount
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k] (n : ℕ) :
    (Nat.card k - 1) * effectiveDivisorCount k F n =
      ∑ c ∈ (TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
        (TauCeti.Divisor.finite_ker_degreeClass hF) (n : ℤ)).toFinset,
        (Nat.card k ^ classDim hF c - 1) := by
  classical
  let Cln : Finset (TauCeti.Place.orderSystem hF).ClassGroup :=
    (TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
      (TauCeti.Divisor.finite_ker_degreeClass hF) (n : ℤ)).toFinset
  let rep : (TauCeti.Place.orderSystem hF).ClassGroup → TauCeti.Divisor k F :=
    fun c ↦ ((TauCeti.Place.orderSystem hF).divisorClass_surjective c).choose
  have hrep : ∀ c, (TauCeti.Place.orderSystem hF).divisorClass (rep c) = c :=
    fun c ↦ ((TauCeti.Place.orderSystem hF).divisorClass_surjective c).choose_spec
  let e : ↥(effectiveDivisorsOfDegree k F n) ≃
      Σ c : Cln, ↥((TauCeti.Place.orderSystem hF).completeLinearSystem (rep c.1)) :=
    { toFun := fun ⟨D, hD0, hDdeg⟩ ↦
        let c := (TauCeti.Place.orderSystem hF).divisorClass D
        have hc : c ∈ Cln := by
          rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
            TauCeti.Divisor.degreeClass_divisorClass, hDdeg]
        ⟨⟨c, hc⟩, ⟨D, by
          rw [(TauCeti.Place.orderSystem hF).mem_completeLinearSystem_iff_divisorClass]
          exact ⟨hD0, hrep c⟩⟩⟩
      invFun := fun ⟨⟨c, hc⟩, ⟨D, hD⟩⟩ ↦
        ⟨D, ((TauCeti.Place.orderSystem hF).mem_completeLinearSystem_iff_divisorClass.mp hD).1, by
          rw [← TauCeti.Divisor.degreeClass_divisorClass hF D,
            ← ((TauCeti.Place.orderSystem hF).mem_completeLinearSystem_iff_divisorClass.mp hD).2,
            hrep c]
          simpa [Cln] using hc⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨c, hc⟩, ⟨D, hD⟩⟩ ↦ by
        have hEq : (TauCeti.Place.orderSystem hF).divisorClass D = c := by
          rw [← ((TauCeti.Place.orderSystem hF).mem_completeLinearSystem_iff_divisorClass.mp hD).2,
            hrep c]
        subst hEq
        rfl }
  have hfin_eff := finite_effectiveDivisorsOfDegree hF n
  have : Fintype ↥(effectiveDivisorsOfDegree k F n) := hfin_eff.fintype
  have : ∀ c : Cln, Finite ↥((TauCeti.Place.orderSystem hF).completeLinearSystem (rep c.1)) :=
    fun c ↦ by
      have : FiniteDimensional k ↥(TauCeti.riemannRochSpace (rep c.1)) :=
        TauCeti.finiteDimensional_riemannRochSpace hF (rep c.1)
      have : Finite ↥(TauCeti.riemannRochSpace (rep c.1)) := Module.finite_of_finite k
      have : Finite (ℙ k ↥(TauCeti.riemannRochSpace (rep c.1))) :=
        Finite.of_surjective _ Quotient.mk''_surjective
      exact Finite.of_equiv _ (projectivizationEquivCompleteLinearSystem hF hex (rep c.1))
  have : ∀ c : Cln, Fintype ↥((TauCeti.Place.orderSystem hF).completeLinearSystem (rep c.1)) :=
    fun c ↦ Fintype.ofFinite _
  have hcount : effectiveDivisorCount k F n =
      ∑ c ∈ Cln, Nat.card ↥((TauCeti.Place.orderSystem hF).completeLinearSystem (rep c)) := by
    rw [effectiveDivisorCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [← Finset.sum_coe_sort Cln, Nat.card_eq_fintype_card]
  rw [hcount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [card_units_mul_card_completeLinearSystem hF hex (rep c),
    ← classDim_divisorClass hF (rep c), hrep c]

end EffectiveDivisors

/-! ### Zeta Series, Cleared Series, and $L$-Polynomial -/

section ZetaPolynomial

/-- The formal Hasse–Weil zeta series
$Z_{F/k}(T) = \sum_{n \ge 0} A_n T^n \in \mathbb{Z}\llbracket T \rrbracket$. -/
noncomputable def zetaSeries (k F : Type*) [Field k] [Field F] [Algebra k F] : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (effectiveDivisorCount k F n : ℤ)

/-- The cleared Hasse–Weil zeta series $(1 - T)(1 - q T) Z_{F/k}(T)$. -/
@[expose] noncomputable def clearedZetaSeries (k F : Type*) [Field k] [Field F] [Algebra k F] :
    PowerSeries ℤ :=
  (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card k : ℤ) * PowerSeries.X) * zetaSeries k F

/-- The $L$-polynomial (numerator of the zeta function)
$L_{F/k}(T) = P_1(F/k, T) \in \mathbb{Z}[T]$, defined as the degree-$2g$ truncation of
`clearedZetaSeries k F`. -/
noncomputable def zetaPolynomial (k F : Type*) [Field k] [Field F] [Algebra k F] : ℤ[X] :=
  ∑ n ∈ Finset.range (2 * TauCeti.genus k F + 1),
    Polynomial.monomial n (PowerSeries.coeff n (clearedZetaSeries k F))

/-- Coefficients of `zetaPolynomial k F` above $2g$ vanish. -/
theorem coeff_zetaPolynomial_of_gt (k F : Type*) [Field k] [Field F] [Algebra k F]
    {n : ℕ} (hn : 2 * TauCeti.genus k F < n) :
    (zetaPolynomial k F).coeff n = 0 := by
  rw [zetaPolynomial, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_zero]
  intro b hb
  have hlt : b < 2 * TauCeti.genus k F + 1 := Finset.mem_range.mp hb
  have hne : b ≠ n := by omega
  simp [hne]

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

@[simp]
theorem coeff_zetaSeries (n : ℕ) :
    PowerSeries.coeff n (zetaSeries k F) = (effectiveDivisorCount k F n : ℤ) := by
  simp [zetaSeries]

theorem clearedZetaSeries_def :
    clearedZetaSeries k F =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card k : ℤ) * PowerSeries.X) *
        zetaSeries k F :=
  rfl

/-- Explicit coefficient formula for `clearedZetaSeries k F`. -/
theorem coeff_clearedZetaSeries (n : ℕ) :
    PowerSeries.coeff n (clearedZetaSeries k F) =
      match n with
      | 0 => (effectiveDivisorCount k F 0 : ℤ)
      | 1 => (effectiveDivisorCount k F 1 : ℤ) -
          ((Nat.card k : ℤ) + 1) * (effectiveDivisorCount k F 0 : ℤ)
      | m + 2 => (effectiveDivisorCount k F (m + 2) : ℤ) -
          ((Nat.card k : ℤ) + 1) * (effectiveDivisorCount k F (m + 1) : ℤ) +
          (Nat.card k : ℤ) * (effectiveDivisorCount k F m : ℤ) := by
  have hexpand : clearedZetaSeries k F =
      zetaSeries k F -
        PowerSeries.C ((Nat.card k : ℤ) + 1) * (PowerSeries.X * zetaSeries k F) +
        PowerSeries.C (Nat.card k : ℤ) * (PowerSeries.X * (PowerSeries.X * zetaSeries k F)) := by
    rw [clearedZetaSeries]
    have hC : PowerSeries.C ((Nat.card k : ℤ) + 1) =
        PowerSeries.C (Nat.card k : ℤ) + 1 := by rw [map_add, map_one]
    rw [hC]
    ring
  rw [hexpand]
  cases n with
  | zero =>
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, coeff_zetaSeries]
    ring
  | succ k' =>
    cases k' with
    | zero =>
      rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul, coeff_zetaSeries, coeff_zetaSeries]
      ring
    | succ m =>
      rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, coeff_zetaSeries, coeff_zetaSeries, coeff_zetaSeries]

@[simp]
theorem coeff_zetaPolynomial (n : ℕ) :
    (zetaPolynomial k F).coeff n =
      if n ≤ 2 * TauCeti.genus k F then PowerSeries.coeff n (clearedZetaSeries k F) else 0 := by
  rw [zetaPolynomial, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hn : n ≤ 2 * TauCeti.genus k F
  · have hmem : n ∈ Finset.range (2 * TauCeti.genus k F + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single n (fun b _ hbn ↦ by simp [hbn]) (fun hnot ↦ absurd hmem hnot)]
    simp [hn]
  · rw [Finset.sum_eq_zero]
    · simp [hn]
    · intro b hb
      have hlt : b < 2 * TauCeti.genus k F + 1 := Finset.mem_range.mp hb
      have hne : b ≠ n := by omega
      simp [hne]

/-- Constant coefficient $L_{F/k}(0) = 1$. -/
theorem coeff_zero_zetaPolynomial (hF : TauCeti.IsFunctionField k F) :
    (zetaPolynomial k F).coeff 0 = 1 := by
  rw [coeff_zetaPolynomial, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h),
    coeff_clearedZetaSeries, effectiveDivisorCount_zero hF, Nat.cast_one]

/-- Degree-$1$ coefficient $[T^1] L_{F/k}(T) = A_1 - (q + 1)$ whenever $g \ge 1$. -/
theorem coeff_one_zetaPolynomial_of_pos_genus (hF : TauCeti.IsFunctionField k F)
    (hg : 1 ≤ TauCeti.genus k F) :
    (zetaPolynomial k F).coeff 1 =
      (Nat.card {P : TauCeti.Place k F // P.degree = 1} : ℤ) - ((Nat.card k : ℤ) + 1) := by
  rw [coeff_zetaPolynomial, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
    coeff_clearedZetaSeries, effectiveDivisorCount_zero hF, effectiveDivisorCount_one hF,
    Nat.cast_one, mul_one]

/-- Auxiliary class-sum function $B(m) = \sum_{c \in \mathrm{Cl}^m(F)} q^{\dim \mathcal{L}(c)}$
expressed in $\mathbb{Z}$ as $(q - 1) A_m + h_F$ for $m \ge 0$ and $h_F$ for $m < 0$. -/
private noncomputable def classSumB (hF : TauCeti.IsFunctionField k F) (m : ℤ) : ℤ :=
  if 0 ≤ m then
    ((Nat.card k : ℤ) - 1) * (effectiveDivisorCount k F m.toNat : ℤ) +
      (TauCeti.Divisor.classNumber hF : ℤ)
  else
    (TauCeti.Divisor.classNumber hF : ℤ)

/-- Every degree-$m$ fiber of `degreeClass hF` has cardinality `classNumber hF` when there exists
a divisor of degree $1$. -/
private theorem card_preimage_degreeClass_eq_classNumber (hF : TauCeti.IsFunctionField k F)
    [Finite k] (hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1) (m : ℤ) :
    (TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
      (TauCeti.Divisor.finite_ker_degreeClass hF) m).toFinset.card =
      TauCeti.Divisor.classNumber hF := by
  obtain ⟨D₁, hD₁⟩ := hD₁
  let c₁ := (TauCeti.Place.orderSystem hF).divisorClass D₁
  have hc₁ : TauCeti.Divisor.degreeClass hF c₁ = 1 := by
    rw [TauCeti.Divisor.degreeClass_divisorClass, hD₁]
  let e : ↥(TauCeti.Divisor.degreeClass hF).ker ≃
      ↥((TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
        (TauCeti.Divisor.finite_ker_degreeClass hF) m).toFinset) :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c + m • c₁, by
        rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, map_add,
          AddMonoidHom.mem_ker.mp hc, zero_add, map_zsmul, hc₁, smul_eq_mul, mul_one]⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c - m • c₁, by
        rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hc₁, smul_eq_mul, mul_one]
        rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hc
        rw [hc, sub_self]⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (add_sub_cancel_right c (m • c₁))
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (sub_add_cancel c (m • c₁)) }
  have : Finite ↥(TauCeti.Divisor.degreeClass hF).ker :=
    TauCeti.Divisor.finite_ker_degreeClass hF
  have : Fintype ↥(TauCeti.Divisor.degreeClass hF).ker :=
    Fintype.ofFinite _
  rw [TauCeti.Divisor.classNumber_def, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Exact sum formula `classSumB hF m = ∑ c ∈ Cl^m, q ^ (classDim hF c)` for every `m : ℤ`. -/
private theorem classSumB_eq_sum (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1) (m : ℤ) :
    classSumB hF m =
      ∑ c ∈ (TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
        (TauCeti.Divisor.finite_ker_degreeClass hF) m).toFinset,
        (Nat.card k : ℤ) ^ classDim hF c := by
  have hq_pos : 1 ≤ Nat.card k := Finite.card_pos
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have hcard := card_preimage_degreeClass_eq_classNumber hF hD₁ (n : ℤ)
    simp only [classSumB, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    have hnat := card_sub_one_mul_effectiveDivisorCount hF hex n
    have hint : ((Nat.card k : ℤ) - 1) * (effectiveDivisorCount k F n : ℤ) =
        ∑ c ∈ (TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
          (TauCeti.Divisor.finite_ker_degreeClass hF) (n : ℤ)).toFinset,
          ((Nat.card k : ℤ) ^ classDim hF c - 1) := by
      have hsub : ((Nat.card k - 1 : ℕ) : ℤ) = (Nat.card k : ℤ) - 1 := by
        rw [Nat.cast_sub hq_pos, Nat.cast_one]
      have hcast := congrArg (Nat.cast : ℕ → ℤ) hnat
      rw [Nat.cast_mul, hsub, Nat.cast_sum] at hcast
      rw [hcast]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hpow : 1 ≤ Nat.card k ^ classDim hF c := Nat.one_le_pow _ _ hq_pos
      rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one]
    rw [hint, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
      sub_add_cancel]
  · have hcard := card_preimage_degreeClass_eq_classNumber hF hD₁ m
    simp only [classSumB, hm, ↓reduceIte]
    have hneg : m < 0 := lt_of_not_ge hm
    have hzero : ∀ c ∈ (TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
        (TauCeti.Divisor.finite_ker_degreeClass hF) m).toFinset,
        classDim hF c = 0 := by
      intro c hc
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hc
      obtain ⟨D, rfl⟩ := (TauCeti.Place.orderSystem hF).divisorClass_surjective c
      rw [classDim_divisorClass]
      rw [TauCeti.Divisor.degreeClass_divisorClass] at hc
      exact TauCeti.Divisor.dim_eq_zero_of_degree_neg hF (hc.symm ▸ hneg)
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [hzero c hc, pow_zero], Finset.sum_const,
      nsmul_eq_mul, mul_one, hcard]

/-- Above degree $2g - 2$, `classSumB hF m = h_F * q ^ (m + 1 - g)`. -/
private theorem classSumB_of_gt (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1)
    {m : ℤ} (hm : 2 * (TauCeti.genus k F : ℤ) - 2 < m) :
    (classSumB hF m : ℚ) =
      (TauCeti.Divisor.classNumber hF : ℚ) *
        (Nat.card k : ℚ) ^ (m + 1 - (TauCeti.genus k F : ℤ)) := by
  obtain ⟨W, hW⟩ := TauCeti.exists_isRiemannRochDivisor hF hex
  have hdegW : TauCeti.Divisor.degree W = 2 * (TauCeti.genus k F : ℤ) - 2 :=
    hW.degree_eq hF hex
  have hsum := congrArg (Int.cast : ℤ → ℚ) (classSumB_eq_sum hF hex hD₁ m)
  rw [Int.cast_sum] at hsum
  rw [hsum]
  have hterm : ∀ c ∈ (TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
      (TauCeti.Divisor.finite_ker_degreeClass hF) m).toFinset,
      (((Nat.card k : ℤ) ^ classDim hF c : ℤ) : ℚ) =
        (Nat.card k : ℚ) ^ (m + 1 - (TauCeti.genus k F : ℤ)) := by
    intro c hc
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hc
    obtain ⟨D, rfl⟩ := (TauCeti.Place.orderSystem hF).divisorClass_surjective c
    rw [TauCeti.Divisor.degreeClass_divisorClass] at hc
    rw [classDim_divisorClass]
    have hRR := TauCeti.Divisor.isRiemannRochDivisor_iff.mp hW D
    have hWD : TauCeti.Divisor.dim (W - D) = 0 :=
      TauCeti.Divisor.dim_eq_zero_of_degree_neg hF (by rw [map_sub, hdegW, hc]; omega)
    rw [hWD, Nat.cast_zero, add_zero, hc] at hRR
    simp only [Int.cast_pow, Int.cast_natCast, ← zpow_natCast, hRR]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_preimage_degreeClass_eq_classNumber hF hD₁ m]

/-- Functional equation of `classSumB` over $\mathbb{Q}$:
$B(m) = q^{m + 1 - g} B(2g - 2 - m)$ for every $m \in \mathbb{Z}$. -/
private theorem classSumB_functional_eq (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1) (m : ℤ) :
    (classSumB hF m : ℚ) =
      (Nat.card k : ℚ) ^ (m + 1 - (TauCeti.genus k F : ℤ)) *
        (classSumB hF (2 * (TauCeti.genus k F : ℤ) - 2 - m) : ℚ) := by
  obtain ⟨W, hW⟩ := TauCeti.exists_isRiemannRochDivisor hF hex
  have hdegW : TauCeti.Divisor.degree W = 2 * (TauCeti.genus k F : ℤ) - 2 :=
    hW.degree_eq hF hex
  let cW := (TauCeti.Place.orderSystem hF).divisorClass W
  have hcW : TauCeti.Divisor.degreeClass hF cW = 2 * (TauCeti.genus k F : ℤ) - 2 := by
    rw [TauCeti.Divisor.degreeClass_divisorClass, hdegW]
  have hsum_m := congrArg (Int.cast : ℤ → ℚ) (classSumB_eq_sum hF hex hD₁ m)
  have hsum_d := congrArg (Int.cast : ℤ → ℚ)
    (classSumB_eq_sum hF hex hD₁ (2 * (TauCeti.genus k F : ℤ) - 2 - m))
  rw [Int.cast_sum] at hsum_m hsum_d
  rw [hsum_m, hsum_d, Finset.mul_sum]
  have hq_ne : (Nat.card k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  refine Finset.sum_nbij (fun c ↦ cW - c) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hc ⊢
    rw [map_sub, hcW, hc]
  · intro c₁ _ c₂ _ h
    exact sub_right_injective h
  · intro c hc
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hc
    refine ⟨cW - c, ?_, sub_sub_cancel cW c⟩
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      map_sub, hcW, hc]
    ring
  · intro c hc
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hc
    obtain ⟨D, rfl⟩ := (TauCeti.Place.orderSystem hF).divisorClass_surjective c
    rw [TauCeti.Divisor.degreeClass_divisorClass] at hc
    have hsub_eq : cW - (TauCeti.Place.orderSystem hF).divisorClass D =
        (TauCeti.Place.orderSystem hF).divisorClass (W - D) := (map_sub _ W D).symm
    rw [hsub_eq, classDim_divisorClass, classDim_divisorClass]
    have hRR := TauCeti.Divisor.isRiemannRochDivisor_iff.mp hW D
    rw [hc] at hRR
    simp only [Int.cast_pow, Int.cast_natCast, ← zpow_natCast]
    rw [← zpow_add₀ hq_ne, hRR]

/-- Relation between `(q - 1) * coeff m clearedZetaSeries` and `classSumB` for every `m : ℕ`. -/
private theorem card_sub_one_mul_coeff_clearedZetaSeries
    (hF : TauCeti.IsFunctionField k F) (m : ℕ) :
    ((Nat.card k : ℤ) - 1) * PowerSeries.coeff m (clearedZetaSeries k F) =
      classSumB hF (m : ℤ) - ((Nat.card k : ℤ) + 1) * classSumB hF ((m : ℤ) - 1) +
        (Nat.card k : ℤ) * classSumB hF ((m : ℤ) - 2) := by
  rw [coeff_clearedZetaSeries]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, classSumB, le_refl, ↓reduceIte, Int.toNat_zero,
      show ¬ (0 : ℤ) ≤ -1 by omega, show ¬ (0 : ℤ) ≤ -2 by omega]
    ring
  | succ k' =>
    cases k' with
    | zero =>
      change ((Nat.card k : ℤ) - 1) * ((effectiveDivisorCount k F 1 : ℤ) -
          ((Nat.card k : ℤ) + 1) * (effectiveDivisorCount k F 0 : ℤ)) =
        classSumB hF 1 - ((Nat.card k : ℤ) + 1) * classSumB hF (1 - 1) +
          (Nat.card k : ℤ) * classSumB hF (1 - 2)
      simp only [sub_self, show (1 : ℤ) - 2 = -1 by omega, classSumB,
        show (0 : ℤ) ≤ 1 by omega, ↓reduceIte, le_refl, show ¬ (0 : ℤ) ≤ -1 by omega,
        Int.toNat_one, Int.toNat_zero]
      ring
    | succ r =>
      have h0 : (0 : ℤ) ≤ ((r + 2 : ℕ) : ℤ) := Int.natCast_nonneg _
      have h1 : (0 : ℤ) ≤ ((r + 2 : ℕ) : ℤ) - 1 := by omega
      have h2 : (0 : ℤ) ≤ ((r + 2 : ℕ) : ℤ) - 2 := by omega
      have ht0 : (((r + 2 : ℕ) : ℤ)).toNat = r + 2 := Int.toNat_natCast _
      have ht1 : (((r + 2 : ℕ) : ℤ) - 1).toNat = r + 1 := by omega
      have ht2 : (((r + 2 : ℕ) : ℤ) - 2).toNat = r := by omega
      simp only [classSumB, h0, h1, h2, ↓reduceIte, ht0, ht1, ht2]
      ring

/-- **Rationality of the Hasse–Weil zeta series**: in $\mathbb{Z}\llbracket T \rrbracket$,
`clearedZetaSeries k F = (zetaPolynomial k F : PowerSeries ℤ)`. -/
theorem coe_zetaPolynomial (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1) :
    ((zetaPolynomial k F : ℤ[X]) : PowerSeries ℤ) = clearedZetaSeries k F := by
  ext n
  rw [Polynomial.coeff_coe, coeff_zetaPolynomial]
  by_cases hn : n ≤ 2 * TauCeti.genus k F
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hgt : 2 * TauCeti.genus k F < n := by omega
    have hq_gt : 1 < Nat.card k := Finite.one_lt_card
    have hq_sub_ne : ((Nat.card k : ℚ) - 1) ≠ 0 := by
      have : (1 : ℚ) < (Nat.card k : ℚ) := by exact_mod_cast hq_gt
      linarith
    have hmul :
        ((Nat.card k : ℚ) - 1) * ((PowerSeries.coeff n (clearedZetaSeries k F) : ℤ) : ℚ) = 0 := by
      have hrel := congrArg (Int.cast : ℤ → ℚ)
        (card_sub_one_mul_coeff_clearedZetaSeries hF n)
      push_cast at hrel
      rw [hrel,
        classSumB_of_gt hF hex hD₁ (by omega : 2 * (TauCeti.genus k F : ℤ) - 2 < (n : ℤ)),
        classSumB_of_gt hF hex hD₁ (by omega : 2 * (TauCeti.genus k F : ℤ) - 2 < (n : ℤ) - 1),
        classSumB_of_gt hF hex hD₁ (by omega : 2 * (TauCeti.genus k F : ℤ) - 2 < (n : ℤ) - 2)]
      have hq_ne : (Nat.card k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
      have he1 : (n : ℤ) + 1 - (TauCeti.genus k F : ℤ) =
          ((n : ℤ) - 2 + 1 - (TauCeti.genus k F : ℤ)) + 2 := by ring
      have he2 : (n : ℤ) - 1 + 1 - (TauCeti.genus k F : ℤ) =
          ((n : ℤ) - 2 + 1 - (TauCeti.genus k F : ℤ)) + 1 := by ring
      rw [he1, he2, zpow_add₀ hq_ne, zpow_add₀ hq_ne, zpow_two, zpow_one]
      ring
    have hz : ((PowerSeries.coeff n (clearedZetaSeries k F) : ℤ) : ℚ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hq_sub_ne
    exact_mod_cast hz.symm

/-- **Functional equation (palindromic symmetry) of `zetaPolynomial k F`**:
for all $0 \le i \le 2g$, $q^i L_{2g - i} = q^g L_i$. -/
theorem pow_mul_coeff_zetaPolynomial_sub (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1)
    {i : ℕ} (hi : i ≤ 2 * TauCeti.genus k F) :
    (Nat.card k : ℤ) ^ i * (zetaPolynomial k F).coeff (2 * TauCeti.genus k F - i) =
      (Nat.card k : ℤ) ^ TauCeti.genus k F * (zetaPolynomial k F).coeff i := by
  have hq_gt : 1 < Nat.card k := Finite.one_lt_card
  have hq_sub_ne : ((Nat.card k : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < (Nat.card k : ℚ) := by exact_mod_cast hq_gt
    linarith
  have hq_ne : (Nat.card k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  rw [coeff_zetaPolynomial, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le _ _) h),
    coeff_zetaPolynomial, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  suffices hQ :
      ((Nat.card k : ℚ) - 1) *
          ((Nat.card k : ℚ) ^ (i : ℤ) *
            ((PowerSeries.coeff (2 * TauCeti.genus k F - i) (clearedZetaSeries k F) : ℤ) : ℚ)) =
        ((Nat.card k : ℚ) - 1) *
          ((Nat.card k : ℚ) ^ (TauCeti.genus k F : ℤ) *
            ((PowerSeries.coeff i (clearedZetaSeries k F) : ℤ) : ℚ)) by
    have hcancel := mul_left_cancel₀ hq_sub_ne hQ
    simp only [zpow_natCast] at hcancel
    exact_mod_cast hcancel
  have hL := congrArg (Int.cast : ℤ → ℚ)
    (card_sub_one_mul_coeff_clearedZetaSeries hF (2 * TauCeti.genus k F - i))
  have hR := congrArg (Int.cast : ℤ → ℚ)
    (card_sub_one_mul_coeff_clearedZetaSeries hF i)
  push_cast at hL hR
  have hsub_cast : ((2 * TauCeti.genus k F - i : ℕ) : ℤ) = 2 * (TauCeti.genus k F : ℤ) - (i : ℤ) :=
    by omega
  rw [hsub_cast] at hL
  calc ((Nat.card k : ℚ) - 1) * ((Nat.card k : ℚ) ^ (i : ℤ) *
        ((PowerSeries.coeff (2 * TauCeti.genus k F - i) (clearedZetaSeries k F) : ℤ) : ℚ))
      = (Nat.card k : ℚ) ^ (i : ℤ) *
          (((Nat.card k : ℚ) - 1) *
            ((PowerSeries.coeff (2 * TauCeti.genus k F - i) (clearedZetaSeries k F) : ℤ) : ℚ)) := by
        ring
    _ = (Nat.card k : ℚ) ^ (i : ℤ) *
          ((classSumB hF (2 * (TauCeti.genus k F : ℤ) - (i : ℤ)) : ℚ) -
            ((Nat.card k : ℚ) + 1) *
              (classSumB hF (2 * (TauCeti.genus k F : ℤ) - (i : ℤ) - 1) : ℚ) +
            (Nat.card k : ℚ) *
              (classSumB hF (2 * (TauCeti.genus k F : ℤ) - (i : ℤ) - 2) : ℚ)) := by rw [hL]
    _ = (Nat.card k : ℚ) ^ (i : ℤ) *
          ((Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) + 1 - (i : ℤ)) *
              (classSumB hF ((i : ℤ) - 2) : ℚ) -
            ((Nat.card k : ℚ) + 1) *
              ((Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) - (i : ℤ)) *
                (classSumB hF ((i : ℤ) - 1) : ℚ)) +
            (Nat.card k : ℚ) *
              ((Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) - 1 - (i : ℤ)) *
                (classSumB hF (i : ℤ) : ℚ))) := by
        rw [classSumB_functional_eq hF hex hD₁ (2 * (TauCeti.genus k F : ℤ) - (i : ℤ)),
          classSumB_functional_eq hF hex hD₁ (2 * (TauCeti.genus k F : ℤ) - (i : ℤ) - 1),
          classSumB_functional_eq hF hex hD₁ (2 * (TauCeti.genus k F : ℤ) - (i : ℤ) - 2)]
        have h1 : 2 * (TauCeti.genus k F : ℤ) - (i : ℤ) + 1 - (TauCeti.genus k F : ℤ) =
            (TauCeti.genus k F : ℤ) + 1 - (i : ℤ) := by ring
        have h2 : 2 * (TauCeti.genus k F : ℤ) - 2 - (2 * (TauCeti.genus k F : ℤ) - (i : ℤ)) =
            (i : ℤ) - 2 := by ring
        have h3 : 2 * (TauCeti.genus k F : ℤ) - (i : ℤ) - 1 + 1 - (TauCeti.genus k F : ℤ) =
            (TauCeti.genus k F : ℤ) - (i : ℤ) := by ring
        have h4 : 2 * (TauCeti.genus k F : ℤ) - 2 -
            (2 * (TauCeti.genus k F : ℤ) - (i : ℤ) - 1) = (i : ℤ) - 1 := by ring
        have h5 : 2 * (TauCeti.genus k F : ℤ) - (i : ℤ) - 2 + 1 - (TauCeti.genus k F : ℤ) =
            (TauCeti.genus k F : ℤ) - 1 - (i : ℤ) := by ring
        have h6 : 2 * (TauCeti.genus k F : ℤ) - 2 -
            (2 * (TauCeti.genus k F : ℤ) - (i : ℤ) - 2) = (i : ℤ) := by ring
        rw [h1, h2, h3, h4, h5, h6]
    _ = (Nat.card k : ℚ) ^ (TauCeti.genus k F : ℤ) *
          ((classSumB hF (i : ℤ) : ℚ) -
            ((Nat.card k : ℚ) + 1) * (classSumB hF ((i : ℤ) - 1) : ℚ) +
            (Nat.card k : ℚ) * (classSumB hF ((i : ℤ) - 2) : ℚ)) := by
        have hp1 : (Nat.card k : ℚ) ^ (i : ℤ) *
            (Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) + 1 - (i : ℤ)) =
            (Nat.card k : ℚ) ^ (TauCeti.genus k F : ℤ) * (Nat.card k : ℚ) := by
          rw [← zpow_add₀ hq_ne, ← zpow_add_one₀ hq_ne]
          congr 1; ring
        have hp2 : (Nat.card k : ℚ) ^ (i : ℤ) *
            (Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) - (i : ℤ)) =
            (Nat.card k : ℚ) ^ (TauCeti.genus k F : ℤ) := by
          rw [← zpow_add₀ hq_ne]; congr 1; ring
        have hp3 : (Nat.card k : ℚ) ^ (i : ℤ) *
            ((Nat.card k : ℚ) * (Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) - 1 - (i : ℤ))) =
            (Nat.card k : ℚ) ^ (TauCeti.genus k F : ℤ) := by
          rw [← zpow_one_add₀ hq_ne, ← zpow_add₀ hq_ne]; congr 1; ring
        calc (Nat.card k : ℚ) ^ (i : ℤ) *
              ((Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) + 1 - (i : ℤ)) *
                  (classSumB hF ((i : ℤ) - 2) : ℚ) -
                ((Nat.card k : ℚ) + 1) *
                  ((Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) - (i : ℤ)) *
                    (classSumB hF ((i : ℤ) - 1) : ℚ)) +
                (Nat.card k : ℚ) *
                  ((Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) - 1 - (i : ℤ)) *
                    (classSumB hF (i : ℤ) : ℚ)))
            = ((Nat.card k : ℚ) ^ (i : ℤ) *
                (Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) + 1 - (i : ℤ))) *
                (classSumB hF ((i : ℤ) - 2) : ℚ) -
              ((Nat.card k : ℚ) + 1) *
                ((Nat.card k : ℚ) ^ (i : ℤ) *
                  (Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) - (i : ℤ))) *
                (classSumB hF ((i : ℤ) - 1) : ℚ) +
              ((Nat.card k : ℚ) ^ (i : ℤ) *
                ((Nat.card k : ℚ) *
                  (Nat.card k : ℚ) ^ ((TauCeti.genus k F : ℤ) - 1 - (i : ℤ)))) *
                (classSumB hF (i : ℤ) : ℚ) := by ring
          _ = (Nat.card k : ℚ) ^ (TauCeti.genus k F : ℤ) *
                ((classSumB hF (i : ℤ) : ℚ) -
                  ((Nat.card k : ℚ) + 1) * (classSumB hF ((i : ℤ) - 1) : ℚ) +
                  (Nat.card k : ℚ) * (classSumB hF ((i : ℤ) - 2) : ℚ)) := by
              rw [hp1, hp2, hp3]; ring
    _ = ((Nat.card k : ℚ) - 1) *
          ((Nat.card k : ℚ) ^ (TauCeti.genus k F : ℤ) *
            ((PowerSeries.coeff i (clearedZetaSeries k F) : ℤ) : ℚ)) := by
        rw [← hR]; ring

/-- Exact degree $\deg L_{F/k} = 2g$. -/
theorem natDegree_zetaPolynomial (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1) :
    (zetaPolynomial k F).natDegree = 2 * TauCeti.genus k F := by
  have hle : (zetaPolynomial k F).natDegree ≤ 2 * TauCeti.genus k F := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun n hn ↦ coeff_zetaPolynomial_of_gt k F hn
  have h2g : (zetaPolynomial k F).coeff (2 * TauCeti.genus k F) =
      (Nat.card k : ℤ) ^ TauCeti.genus k F := by
    have h := pow_mul_coeff_zetaPolynomial_sub hF hex hD₁ (i := 0) (Nat.zero_le _)
    simp only [pow_zero, one_mul, Nat.sub_zero, coeff_zero_zetaPolynomial hF, mul_one] at h
    exact h
  have hne : (zetaPolynomial k F).coeff (2 * TauCeti.genus k F) ≠ 0 := by
    rw [h2g]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

/-- Evaluation at $T = 1$: $L_{F/k}(1) = h_F$. -/
theorem eval_one_zetaPolynomial (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1) :
    (zetaPolynomial k F).eval 1 = (TauCeti.Divisor.classNumber hF : ℤ) := by
  have htel : ∀ N : ℕ,
      ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n (clearedZetaSeries k F) =
        (effectiveDivisorCount k F N : ℤ) -
          (Nat.card k : ℤ) * (if N = 0 then 0 else (effectiveDivisorCount k F (N - 1) : ℤ)) := by
    intro N
    induction N with
    | zero =>
      simp [coeff_clearedZetaSeries]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, coeff_clearedZetaSeries]
      cases N with
      | zero => simp; ring
      | succ m => simp; ring
  have hsum_eq : (zetaPolynomial k F).eval 1 =
      ∑ n ∈ Finset.range (2 * TauCeti.genus k F + 2),
        PowerSeries.coeff n (clearedZetaSeries k F) := by
    rw [Finset.sum_range_succ]
    have hlast : PowerSeries.coeff (2 * TauCeti.genus k F + 1) (clearedZetaSeries k F) = 0 := by
      have h := congrArg (PowerSeries.coeff (2 * TauCeti.genus k F + 1))
        (coe_zetaPolynomial hF hex hD₁)
      rw [Polynomial.coeff_coe, coeff_zetaPolynomial_of_gt k F (by omega)] at h
      exact h.symm
    rw [hlast, add_zero]
    change (Polynomial.evalRingHom (1 : ℤ)) (zetaPolynomial k F) = _
    rw [zetaPolynomial, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Polynomial.eval_monomial]
  rw [hsum_eq, htel (2 * TauCeti.genus k F + 1)]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hq_gt : 1 < Nat.card k := Finite.one_lt_card
  have hq_sub_ne : ((Nat.card k : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < (Nat.card k : ℚ) := by exact_mod_cast hq_gt
    linarith
  suffices hQ :
      ((Nat.card k : ℚ) - 1) *
          ((effectiveDivisorCount k F (2 * TauCeti.genus k F + 1) : ℚ) -
            (Nat.card k : ℚ) * (effectiveDivisorCount k F (2 * TauCeti.genus k F) : ℚ)) =
        ((Nat.card k : ℚ) - 1) * (TauCeti.Divisor.classNumber hF : ℚ) by
    have hcancel := mul_left_cancel₀ hq_sub_ne hQ
    exact_mod_cast hcancel
  have hB1 := classSumB_of_gt hF hex hD₁
    (m := (2 * TauCeti.genus k F + 1 : ℕ)) (by omega)
  have hB0 := classSumB_of_gt hF hex hD₁
    (m := (2 * TauCeti.genus k F : ℕ)) (by omega)
  simp only [classSumB, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Int.cast_add,
    Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one] at hB1 hB0
  have he1 : ((2 * TauCeti.genus k F + 1 : ℕ) : ℤ) + 1 - (TauCeti.genus k F : ℤ) =
      ((TauCeti.genus k F : ℤ) + 1) + 1 := by omega
  have he0 : ((2 * TauCeti.genus k F : ℕ) : ℤ) + 1 - (TauCeti.genus k F : ℤ) =
      (TauCeti.genus k F : ℤ) + 1 := by omega
  rw [he1, zpow_add_one₀ (Nat.cast_ne_zero.mpr Finite.card_pos.ne')] at hB1
  rw [he0] at hB0
  have hB0' := congrArg (· * (Nat.card k : ℚ)) hB0
  linarith

/-- Degree-$1$ coefficient formula valid for ALL genera $g \ge 0$:
$[T^1] L_{F/k}(T) = \#\{P \mid \deg P = 1\} - (q + 1)$. -/
theorem coeff_one_zetaPolynomial (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Finite k]
    (hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1) :
    (zetaPolynomial k F).coeff 1 =
      (Nat.card {P : TauCeti.Place k F // P.degree = 1} : ℤ) - ((Nat.card k : ℤ) + 1) := by
  by_cases hg : 1 ≤ TauCeti.genus k F
  · exact coeff_one_zetaPolynomial_of_pos_genus hF hg
  · have hg0 : TauCeti.genus k F = 0 := by omega
    have hcoeff1 : PowerSeries.coeff 1 (clearedZetaSeries k F) = 0 := by
      have h := congrArg (PowerSeries.coeff 1) (coe_zetaPolynomial hF hex hD₁)
      rw [Polynomial.coeff_coe, coeff_zetaPolynomial_of_gt k F (by omega)] at h
      exact h.symm
    rw [coeff_clearedZetaSeries, effectiveDivisorCount_zero hF, effectiveDivisorCount_one hF,
      Nat.cast_one, mul_one] at hcoeff1
    rw [coeff_zetaPolynomial_of_gt k F (by omega)]
    exact hcoeff1.symm

/-- For the rational function field `RatFunc k`, $L_{k(t)/k}(T) = 1$. -/
theorem ratFunc_zetaPolynomial_eq_one :
    zetaPolynomial k (RatFunc k) = 1 := by
  have hF := TauCeti.IsFunctionField.ratFunc k
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  by_cases hn : n = 0
  · subst hn
    simp [coeff_zero_zetaPolynomial hF]
  · rw [coeff_zetaPolynomial_of_gt k (RatFunc k) (by rw [TauCeti.genus_ratFunc]; omega),
      Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

/-- For `RatFunc k` over a finite field $k$, the number of degree-$1$ places is $|k| + 1$. -/
theorem ratFunc_natCard_rationalPlaces [Finite k] :
    Nat.card {P : TauCeti.Place k (RatFunc k) // P.degree = 1} = Nat.card k + 1 := by
  have hF := TauCeti.IsFunctionField.ratFunc k
  have hex : IsIntegrallyClosedIn k (RatFunc k) :=
    TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp (TauCeti.algebraicClosure_ratFunc k)
  have hD₁ : ∃ D₁ : TauCeti.Divisor k (RatFunc k), TauCeti.Divisor.degree D₁ = 1 :=
    ⟨WeilDivisor.ofPoint (TauCeti.Place.infty k), by
      rw [TauCeti.Divisor.degree_ofPoint, TauCeti.Place.degree_infty, Nat.cast_one]⟩
  have h := coeff_one_zetaPolynomial hF hex hD₁
  rw [ratFunc_zetaPolynomial_eq_one, Polynomial.coeff_one] at h
  simp only [one_ne_zero, ↓reduceIte] at h
  omega

end ZetaPolynomial

end PaperLib.FunctionField
