module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskTower
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuation Geometry and Residue Embeddings of a Sathaye Disk Tower

Given a `DiskTower D` over a DVR `V` and an ambient field `Ω` with `ιK : K[X] →+* Ω` and a
valuation subring `A : ValuationSubring Ω` dominating `V[X]_{(π)}`, this module proves:
1. `exists_baseResidueHom`: the residue field embedding `φ_K0 : D.K0 →+* ResidueField A` agreeing
   with `IsLocalRing.residue A` on `V[X]`.
2. `evalZ_mem_of_evalZt_mem`: weighted valuation dominance — `Z_t(x) ∈ A` implies `Z_j(x) ∈ A`
   for all `j ≤ T.t`.
3. `minpoly_towerField_eq` & `minpoly_towerField_separable`: explicit formula and separability for
   `minpoly (K_j) (z_j)`.
4. `exists_residueTowerHom` & `residueTowerHom_unique`: unique residue embedding
   `σ_x : K_t →+* κ_Ω` extending `φ_K0` with `σ_x(z_j) = ψ(Z_j(x))`.
5. `valuation_evalZ_sub_mul_pow`, `valuation_sub_eq_of_first_ne`, `valuation_evalZ_deriv_mul_pow`,
   and `Q_roots_nodup_and_card`: master valuation difference and derivative formulas with jump sum
   `s_j = ∑_{i < j} r_{i+1}`, yielding separability of `Q_t`.
6. `isUnit_vandermonde_of_distinct_embeddings`: Dedekind-lemma invertibility of the tower
   Vandermonde matrix over `A`.
-/

open scoped Polynomial

namespace Polynomial.PlaneFibration

/-! ### 1. Cumulative Valuation Jump Sum and Valuation Helpers -/

/-- Cumulative valuation jump `s_j = ∑_{i < j} r_{i+1}`. -/
@[expose] public def towerJumpSum (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => towerJumpSum r j + r (j + 1)

@[simp] public theorem towerJumpSum_zero (r : ℕ → ℕ) : towerJumpSum r 0 = 0 := rfl

@[simp] public theorem towerJumpSum_succ (r : ℕ → ℕ) (j : ℕ) :
    towerJumpSum r (j + 1) = towerJumpSum r j + r (j + 1) := rfl

public theorem towerJumpSum_strictMono {r : ℕ → ℕ} {t : ℕ}
    (hr : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ r j) {i j : ℕ} (hij : i < j) (hjt : j ≤ t) :
    towerJumpSum r i < towerJumpSum r j := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hrk : 1 ≤ r (k + 1) := hr (k + 1) (Nat.succ_pos k) hjt
    rw [towerJumpSum_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · have := ih hlt (Nat.le_of_succ_le hjt); omega
    · omega

private theorem residue_eq_zero_iff_val_lt_one {Ω : Type*} [Field Ω]
    (A : ValuationSubring Ω) (a : A) :
    IsLocalRing.residue A a = 0 ↔ A.valuation (a : Ω) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]

private theorem val_eq_one_of_residue_ne_zero {Ω : Type*} [Field Ω]
    (A : ValuationSubring Ω) {a : A} (h : IsLocalRing.residue A a ≠ 0) :
    A.valuation (a : Ω) = 1 := by
  rcases A.valuation_lt_one_or_eq_one a with hlt | heq
  · exact absurd ((residue_eq_zero_iff_val_lt_one A a).mpr hlt) h
  · exact heq

private theorem val_sum_lt_of_forall_lt {Ω : Type*} [Field Ω]
    (A : ValuationSubring Ω) {ι : Type*} (s : Finset ι) {f : ι → Ω} {b : A.ValueGroup}
    (hb : 0 < b) (hf : ∀ i ∈ s, A.valuation (f i) < b) :
    A.valuation (∑ i ∈ s, f i) < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact lt_of_le_of_lt (A.valuation.map_add _ _)
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem eval₂_finset_sum {R S ι : Type*} [Semiring R] [CommSemiring S] (φ : R →+* S)
    (s : Finset ι) (f : ι → R[X]) (x : S) :
    (∑ i ∈ s, f i).eval₂ φ x = ∑ i ∈ s, (f i).eval₂ φ x :=
  map_sum (Polynomial.eval₂RingHom φ x) f s

private theorem pow_sub_pow_eq_sub_mul_sum {R : Type*} [CommRing R] (a b : R) (d : ℕ) :
    a ^ d - b ^ d = (a - b) * ∑ l ∈ Finset.range d, a ^ l * b ^ (d - 1 - l) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = b * (a ^ k - b ^ k) + (a - b) * a ^ k := by
      rw [pow_succ, pow_succ]; ring
    rw [hsplit, ih]; congr 1
    rw [← mul_assoc, mul_comm b (a - b), mul_assoc]; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l < k := Finset.mem_range.mp hl
    rw [show k - l = (k - 1 - l) + 1 by omega, pow_succ]; ring

private theorem val_pow_sub_pow_le {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)
    {a b : Ω} (ha : a ∈ A) (hb : b ∈ A) (d : ℕ) :
    A.valuation (a ^ d - b ^ d) ≤ A.valuation (a - b) := by
  rw [pow_sub_pow_eq_sub_mul_sum, map_mul]
  have hle : A.valuation (∑ l ∈ Finset.range d, a ^ l * b ^ (d - 1 - l)) ≤ 1 :=
    (A.valuation_le_one_iff _).mpr (sum_mem fun l _ ↦ mul_mem (pow_mem ha _) (pow_mem hb _))
  exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq (mul_one _)

private theorem val_monomProd_sub_lt {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)
    (e : ℕ → ℕ) {u w : ℕ → Ω} {j : ℕ} {b : A.ValueGroup} (hb : 0 < b)
    (hu : ∀ i < j, u i ∈ A) (hw : ∀ i < j, w i ∈ A)
    (hdiff : ∀ i < j, A.valuation (u i - w i) < b) (n : ℕ) :
    A.valuation (monomProd e u j n - monomProd e w j n) < b := by
  induction j with
  | zero =>
    rw [monomProd_eq, monomProd_eq, Finset.range_zero, Finset.prod_empty, Finset.prod_empty,
      sub_self, map_zero]
    exact hb
  | succ k ih =>
    rw [monomProd_eq, monomProd_eq, Finset.prod_range_succ, Finset.prod_range_succ]
    change A.valuation (monomProd e u k n * u k ^ towerDigit e k n -
      monomProd e w k n * w k ^ towerDigit e k n) < b
    have hsplit : monomProd e u k n * u k ^ towerDigit e k n -
        monomProd e w k n * w k ^ towerDigit e k n =
        (monomProd e u k n - monomProd e w k n) * u k ^ towerDigit e k n +
        monomProd e w k n * (u k ^ towerDigit e k n - w k ^ towerDigit e k n) := by ring
    rw [hsplit]
    have h1 : A.valuation
        ((monomProd e u k n - monomProd e w k n) * u k ^ towerDigit e k n) < b := by
      rw [map_mul]
      have hih := ih (fun i hi ↦ hu i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hw i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hdiff i (Nat.lt_succ_of_lt hi))
      have huk : A.valuation (u k ^ towerDigit e k n) ≤ 1 :=
        (A.valuation_le_one_iff _).mpr (pow_mem (hu k (Nat.lt_succ_self k)) _)
      exact ((mul_le_mul_of_nonneg_left huk zero_le).trans_eq (mul_one _)).trans_lt hih
    have h2 : A.valuation
        (monomProd e w k n * (u k ^ towerDigit e k n - w k ^ towerDigit e k n)) < b := by
      rw [map_mul]
      have hmw : A.valuation (monomProd e w k n) ≤ 1 :=
        (A.valuation_le_one_iff _).mpr (by
          rw [monomProd_eq]
          exact prod_mem fun i hi ↦ pow_mem (hw i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))) _)
      have hpow : A.valuation (u k ^ towerDigit e k n - w k ^ towerDigit e k n) < b :=
        lt_of_le_of_lt (val_pow_sub_pow_le A (hu k (Nat.lt_succ_self k))
          (hw k (Nat.lt_succ_self k)) _) (hdiff k (Nat.lt_succ_self k))
      exact ((mul_le_mul_of_nonneg_right hmw zero_le).trans_eq (one_mul _)).trans_lt hpow
    exact lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt h1 h2)

/-! ### 2. Base Residue Field Embedding `D.K0 →+* ResidueField A` -/

section DvrTower

variable {V K κ : Type*}
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K]
  [Field κ] [CharZero κ]

/-- Every element of `D.K0 = κ(f)` writes as `D.ι a / D.ι b` with `b ≠ 0`. -/
public theorem exists_div_eq_of_mem_K0 (D : DvrPlaneRing V K κ) (x : D.K0) :
    ∃ a b : κ[X], b ≠ 0 ∧ x * D.ι b = D.ι a := by
  let S : IntermediateField κ (RatFunc κ) :=
    { carrier := { z : RatFunc κ | ∃ a b : κ[X], b ≠ 0 ∧
        z * algebraMap κ[X] (RatFunc κ) (b.comp D.f) =
          algebraMap κ[X] (RatFunc κ) (a.comp D.f) }
      mul_mem' := by
        rintro z₁ z₂ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        rw [Polynomial.mul_comp, Polynomial.mul_comp, map_mul, map_mul]
        linear_combination h₁ * (z₂ * algebraMap κ[X] (RatFunc κ) (b₂.comp D.f)) +
          algebraMap κ[X] (RatFunc κ) (a₁.comp D.f) * h₂
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp,
          map_add, map_mul, map_mul, map_mul]
        linear_combination h₁ * algebraMap κ[X] (RatFunc κ) (b₂.comp D.f) +
          h₂ * algebraMap κ[X] (RatFunc κ) (b₁.comp D.f)
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro z ⟨a, b, hb, h⟩
        have hcomp_ne : ∀ p : κ[X], p ≠ 0 →
            algebraMap κ[X] (RatFunc κ) (p.comp D.f) ≠ 0 := fun p hp h0 ↦ by
          have hι0 : D.ι p = 0 := Subtype.ext h0
          exact hp (D.ι_injective (hι0.trans (map_zero D.ι).symm))
        by_cases ha : a = 0
        · rw [ha, Polynomial.zero_comp, map_zero] at h
          have hz0 : z = 0 := (mul_eq_zero.mp h).resolve_right (hcomp_ne b hb)
          rw [hz0, inv_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
        · have hz0 : z ≠ 0 := fun h0 ↦ by
            rw [h0, zero_mul] at h; exact hcomp_ne a ha h.symm
          refine ⟨b, a, ha, ?_⟩
          rw [← h, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
      algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, 1, one_ne_zero, by
        simp [IsScalarTower.algebraMap_apply κ κ[X] (RatFunc κ)]⟩ }
  have hle : D.K0 ≤ S := by
    rw [D.K0_eq_adjoin, IntermediateField.adjoin_le_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  obtain ⟨a, b, hb, hab⟩ := hle x.2
  exact ⟨a, b, hb, Subtype.ext hab⟩

/-- Constructs the residue embedding `φ_K0 : D.K0 →+* ResidueField A` satisfying
`φ_K0 (D.ι (p.map D.res)) = residue A ⟨ιK (p.map (algebraMap V K)), _⟩` for `p : V[X]`. -/
public theorem exists_baseResidueHom {Ω : Type*} [Field Ω]
    (D : DvrPlaneRing V K κ) (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hA_lt : ∀ p : V[X],
      A.valuation (ιK (p.map (algebraMap V K))) < 1 ↔ Polynomial.C D.π ∣ p) :
    ∃ φ : D.K0 →+* IsLocalRing.ResidueField A,
      ∀ p : V[X], φ (D.ι (p.map D.res)) =
        IsLocalRing.residue A ⟨ιK (p.map (algebraMap V K)), hA_V p⟩ := by
  let ψ := IsLocalRing.residue A
  let rVX : V[X] →+* IsLocalRing.ResidueField A :=
    { toFun := fun p ↦ ψ ⟨ιK (p.map (algebraMap V K)), hA_V p⟩
      map_one' := by convert map_one ψ using 1; exact congrArg ψ (Subtype.ext (by simp))
      map_mul' := fun p q ↦ by
        rw [← map_mul ψ]; exact congrArg ψ (Subtype.ext (by simp))
      map_zero' := by convert map_zero ψ using 1; exact congrArg ψ (Subtype.ext (by simp))
      map_add' := fun p q ↦ by
        rw [← map_add ψ]; exact congrArg ψ (Subtype.ext (by simp)) }
  have hrVX_zero : ∀ p : V[X], rVX p = 0 ↔ p.map D.res = 0 := fun p ↦ by
    change ψ ⟨ιK (p.map (algebraMap V K)), hA_V p⟩ = 0 ↔ _
    rw [residue_eq_zero_iff_val_lt_one, hA_lt p, (map_res_eq_zero_iff_dvd_C D.res D.hker p).symm]
  have hsurj : Function.Surjective (Polynomial.mapRingHom D.res) :=
    Polynomial.map_surjective D.res D.hres_surj
  let lift : κ[X] → V[X] := fun q ↦ Classical.choose (hsurj q)
  have hlift : ∀ q : κ[X], (lift q).map D.res = q := fun q ↦ Classical.choose_spec (hsurj q)
  have hrVX_eq : ∀ p₁ p₂ : V[X], p₁.map D.res = p₂.map D.res → rVX p₁ = rVX p₂ :=
    fun p₁ p₂ h ↦ by
      rw [← sub_eq_zero, ← map_sub, hrVX_zero, Polynomial.map_sub, h, sub_self]
  let φP : κ[X] →+* IsLocalRing.ResidueField A :=
    { toFun := fun q ↦ rVX (lift q)
      map_one' := (hrVX_eq (lift 1) 1 (by rw [hlift, Polynomial.map_one])).trans (map_one rVX)
      map_mul' := fun q₁ q₂ ↦
        (hrVX_eq _ _ (by rw [hlift, Polynomial.map_mul, hlift, hlift])).trans (map_mul rVX _ _)
      map_zero' := (hrVX_eq (lift 0) 0 (by rw [hlift, Polynomial.map_zero])).trans (map_zero rVX)
      map_add' := fun q₁ q₂ ↦
        (hrVX_eq _ _ (by rw [hlift, Polynomial.map_add, hlift, hlift])).trans (map_add rVX _ _) }
  have hφP_map : ∀ p : V[X], φP (p.map D.res) = rVX p := fun p ↦
    hrVX_eq (lift (p.map D.res)) p (hlift (p.map D.res))
  have hφP_inj : Function.Injective φP := by
    intro q₁ q₂ h
    have hm := (hrVX_zero (lift q₁ - lift q₂)).mp (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rw [Polynomial.map_sub, hlift, hlift] at hm; exact sub_eq_zero.mp hm
  have hφP_ne : ∀ b : κ[X], b ≠ 0 → φP b ≠ 0 :=
    fun b hb h0 ↦ hb (hφP_inj (h0.trans (map_zero φP).symm))
  let num : D.K0 → κ[X] := fun x ↦ Classical.choose (exists_div_eq_of_mem_K0 D x)
  let den : D.K0 → κ[X] := fun x ↦
    Classical.choose (Classical.choose_spec (exists_div_eq_of_mem_K0 D x))
  have hden_ne : ∀ x : D.K0, den x ≠ 0 :=
    fun x ↦ (Classical.choose_spec (Classical.choose_spec (exists_div_eq_of_mem_K0 D x))).1
  have hfrac : ∀ x : D.K0, x * D.ι (den x) = D.ι (num x) :=
    fun x ↦ (Classical.choose_spec (Classical.choose_spec (exists_div_eq_of_mem_K0 D x))).2
  have hwell : ∀ (x : D.K0) (a b : κ[X]), b ≠ 0 → x * D.ι b = D.ι a →
      φP (num x) / φP (den x) = φP a / φP b := by
    intro x a b hb hab
    have heq : num x * b = a * den x := D.ι_injective (by
      rw [map_mul, map_mul, ← hfrac x, ← hab]; ring)
    rw [div_eq_div_iff (hφP_ne (den x) (hden_ne x)) (hφP_ne b hb), ← map_mul, ← map_mul, heq]
  let φ : D.K0 →+* IsLocalRing.ResidueField A :=
    { toFun := fun x ↦ φP (num x) / φP (den x)
      map_one' := by rw [hwell 1 1 1 one_ne_zero (by simp), map_one, div_one]
      map_mul' := fun x y ↦ by
        have hmul : (x * y) * D.ι (den x * den y) = D.ι (num x * num y) := by
          rw [map_mul, map_mul, ← hfrac x, ← hfrac y]; ring
        rw [hwell _ _ _ (mul_ne_zero (hden_ne x) (hden_ne y)) hmul,
          map_mul, map_mul, div_mul_div_comm]
      map_zero' := by rw [hwell 0 0 1 one_ne_zero (by simp), map_zero, zero_div]
      map_add' := fun x y ↦ by
        have hadd : (x + y) * D.ι (den x * den y) = D.ι (num x * den y + num y * den x) := by
          rw [map_add, map_mul, map_mul, map_mul, ← hfrac x, ← hfrac y]; ring
        rw [hwell _ _ _ (mul_ne_zero (hden_ne x) (hden_ne y)) hadd, map_add, map_mul, map_mul,
          map_mul, div_add_div _ _ (hφP_ne _ (hden_ne x)) (hφP_ne _ (hden_ne y))]
        congr 1; ring }
  refine ⟨φ, fun p ↦ ?_⟩
  change φP (num (D.ι (p.map D.res))) / φP (den (D.ι (p.map D.res))) = rVX p
  rw [hwell (D.ι (p.map D.res)) (p.map D.res) 1 one_ne_zero (by simp), map_one, div_one,
    hφP_map p]

/-! ### 3. Weighted Valuation Dominance (`Z_t(x) ∈ A → ∀ j ≤ T.t, Z_j(x) ∈ A`) -/

/-- Evaluates the tower relation `T.hrel j` in `Ω` at any `x : Ω`. -/
private theorem evalZ_rel {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) (ιK : K[X] →+* Ω)
    {j : ℕ} (hj : j < T.t) (x : Ω) :
    (ιK (Polynomial.C (algebraMap V K D.π))) ^ (T.r (j + 1)) *
        ((T.Z (j + 1)).map ιK).eval x =
      (((T.Z j).map ιK).eval x) ^ (T.e j) +
        ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
          ιK ((T.c j n).map (algebraMap V K)) *
            monomProd T.e (fun i ↦ ((T.Z i).map ιK).eval x) (j + 1) n := by
  have hmap := congrArg (fun P : K[X][X] ↦ (P.map ιK).eval x) (T.hrel j hj)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_sum, D.embedVX_apply, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_pow, eval_finset_sum] at hmap
  have hπ : ιK (Polynomial.C (algebraMap V K (D.π ^ T.r (j + 1)))) =
      (ιK (Polynomial.C (algebraMap V K D.π))) ^ (T.r (j + 1)) := by
    rw [map_pow, map_pow, map_pow]
  rw [hπ] at hmap
  convert hmap using 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1; rw [monomProd_eq, monomProd_eq, Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ by rw [Polynomial.map_pow, Polynomial.eval_pow]

/-- **Weighted valuation dominance**: if `((T.Z T.t).map ιK).eval x ∈ A`, then
`((T.Z j).map ιK).eval x ∈ A` for every `j ≤ T.t`. -/
public theorem evalZ_mem_of_evalZt_mem {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1)
    {x : Ω} (hxt : ((T.Z T.t).map ιK).eval x ∈ A) :
    ∀ j ≤ T.t, ((T.Z j).map ιK).eval x ∈ A := by
  let v := A.valuation
  let u : ℕ → Ω := fun j ↦ ((T.Z j).map ιK).eval x
  let Dt : ℕ := towerDeg T.e T.t
  have het : ∀ i < T.t, 0 < T.e i := fun i hi ↦ T.he_pos hi
  have hDt_pos : 0 < Dt := towerDeg_pos het
  let q : ℕ → ℕ := fun j ↦ Dt / towerDeg T.e j
  have hq_mul : ∀ j ≤ T.t, q j * towerDeg T.e j = Dt := fun j hj ↦
    Nat.div_mul_cancel (towerDeg_dvd_of_le T.e hj)
  have hq_pos : ∀ j ≤ T.t, 0 < q j := fun j hj ↦ by
    have hmul := hq_mul j hj; by_contra h0; have : q j = 0 := by omega
    rw [this, zero_mul] at hmul; omega
  let W : ℕ → A.ValueGroup := fun j ↦ (v (u j)) ^ (q j)
  by_contra hnot
  push Not at hnot
  obtain ⟨j₁, hj₁_le, hj₁_not⟩ := hnot
  have h1_lt_v : 1 < v (u j₁) :=
    lt_of_not_ge fun h ↦ hj₁_not ((A.valuation_le_one_iff _).mp h)
  have h1_lt_W1 : 1 < W j₁ := one_lt_pow₀ h1_lt_v (Nat.ne_of_gt (hq_pos j₁ hj₁_le))
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (Finset.range (T.t + 1)) W
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hj₀_le : j₀ ≤ T.t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem)
  have hW_gt : 1 < W j₀ :=
    lt_of_lt_of_le h1_lt_W1 (hj₀_max j₁ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₁_le)))
  have hWt_le : W T.t ≤ 1 := by
    have hqt : q T.t = 1 := Nat.div_self hDt_pos
    change (v (u T.t)) ^ (q T.t) ≤ 1
    rw [hqt, pow_one]; exact (A.valuation_le_one_iff _).mpr hxt
  have hj₀_lt : j₀ < T.t := by
    rcases Nat.eq_or_lt_of_le hj₀_le with rfl | hlt
    · exact absurd (lt_of_lt_of_le hW_gt hWt_le) (lt_irrefl _)
    · exact hlt
  have hrel := evalZ_rel T ιK hj₀_lt x
  have hLHS_eq : (u j₀) ^ (T.e j₀) =
      (ιK (Polynomial.C (algebraMap V K D.π))) ^ (T.r (j₀ + 1)) * u (j₀ + 1) +
        (-(∑ n ∈ Finset.range (towerDeg T.e (j₀ + 1)),
          ιK ((T.c j₀ n).map (algebraMap V K)) * monomProd T.e u (j₀ + 1) n)) :=
    eq_add_neg_of_add_eq hrel.symm
  have hpow_LHS : (v ((u j₀) ^ (T.e j₀))) ^ Dt = (W j₀) ^ (towerDeg T.e (j₀ + 1)) := by
    rw [map_pow, ← pow_mul, towerDeg_succ]
    change (v (u j₀)) ^ (T.e j₀ * Dt) =
      ((v (u j₀)) ^ (q j₀)) ^ (T.e j₀ * towerDeg T.e j₀)
    rw [← pow_mul]; congr 1
    calc T.e j₀ * Dt = T.e j₀ * (q j₀ * towerDeg T.e j₀) := by rw [hq_mul j₀ hj₀_le]
      _ = q j₀ * (T.e j₀ * towerDeg T.e j₀) := by ring
  have hpow_lt : ∀ y : Ω, (v y) ^ Dt < (W j₀) ^ (towerDeg T.e (j₀ + 1)) →
      v y < v ((u j₀) ^ (T.e j₀)) := by
    intro y hy; by_contra hge
    have hle : (v ((u j₀) ^ (T.e j₀))) ^ Dt ≤ (v y) ^ Dt :=
      pow_le_pow_left' (not_lt.mp hge) Dt
    rw [hpow_LHS] at hle; exact not_lt_of_ge hle hy
  have hDj1_pos : 0 < towerDeg T.e (j₀ + 1) :=
    towerDeg_pos fun i hi ↦ het i (lt_of_lt_of_le hi (Nat.succ_le_of_lt hj₀_lt))
  have hterm1 : v ((ιK (Polynomial.C (algebraMap V K D.π))) ^ (T.r (j₀ + 1)) * u (j₀ + 1)) <
      v ((u j₀) ^ (T.e j₀)) := by
    apply hpow_lt
    rw [map_mul, map_pow, mul_pow, ← pow_mul]
    have hvu1 : (v (u (j₀ + 1))) ^ Dt = (W (j₀ + 1)) ^ (towerDeg T.e (j₀ + 1)) := by
      change (v (u (j₀ + 1))) ^ Dt =
        ((v (u (j₀ + 1))) ^ (q (j₀ + 1))) ^ (towerDeg T.e (j₀ + 1))
      rw [← pow_mul, hq_mul (j₀ + 1) (Nat.succ_le_of_lt hj₀_lt)]
    rw [hvu1]
    have hr_pos : 0 < T.r (j₀ + 1) * Dt :=
      Nat.mul_pos (T.hr_pos (j₀ + 1) (Nat.succ_pos j₀) (Nat.succ_le_of_lt hj₀_lt)) hDt_pos
    have hπ_pow_lt : (v (ιK (Polynomial.C (algebraMap V K D.π)))) ^ (T.r (j₀ + 1) * Dt) < 1 :=
      pow_lt_one₀ zero_le hπ_lt (Nat.ne_of_gt hr_pos)
    have hW1_le : (W (j₀ + 1)) ^ (towerDeg T.e (j₀ + 1)) ≤
        (W j₀) ^ (towerDeg T.e (j₀ + 1)) :=
      pow_le_pow_left' (hj₀_max (j₀ + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hj₀_lt))) _
    have hW0_pos : 0 < (W j₀) ^ (towerDeg T.e (j₀ + 1)) :=
      lt_trans (zero_lt_one' A.ValueGroup) (one_lt_pow₀ hW_gt (Nat.ne_of_gt hDj1_pos))
    calc (v (ιK (Polynomial.C (algebraMap V K D.π)))) ^ (T.r (j₀ + 1) * Dt) *
          (W (j₀ + 1)) ^ (towerDeg T.e (j₀ + 1))
        ≤ (v (ιK (Polynomial.C (algebraMap V K D.π)))) ^ (T.r (j₀ + 1) * Dt) *
          (W j₀) ^ (towerDeg T.e (j₀ + 1)) := mul_le_mul_of_nonneg_left hW1_le zero_le
      _ < 1 * (W j₀) ^ (towerDeg T.e (j₀ + 1)) := mul_lt_mul_of_pos_right hπ_pow_lt hW0_pos
      _ = (W j₀) ^ (towerDeg T.e (j₀ + 1)) := one_mul _
  have hterm2 : v (-(∑ n ∈ Finset.range (towerDeg T.e (j₀ + 1)),
      ιK ((T.c j₀ n).map (algebraMap V K)) * monomProd T.e u (j₀ + 1) n)) <
      v ((u j₀) ^ (T.e j₀)) := by
    rw [Valuation.map_neg]
    have hLHS_pos : 0 < v ((u j₀) ^ (T.e j₀)) := by
      have h1_lt : 1 < (v ((u j₀) ^ (T.e j₀))) ^ Dt := by
        rw [hpow_LHS]; exact one_lt_pow₀ hW_gt (Nat.ne_of_gt hDj1_pos)
      by_contra h0
      have hv0 : v ((u j₀) ^ (T.e j₀)) = 0 := le_antisymm (not_lt.mp h0) zero_le
      rw [hv0, zero_pow (Nat.ne_of_gt hDt_pos)] at h1_lt
      exact not_lt_of_ge zero_le h1_lt
    refine val_sum_lt_of_forall_lt A _ hLHS_pos fun n hn ↦ ?_
    have hn_lt : n < towerDeg T.e (j₀ + 1) := Finset.mem_range.mp hn
    apply hpow_lt
    rw [map_mul, mul_pow]
    have hc_le : (v (ιK ((T.c j₀ n).map (algebraMap V K)))) ^ Dt ≤ 1 :=
      pow_le_one₀ zero_le ((A.valuation_le_one_iff _).mpr (hA_V (T.c j₀ n)))
    have hmon_le : (v (monomProd T.e u (j₀ + 1) n)) ^ Dt ≤ (W j₀) ^ n := by
      rw [monomProd_eq, map_prod, ← Finset.prod_pow]
      calc ∏ i ∈ Finset.range (j₀ + 1), (v (u i ^ towerDigit T.e i n)) ^ Dt
          = ∏ i ∈ Finset.range (j₀ + 1), (W i) ^ (towerDigit T.e i n * towerDeg T.e i) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hi_le : i ≤ T.t :=
              le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hj₀_le
            rw [map_pow, ← pow_mul]
            change (v (u i)) ^ (towerDigit T.e i n * Dt) =
              ((v (u i)) ^ (q i)) ^ (towerDigit T.e i n * towerDeg T.e i)
            rw [← pow_mul]; congr 1
            calc towerDigit T.e i n * Dt
                = towerDigit T.e i n * (q i * towerDeg T.e i) := by rw [hq_mul i hi_le]
              _ = q i * (towerDigit T.e i n * towerDeg T.e i) := by ring
        _ ≤ ∏ i ∈ Finset.range (j₀ + 1),
              (W j₀) ^ (towerDigit T.e i n * towerDeg T.e i) := by
            refine Finset.prod_le_prod fun i hi ↦ ?_
            have hi_mem : i ∈ Finset.range (T.t + 1) := Finset.mem_range.mpr
              (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_succ (le_of_lt hj₀_lt)))
            exact pow_le_pow_left' (hj₀_max i hi_mem) _
        _ = (W j₀) ^ (∑ i ∈ Finset.range (j₀ + 1),
              towerDigit T.e i n * towerDeg T.e i) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ = (W j₀) ^ n := by
            rw [sum_towerDigit_mul_towerDeg
              (fun i hi ↦ het i (lt_of_lt_of_le hi (Nat.succ_le_of_lt hj₀_lt))) hn_lt]
    calc (v (ιK ((T.c j₀ n).map (algebraMap V K)))) ^ Dt *
          (v (monomProd T.e u (j₀ + 1) n)) ^ Dt
        ≤ 1 * (W j₀) ^ n := mul_le_mul' hc_le hmon_le
      _ = (W j₀) ^ n := one_mul _
      _ < (W j₀) ^ (towerDeg T.e (j₀ + 1)) := pow_lt_pow_right₀ hW_gt hn_lt
  have hbad : v ((u j₀) ^ (T.e j₀)) < v ((u j₀) ^ (T.e j₀)) := by
    conv_lhs => rw [hLHS_eq]
    exact lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt hterm1 hterm2)
  exact lt_irrefl _ hbad

/-! ### 4. Explicit Formula for `minpoly (K_j) (z_j)` and Separability -/

/-- Each coefficient in the explicit minimal polynomial of `z_j` lies in `D.towerField T.z j`. -/
public theorem minpoly_towerField_coeff_mem {D : DvrPlaneRing V K κ} (T : DiskTower D)
    (j k : ℕ) :
    algebraMap κ[X] (RatFunc κ)
      (∑ m ∈ Finset.range (towerDeg T.e j),
        ((T.c j (m + k * towerDeg T.e j)).map D.res).comp D.f *
          monomProd T.e T.z j m) ∈ D.towerField T.z j :=
  D.towerSubalg_mem_towerField T.z j
    (Subalgebra.sum_mem _ fun _ _ ↦ mul_mem (D.mem_towerSubalg_of_comp_f T.z j _)
      (Subalgebra.prod_mem _ fun _ hi ↦
        pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _))

/-- Explicit coefficients of `minpoly (D.towerField T.z j) (z_j)` over `D.towerField T.z j`. -/
public theorem minpoly_towerField_eq {D : DvrPlaneRing V K κ} (T : DiskTower D)
    {j : ℕ} (hj : j < T.t) :
    minpoly (D.towerField T.z j) (algebraMap κ[X] (RatFunc κ) (T.z j)) =
      Polynomial.X ^ (T.e j) +
        ∑ k ∈ Finset.range (T.e j),
          Polynomial.C (⟨algebraMap κ[X] (RatFunc κ)
            (∑ m ∈ Finset.range (towerDeg T.e j),
              ((T.c j (m + k * towerDeg T.e j)).map D.res).comp D.f *
                monomProd T.e T.z j m),
            minpoly_towerField_coeff_mem T j k⟩ : D.towerField T.z j) * Polynomial.X ^ k := by
  let Kj := D.towerField T.z j
  let zjRat : RatFunc κ := algebraMap κ[X] (RatFunc κ) (T.z j)
  let coef : ℕ → Kj := fun k ↦
    ⟨algebraMap κ[X] (RatFunc κ)
      (∑ m ∈ Finset.range (towerDeg T.e j),
        ((T.c j (m + k * towerDeg T.e j)).map D.res).comp D.f *
          monomProd T.e T.z j m),
      minpoly_towerField_coeff_mem T j k⟩
  let P : Kj[X] := Polynomial.X ^ (T.e j) +
    ∑ k ∈ Finset.range (T.e j), Polynomial.C (coef k) * Polynomial.X ^ k
  have hsum_deg :
      (∑ k ∈ Finset.range (T.e j), Polynomial.C (coef k) * Polynomial.X ^ k).degree <
      (Polynomial.X ^ (T.e j) : Kj[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro k hk
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k (coef k))
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
  have hP_monic : P.Monic := (Polynomial.monic_X_pow (T.e j)).add_of_left hsum_deg
  have hP_deg : P.natDegree = T.e j := by
    have hd : P.degree = (Polynomial.X ^ (T.e j) : Kj[X]).degree :=
      Polynomial.degree_add_eq_left_of_degree_lt hsum_deg
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, Polynomial.degree_X_pow] at hd
    exact WithBot.coe_injective hd
  have hP_eval : Polynomial.aeval zjRat P = 0 := by
    have hej : ∀ i < j, 0 < T.e i := fun i hi ↦ T.he_pos (lt_trans hi hj)
    have hrel_z : (T.z j) ^ (T.e j) +
        ∑ n ∈ Finset.range (towerDeg T.e (j + 1)),
          ((T.c j n).map D.res).comp D.f * monomProd T.e T.z (j + 1) n = 0 := by
      have h1 := T.z_pow_eq_sum hj
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [Polynomial.map_neg, Polynomial.neg_comp, neg_mul, neg_add_cancel]
    have hrel_rat := congrArg (algebraMap κ[X] (RatFunc κ)) hrel_z
    rw [map_add, map_pow, map_sum, map_zero, towerDeg_succ,
      DvrPlaneRing.sum_range_mul_eq] at hrel_rat
    rw [← hrel_rat]
    simp only [P, map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < T.e j := Finset.mem_range.mp hk
    change algebraMap κ[X] (RatFunc κ)
        (∑ m ∈ Finset.range (towerDeg T.e j),
          ((T.c j (m + k * towerDeg T.e j)).map D.res).comp D.f *
            monomProd T.e T.z j m) * zjRat ^ k = _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [monomProd_succ_add_mul T.z hej (Finset.mem_range.mp hm) hk_lt, map_mul, map_mul,
      map_pow, mul_assoc]
  have hint : IsIntegral Kj zjRat := ⟨P, hP_monic, hP_eval⟩
  have hdvd : minpoly Kj zjRat ∣ P := minpoly.dvd Kj zjRat hP_eval
  have hle : P.natDegree ≤ (minpoly Kj zjRat).natDegree := by
    rw [hP_deg, T.hmin_deg j hj]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hint) hP_monic hdvd hle).symm

/-- Every `minpoly (D.towerField T.z j) (z_j)` is separable (`CharZero` field). -/
public theorem minpoly_towerField_separable {D : DvrPlaneRing V K κ} (T : DiskTower D)
    {j : ℕ} (hj : j < T.t) :
    (minpoly (D.towerField T.z j) (algebraMap κ[X] (RatFunc κ) (T.z j))).Separable := by
  let Kj := D.towerField T.z j
  let zjRat : RatFunc κ := algebraMap κ[X] (RatFunc κ) (T.z j)
  have hint : IsIntegral Kj zjRat := by
    have hdeg_pos : 0 < (minpoly Kj zjRat).natDegree := by
      rw [T.hmin_deg j hj]; exact T.he_pos hj
    by_contra hni
    rw [minpoly.eq_zero hni, Polynomial.natDegree_zero] at hdeg_pos; omega
  have hirr : Irreducible (minpoly Kj zjRat) := minpoly.irreducible hint
  rw [Polynomial.separable_iff_derivative_ne_zero hirr]
  intro h0
  have hcoeff := congrArg (fun p : Kj[X] ↦ p.coeff ((minpoly Kj zjRat).natDegree - 1)) h0
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcoeff
  have hpos : 0 < (minpoly Kj zjRat).natDegree := by rw [T.hmin_deg j hj]; exact T.he_pos hj
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos, Polynomial.coeff_natDegree,
    (minpoly.monic hint).leadingCoeff, one_mul] at hcoeff
  have hcz : CharZero Kj := charZero_of_injective_algebraMap (algebraMap κ Kj).injective
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos) hcoeff

/-! ### 5. Residue Tower Embeddings `σ_x : D.towerField T.z j →+* ResidueField A` -/

/-- Uniqueness of a ring hom out of `D.towerField T.z j` determined by its values on `D.K0` and
on `z_0, ..., z_{j-1}`. -/
public theorem residueTowerHom_unique {L : Type*} [Field L]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) {j : ℕ} (hj : j ≤ T.t)
    {σ₁ σ₂ : D.towerField T.z j →+* L}
    (hK0 : ∀ c : D.K0, σ₁ (algebraMap D.K0 _ c) = σ₂ (algebraMap D.K0 _ c))
    (hz : ∀ i (hi : i < j),
      σ₁ ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
      σ₂ ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩) :
    σ₁ = σ₂ := by
  obtain ⟨b, hb⟩ := T.towerField_basis j hj
  ext y
  have hy := (b.sum_repr y).symm
  rw [hy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Algebra.smul_def, map_mul, map_mul, hK0]
  congr 1
  have hbn : b n = ∏ i : Fin j,
      (⟨algebraMap κ[X] (RatFunc κ) (T.z i.1), D.mem_towerField_of_lt T.z i.2⟩ :
        D.towerField T.z j) ^ towerDigit T.e i.1 n.1 := by
    apply Subtype.ext
    rw [hb n, monomProd_eq, map_prod, SubmonoidClass.coe_finsetProd,
      ← Fin.prod_univ_eq_prod_range (fun i ↦ algebraMap κ[X] (RatFunc κ)
        (T.z i ^ towerDigit T.e i n.1))]
    refine Finset.prod_congr rfl fun i _ ↦ by simp [map_pow]
  rw [hbn, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, map_pow, hz i.1 i.2]

/-- Action of a tower embedding `σ : K_j →+* L` on `monomProd T.e T.z j m`. -/
public theorem residueTowerHom_monomProd {L : Type*} [Field L]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) {j : ℕ}
    (σ : D.towerField T.z j →+* L) (u : ℕ → L)
    (hz : ∀ i (hi : i < j),
      σ ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ = u i)
    (m : ℕ)
    (hmem : algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z j m) ∈ D.towerField T.z j) :
    σ ⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z j m), hmem⟩ = monomProd T.e u j m := by
  have heq : (⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z j m), hmem⟩ :
      D.towerField T.z j) = ∏ i : Fin j,
      (⟨algebraMap κ[X] (RatFunc κ) (T.z i.1), D.mem_towerField_of_lt T.z i.2⟩ :
        D.towerField T.z j) ^ towerDigit T.e i.1 m := by
    apply Subtype.ext; dsimp only
    rw [monomProd_eq, map_prod, SubmonoidClass.coe_finsetProd,
      ← Fin.prod_univ_eq_prod_range (fun i ↦ algebraMap κ[X] (RatFunc κ)
        (T.z i ^ towerDigit T.e i m))]
    refine Finset.prod_congr rfl fun i _ ↦ by simp [map_pow]
  rw [heq, map_prod, monomProd_eq,
    ← Fin.prod_univ_eq_prod_range (fun i ↦ u i ^ towerDigit T.e i m)]
  refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, hz i.1 i.2]

/-- Action of a tower residue embedding `σk : K_k →+* ResidueField A` on the `q`-th coefficient
of `minpoly (K_k) (z_k)`. -/
private theorem residue_minpoly_coeff_eq {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (φ : D.K0 →+* IsLocalRing.ResidueField A)
    (hφ : ∀ p : V[X], φ (D.ι (p.map D.res)) =
      IsLocalRing.residue A ⟨ιK (p.map (algebraMap V K)), hA_V p⟩)
    {x : Ω} (hx : ∀ i ≤ T.t, ((T.Z i).map ιK).eval x ∈ A)
    {k : ℕ} (hkt : k < T.t) (σk : D.towerField T.z k →+* IsLocalRing.ResidueField A)
    (hσk_K0 : ∀ c : D.K0, σk (algebraMap D.K0 _ c) = φ c)
    (hσk_z : ∀ i (hi : i < k),
      σk ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
        IsLocalRing.residue A ⟨((T.Z i).map ιK).eval x, hx i (le_of_lt (lt_trans hi hkt))⟩)
    (q : ℕ)
    (hmem : algebraMap κ[X] (RatFunc κ)
      (∑ m ∈ Finset.range (towerDeg T.e k),
        ((T.c k (m + q * towerDeg T.e k)).map D.res).comp D.f * monomProd T.e T.z k m) ∈
      D.towerField T.z k) :
    σk ⟨algebraMap κ[X] (RatFunc κ)
      (∑ m ∈ Finset.range (towerDeg T.e k),
        ((T.c k (m + q * towerDeg T.e k)).map D.res).comp D.f * monomProd T.e T.z k m), hmem⟩ =
    ∑ m ∈ Finset.range (towerDeg T.e k),
      IsLocalRing.residue A
        ⟨ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K)), hA_V _⟩ *
        monomProd T.e (fun i ↦ IsLocalRing.residue A
          (if hi : i ≤ T.t then ⟨((T.Z i).map ιK).eval x, hx i hi⟩ else 0)) k m := by
  have hsplit : (⟨algebraMap κ[X] (RatFunc κ)
      (∑ m ∈ Finset.range (towerDeg T.e k),
        ((T.c k (m + q * towerDeg T.e k)).map D.res).comp D.f * monomProd T.e T.z k m),
      hmem⟩ : D.towerField T.z k) = ∑ m ∈ Finset.range (towerDeg T.e k),
        algebraMap D.K0 (D.towerField T.z k)
          (D.ι ((T.c k (m + q * towerDeg T.e k)).map D.res)) *
          ⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z k m),
            D.towerSubalg_mem_towerField T.z k (Subalgebra.prod_mem _ fun i hi ↦
              pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _)⟩ := by
    apply Subtype.ext; dsimp only
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul]; rfl
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, hσk_K0, hφ, residueTowerHom_monomProd T σk
    (fun i ↦ IsLocalRing.residue A
      (if hi : i ≤ T.t then ⟨((T.Z i).map ιK).eval x, hx i hi⟩ else 0))
    (fun i hi ↦ by
      have hi_le : i ≤ T.t := le_of_lt (lt_trans hi hkt)
      simp only [hi_le, ↓reduceDIte]
      exact hσk_z i hi)]

/-- Constructs the residue embedding `σ : D.towerField T.z j →+* ResidueField A` extending `φ`
and sending each `z_i` (`i < j`) to `residue A ⟨((T.Z i).map ιK).eval x, _⟩`. -/
public theorem exists_residueTowerHom {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1)
    (φ : D.K0 →+* IsLocalRing.ResidueField A)
    (hφ : ∀ p : V[X], φ (D.ι (p.map D.res)) =
      IsLocalRing.residue A ⟨ιK (p.map (algebraMap V K)), hA_V p⟩)
    {x : Ω} (hx : ∀ i ≤ T.t, ((T.Z i).map ιK).eval x ∈ A) :
    ∀ j (hj : j ≤ T.t), ∃ σ : D.towerField T.z j →+* IsLocalRing.ResidueField A,
      (∀ c : D.K0, σ (algebraMap D.K0 _ c) = φ c) ∧
      (∀ i (hi : i < j),
        σ ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
          IsLocalRing.residue A
            ⟨((T.Z i).map ιK).eval x, hx i (le_trans (le_of_lt hi) hj)⟩) := by
  let ψ := IsLocalRing.residue A
  have hπA : ιK (Polynomial.C (algebraMap V K D.π)) ∈ A := by
    simpa only [Polynomial.map_C] using hA_V (Polynomial.C D.π)
  intro j
  induction j with
  | zero =>
    intro _
    have hbot : D.towerField T.z 0 = ⊥ := D.towerField_zero T.z
    have hmem_bot : ∀ y : D.towerField T.z 0,
        y.1 ∈ (⊥ : IntermediateField D.K0 (RatFunc κ)) :=
      fun y ↦ by rw [← hbot]; exact y.2
    let eBot : D.towerField T.z 0 →+* D.K0 :=
      { toFun := fun y ↦ (IntermediateField.botEquiv D.K0 (RatFunc κ)) ⟨y.1, hmem_bot y⟩
        map_one' := map_one (IntermediateField.botEquiv D.K0 (RatFunc κ))
        map_mul' := fun a b ↦ map_mul (IntermediateField.botEquiv D.K0 (RatFunc κ))
          ⟨a.1, hmem_bot a⟩ ⟨b.1, hmem_bot b⟩
        map_zero' := map_zero (IntermediateField.botEquiv D.K0 (RatFunc κ))
        map_add' := fun a b ↦ map_add (IntermediateField.botEquiv D.K0 (RatFunc κ))
          ⟨a.1, hmem_bot a⟩ ⟨b.1, hmem_bot b⟩ }
    refine ⟨φ.comp eBot, fun c ↦ ?_, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    have h1 : eBot (algebraMap D.K0 (D.towerField T.z 0) c) = c := by
      have hsub : (⟨(algebraMap D.K0 (D.towerField T.z 0) c : RatFunc κ),
          hmem_bot (algebraMap D.K0 (D.towerField T.z 0) c)⟩ :
          (⊥ : IntermediateField D.K0 (RatFunc κ))) = algebraMap D.K0 _ c := Subtype.ext rfl
      change (IntermediateField.botEquiv D.K0 (RatFunc κ)) _ = c
      rw [hsub, AlgEquiv.commutes]; rfl
    rw [RingHom.comp_apply, h1]
  | succ k ih =>
    intro hk_le
    have hkt : k < T.t := Nat.lt_of_succ_le hk_le
    obtain ⟨σk, hσk_K0, hσk_z⟩ := ih (Nat.le_of_lt hkt)
    let Kk := D.towerField T.z k
    let Kk1 := D.towerField T.z (k + 1)
    let zkRat : RatFunc κ := algebraMap κ[X] (RatFunc κ) (T.z k)
    let Mk : Kk[X] := minpoly Kk zkRat
    have hint_k : IsIntegral Kk zkRat := by
      have hpos : 0 < Mk.natDegree := by rw [T.hmin_deg k hkt]; exact T.he_pos hkt
      by_contra hni
      rw [show Mk = 0 from minpoly.eq_zero hni, Polynomial.natDegree_zero] at hpos; omega
    let uk : IsLocalRing.ResidueField A := ψ ⟨((T.Z k).map ιK).eval x, hx k (le_of_lt hkt)⟩
    have hroot : Mk.eval₂ σk uk = 0 := by
      rw [show Mk = minpoly Kk zkRat from rfl, minpoly_towerField_eq T hkt]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have hrel := evalZ_rel T ιK hkt x
      have hrelA : (⟨(ιK (Polynomial.C (algebraMap V K D.π))) ^ (T.r (k + 1)) *
            ((T.Z (k + 1)).map ιK).eval x,
            mul_mem (pow_mem hπA _) (hx (k + 1) hk_le)⟩ : A) =
          ⟨((T.Z k).map ιK).eval x, hx k (le_of_lt hkt)⟩ ^ (T.e k) +
            ∑ n ∈ Finset.range (towerDeg T.e (k + 1)),
              ⟨ιK ((T.c k n).map (algebraMap V K)), hA_V (T.c k n)⟩ *
                monomProd T.e (fun i ↦
                  if hi : i ≤ T.t then ⟨((T.Z i).map ιK).eval x, hx i hi⟩ else 0)
                  (k + 1) n := by
        apply Subtype.ext; dsimp only
        rw [Subring.coe_add, Subring.coe_pow, AddSubmonoidClass.coe_finsetSum, hrel]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Subring.coe_mul]; congr 1
        rw [monomProd_eq, monomProd_eq, SubmonoidClass.coe_finsetProd]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ T.t :=
          le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (le_of_lt hkt)
        simp [hi_le]
      have hψ_rel := congrArg ψ hrelA
      have hψ_lhs : ψ ⟨(ιK (Polynomial.C (algebraMap V K D.π))) ^ (T.r (k + 1)) *
          ((T.Z (k + 1)).map ιK).eval x,
          mul_mem (pow_mem hπA _) (hx (k + 1) hk_le)⟩ = 0 := by
        rw [residue_eq_zero_iff_val_lt_one, map_mul, map_pow]
        have hr_pos : 0 < T.r (k + 1) := T.hr_pos (k + 1) (Nat.succ_pos k) hk_le
        have h1 : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) ^ T.r (k + 1) < 1 :=
          pow_lt_one₀ zero_le hπ_lt (Nat.ne_of_gt hr_pos)
        have h2 : A.valuation (((T.Z (k + 1)).map ιK).eval x) ≤ 1 :=
          (A.valuation_le_one_iff _).mpr (hx (k + 1) hk_le)
        exact ((mul_le_mul_of_nonneg_left h2 zero_le).trans_eq (mul_one _)).trans_lt h1
      rw [hψ_lhs, map_add, map_pow, map_sum, towerDeg_succ,
        DvrPlaneRing.sum_range_mul_eq] at hψ_rel
      rw [hψ_rel]; congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_lt : q < T.e k := Finset.mem_range.mp hq
      have hek : ∀ i < k, 0 < T.e i := fun i hi ↦ T.he_pos (lt_trans hi hkt)
      rw [residue_minpoly_coeff_eq T ιK A hA_V φ hφ hx hkt σk hσk_K0 hσk_z q, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [map_mul, monomProd_succ_add_mul _ hek (Finset.mem_range.mp hm) hq_lt, map_mul,
        map_pow, map_monomProd, mul_assoc]
      have hk_le' : k ≤ T.t := le_of_lt hkt
      simp only [hk_le', ↓reduceDIte]; rfl
    let incl : Kk →+* Kk1 :=
      { toFun := fun y ↦ ⟨y.1, D.towerField_mono T.z (Nat.le_succ k) y.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let zkElt : Kk1 := ⟨zkRat, D.mem_towerField_of_lt T.z (Nat.lt_succ_self k)⟩
    have hzk_root : Mk.eval₂ incl zkElt = 0 := by
      apply Subtype.ext
      have h1 : ((Mk.eval₂ incl zkElt : Kk1) : RatFunc κ) = Polynomial.aeval zkRat Mk := by
        rw [Polynomial.aeval_def]; exact Polynomial.hom_eval₂ Mk incl Kk1.val.toRingHom zkElt
      rw [h1]; exact minpoly.aeval Kk zkRat
    let eHom : AdjoinRoot Mk →+* Kk1 := AdjoinRoot.lift incl zkElt hzk_root
    have he_inj : Function.Injective eHom := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
      have hq_ev : Polynomial.aeval zkRat q = 0 := by
        have hmk : eHom (AdjoinRoot.mk Mk q) = q.eval₂ incl zkElt := AdjoinRoot.lift_mk hzk_root q
        have hcomp : Kk1.val.toRingHom.comp incl = algebraMap Kk (RatFunc κ) := rfl
        have hval : Kk1.val.toRingHom zkElt = zkRat := rfl
        rw [Polynomial.aeval_def, ← hcomp, ← hval,
          ← Polynomial.hom_eval₂ q incl Kk1.val.toRingHom zkElt, ← hmk, ha]
        rfl
      exact (AdjoinRoot.mk_eq_zero).mpr (minpoly.dvd Kk zkRat hq_ev)
    have he_surj : Function.Surjective eHom := by
      intro y
      have hy_adj :
          y.1 ∈ (IntermediateField.adjoin Kk ({zkRat} : Set (RatFunc κ))).toSubalgebra :=
        (D.mem_towerField_succ_iff T.z k y.1).mp y.2
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint_k.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval] at hy_adj
      obtain ⟨q, hq⟩ := hy_adj
      refine ⟨AdjoinRoot.mk Mk q, Subtype.ext ?_⟩
      have hval : ((eHom (AdjoinRoot.mk Mk q) : Kk1) : RatFunc κ) = Polynomial.aeval zkRat q := by
        have hmk : eHom (AdjoinRoot.mk Mk q) = q.eval₂ incl zkElt := AdjoinRoot.lift_mk hzk_root q
        rw [hmk, Polynomial.aeval_def]
        exact Polynomial.hom_eval₂ q incl Kk1.val.toRingHom zkElt
      exact hval.trans hq
    let eEquiv : AdjoinRoot Mk ≃+* Kk1 := RingEquiv.ofBijective eHom ⟨he_inj, he_surj⟩
    let σk1 : Kk1 →+* IsLocalRing.ResidueField A :=
      (AdjoinRoot.lift σk uk hroot).comp eEquiv.symm.toRingHom
    have hσk1_incl : ∀ y : Kk, σk1 (incl y) = σk y := fun y ↦ by
      have hof : eEquiv (AdjoinRoot.of Mk y) = incl y := AdjoinRoot.lift_of hzk_root
      change AdjoinRoot.lift σk uk hroot (eEquiv.symm (incl y)) = σk y
      rw [← hof, eEquiv.symm_apply_apply, AdjoinRoot.lift_of]
    have hσk1_zk : σk1 zkElt = uk := by
      have hr : eEquiv (AdjoinRoot.root Mk) = zkElt := AdjoinRoot.lift_root hzk_root
      change AdjoinRoot.lift σk uk hroot (eEquiv.symm zkElt) = uk
      rw [← hr, eEquiv.symm_apply_apply, AdjoinRoot.lift_root]
    refine ⟨σk1, fun c ↦ ?_, fun i hi ↦ ?_⟩
    · have hc : algebraMap D.K0 Kk1 c = incl (algebraMap D.K0 Kk c) := rfl
      rw [hc, hσk1_incl, hσk_K0]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have hi_eq : (⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ :
            Kk1) = incl ⟨algebraMap κ[X] (RatFunc κ) (T.z i),
              D.mem_towerField_of_lt T.z hlt⟩ := rfl
        rw [hi_eq, hσk1_incl, hσk_z i hlt]
      · exact hσk1_zk

/-! ### 6. Master Valuation Difference & Derivative Formulas and Separability of `Q_t` -/

/-- `ψ(Z_k(x))` is a root of `(minpoly K_k z_k).map σ_k` when `∀ i ≤ T.t, Z_i(x) ∈ A`. -/
private theorem eval_minpoly_map_residue_eq_zero {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1)
    (φ : D.K0 →+* IsLocalRing.ResidueField A)
    (hφ : ∀ p : V[X], φ (D.ι (p.map D.res)) =
      IsLocalRing.residue A ⟨ιK (p.map (algebraMap V K)), hA_V p⟩)
    {x : Ω} (hx : ∀ i ≤ T.t, ((T.Z i).map ιK).eval x ∈ A)
    {k : ℕ} (hkt : k < T.t) (σk : D.towerField T.z k →+* IsLocalRing.ResidueField A)
    (hσk_K0 : ∀ c : D.K0, σk (algebraMap D.K0 _ c) = φ c)
    (hσk_z : ∀ i (hi : i < k),
      σk ⟨algebraMap κ[X] (RatFunc κ) (T.z i), D.mem_towerField_of_lt T.z hi⟩ =
        IsLocalRing.residue A ⟨((T.Z i).map ιK).eval x, hx i (le_of_lt (lt_trans hi hkt))⟩) :
    ((minpoly (D.towerField T.z k) (algebraMap κ[X] (RatFunc κ) (T.z k))).map σk).eval
      (IsLocalRing.residue A ⟨((T.Z k).map ιK).eval x, hx k (le_of_lt hkt)⟩) = 0 := by
  obtain ⟨σk1, hσk1_K0, hσk1_z⟩ :=
    exists_residueTowerHom T ιK A hA_V hπ_lt φ hφ hx (k + 1) (Nat.succ_le_of_lt hkt)
  let incl : D.towerField T.z k →+* D.towerField T.z (k + 1) :=
    { toFun := fun y ↦ ⟨y.1, D.towerField_mono T.z (Nat.le_succ k) y.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hσ_eq : σk1.comp incl = σk := residueTowerHom_unique T (le_of_lt hkt)
    (fun c ↦ (hσk1_K0 c).trans (hσk_K0 c).symm)
    (fun i hi ↦ (hσk1_z i (Nat.lt_succ_of_lt hi)).trans (hσk_z i hi).symm)
  have hzk_eq : IsLocalRing.residue A ⟨((T.Z k).map ιK).eval x, hx k (le_of_lt hkt)⟩ =
      σk1 ⟨algebraMap κ[X] (RatFunc κ) (T.z k),
        D.mem_towerField_of_lt T.z (Nat.lt_succ_self k)⟩ :=
    (hσk1_z k (Nat.lt_succ_self k)).symm
  rw [Polynomial.eval_map, ← hσ_eq, hzk_eq, ← Polynomial.hom_eval₂]
  have h0 : (minpoly (D.towerField T.z k) (algebraMap κ[X] (RatFunc κ) (T.z k))).eval₂ incl
      ⟨algebraMap κ[X] (RatFunc κ) (T.z k),
        D.mem_towerField_of_lt T.z (Nat.lt_succ_self k)⟩ = 0 := by
    apply Subtype.ext
    have hval : (((minpoly (D.towerField T.z k)
        (algebraMap κ[X] (RatFunc κ) (T.z k))).eval₂ incl
        ⟨algebraMap κ[X] (RatFunc κ) (T.z k),
          D.mem_towerField_of_lt T.z (Nat.lt_succ_self k)⟩ :
        D.towerField T.z (k + 1)) : RatFunc κ) =
        Polynomial.aeval (algebraMap κ[X] (RatFunc κ) (T.z k))
          (minpoly (D.towerField T.z k) (algebraMap κ[X] (RatFunc κ) (T.z k))) := by
      rw [Polynomial.aeval_def]
      exact Polynomial.hom_eval₂ _ incl (D.towerField T.z (k + 1)).val.toRingHom _
    rw [hval]; exact minpoly.aeval _ _
  rw [h0, map_zero]

/-- The formal derivative of `(minpoly K_j z_j).map σ` does not vanish at any root `a`. -/
private theorem eval_deriv_minpoly_map_ne_zero {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) {j : ℕ} (hj : j < T.t)
    (A : ValuationSubring Ω) (σ : D.towerField T.z j →+* IsLocalRing.ResidueField A)
    {a : IsLocalRing.ResidueField A}
    (hroot : ((minpoly (D.towerField T.z j)
      (algebraMap κ[X] (RatFunc κ) (T.z j))).map σ).eval a = 0) :
    ((minpoly (D.towerField T.z j)
      (algebraMap κ[X] (RatFunc κ) (T.z j))).map σ).derivative.eval a ≠ 0 := by
  have hsep : ((minpoly (D.towerField T.z j)
      (algebraMap κ[X] (RatFunc κ) (T.z j))).map σ).Separable :=
    (minpoly_towerField_separable T hj).map
  obtain ⟨p, q, hpq⟩ := (Polynomial.separable_def' _).mp hsep
  intro h0
  have hev := congrArg (Polynomial.eval a) hpq
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hroot, h0, mul_zero,
    mul_zero, add_zero, Polynomial.eval_one] at hev
  exact zero_ne_one hev

/-- Helper: computes the explicit derivative evaluation of `(minpoly K_j z_j).map σ` at `a`. -/
private theorem eval_deriv_minpoly_map_eq {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) {j : ℕ} (hj : j < T.t)
    (A : ValuationSubring Ω) (σ : D.towerField T.z j →+* IsLocalRing.ResidueField A)
    (a : IsLocalRing.ResidueField A) :
    ((minpoly (D.towerField T.z j)
        (algebraMap κ[X] (RatFunc κ) (T.z j))).map σ).derivative.eval a =
      (T.e j : IsLocalRing.ResidueField A) * a ^ (T.e j - 1) +
        ∑ q ∈ Finset.range (T.e j),
          σ ⟨algebraMap κ[X] (RatFunc κ)
            (∑ m ∈ Finset.range (towerDeg T.e j),
              ((T.c j (m + q * towerDeg T.e j)).map D.res).comp D.f *
                monomProd T.e T.z j m),
            minpoly_towerField_coeff_mem T j q⟩ *
            ((q : IsLocalRing.ResidueField A) * a ^ (q - 1)) := by
  rw [minpoly_towerField_eq T hj, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_sum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- **Master Valuation Difference Lemma**: if `Z_i(x), Z_i(y) ∈ A` for all `i ≤ T.t` and their
residues agree for `i < j` (`j ≤ T.t`), then for every `i ≤ j`,
`v(Z_i(x) - Z_i(y)) * v(π_Ω)^{s_i} = v(x - y)`. -/
public theorem valuation_evalZ_sub_mul_pow {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hA_lt : ∀ p : V[X],
      A.valuation (ιK (p.map (algebraMap V K))) < 1 ↔ Polynomial.C D.π ∣ p)
    (hπ_ne : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) ≠ 0)
    (hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1)
    {x y : Ω} (hx : ∀ i ≤ T.t, ((T.Z i).map ιK).eval x ∈ A)
    (hy : ∀ i ≤ T.t, ((T.Z i).map ιK).eval y ∈ A)
    {j : ℕ} (hj : j ≤ T.t)
    (hagree : ∀ i (hi : i < j),
      IsLocalRing.residue A ⟨((T.Z i).map ιK).eval x, hx i (le_trans (le_of_lt hi) hj)⟩ =
      IsLocalRing.residue A ⟨((T.Z i).map ιK).eval y, hy i (le_trans (le_of_lt hi) hj)⟩) :
    ∀ i ≤ j,
      A.valuation (((T.Z i).map ιK).eval x - ((T.Z i).map ιK).eval y) *
        (A.valuation (ιK (Polynomial.C (algebraMap V K D.π)))) ^ (towerJumpSum T.r i) =
      A.valuation (x - y) := by
  let v := A.valuation
  let ψ := IsLocalRing.residue A
  let πΩ := ιK (Polynomial.C (algebraMap V K D.π))
  let u : ℕ → Ω := fun i ↦ ((T.Z i).map ιK).eval x
  let w : ℕ → Ω := fun i ↦ ((T.Z i).map ιK).eval y
  obtain ⟨φ, hφ⟩ := exists_baseResidueHom D ιK A hA_V hA_lt
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      intro _
      simp only [towerJumpSum_zero, pow_zero, mul_one, T.hZ0, Polynomial.map_X, Polynomial.eval_X]
    | succ k =>
      intro hk1_le
      have hkj : k < j := Nat.lt_of_succ_le hk1_le
      have hkt : k < T.t := lt_of_lt_of_le hkj hj
      have hek : ∀ l < k, 0 < T.e l := fun l hl ↦ T.he_pos (lt_trans hl hkt)
      by_cases hxy : x = y
      · subst hxy; simp
      have hxy_pos : 0 < v (x - y) :=
        zero_lt_iff.mpr fun h0 ↦ hxy (sub_eq_zero.mp ((Valuation.zero_iff v).mp h0))
      have hih_k : v (u k - w k) * v πΩ ^ towerJumpSum T.r k = v (x - y) :=
        ih k (Nat.lt_succ_self k) (le_of_lt hkj)
      have huk_wk_pos : 0 < v (u k - w k) := by
        by_contra h0
        have hv0 : v (u k - w k) = 0 := le_antisymm (not_lt.mp h0) zero_le
        rw [hv0, zero_mul] at hih_k; exact (ne_of_gt hxy_pos) hih_k.symm
      have hlt_prev : ∀ l < k, v (u l - w l) < v (u k - w k) := by
        intro l hlk
        have hih_l := ih l (Nat.lt_succ_of_lt hlk) (le_of_lt (lt_trans hlk hkj))
        have hs_lt : towerJumpSum T.r l < towerJumpSum T.r k :=
          towerJumpSum_strictMono T.hr_pos hlk (le_of_lt hkt)
        have hπ_lt_pow : v πΩ ^ towerJumpSum T.r k < v πΩ ^ towerJumpSum T.r l :=
          pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hπ_ne) hπ_lt hs_lt
        by_contra hge
        have hbad : v (u k - w k) * v πΩ ^ towerJumpSum T.r k <
            v (u l - w l) * v πΩ ^ towerJumpSum T.r l :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_left hπ_lt_pow huk_wk_pos)
            (mul_le_mul_of_nonneg_right (not_lt.mp hge) zero_le)
        rw [hih_k, hih_l] at hbad; exact lt_irrefl _ hbad
      have hsub_rel : πΩ ^ T.r (k + 1) * (u (k + 1) - w (k + 1)) =
          (u k - w k) * ((∑ l ∈ Finset.range (T.e k), u k ^ l * w k ^ (T.e k - 1 - l)) +
            ∑ q ∈ Finset.range (T.e k),
              (∑ m ∈ Finset.range (towerDeg T.e k),
                ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K)) * monomProd T.e u k m) *
              (∑ l ∈ Finset.range q, u k ^ l * w k ^ (q - 1 - l))) +
          ∑ q ∈ Finset.range (T.e k), ∑ m ∈ Finset.range (towerDeg T.e k),
            ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K)) *
              (monomProd T.e u k m - monomProd T.e w k m) * w k ^ q := by
        have hdiff := congrArg₂ (· - ·) (evalZ_rel T ιK hkt x) (evalZ_rel T ιK hkt y)
        rw [← mul_sub, add_sub_add_comm, ← Finset.sum_sub_distrib, towerDeg_succ,
          DvrPlaneRing.sum_range_mul_eq] at hdiff
        rw [hdiff, pow_sub_pow_eq_sub_mul_sum (u k) (w k) (T.e k), mul_add, add_assoc]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hq_lt : q < T.e k := Finset.mem_range.mp hq
        rw [mul_left_comm (u k - w k), ← pow_sub_pow_eq_sub_mul_sum (u k) (w k) q,
          Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < towerDeg T.e k := Finset.mem_range.mp hm
        rw [monomProd_succ_add_mul u hek hm_lt hq_lt, monomProd_succ_add_mul w hek hm_lt hq_lt]
        ring
      let QA : Ω := (∑ l ∈ Finset.range (T.e k), u k ^ l * w k ^ (T.e k - 1 - l)) +
        ∑ q ∈ Finset.range (T.e k),
          (∑ m ∈ Finset.range (towerDeg T.e k),
            ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K)) * monomProd T.e u k m) *
          (∑ l ∈ Finset.range q, u k ^ l * w k ^ (q - 1 - l))
      have hQA_mem : QA ∈ A :=
        add_mem (sum_mem fun l _ ↦ mul_mem (pow_mem (hx k (le_of_lt hkt)) _)
            (pow_mem (hy k (le_of_lt hkt)) _))
          (sum_mem fun q _ ↦ mul_mem
            (sum_mem fun m _ ↦ mul_mem (hA_V _) (by
              rw [monomProd_eq]
              exact prod_mem fun i hi ↦
                pow_mem (hx i (le_of_lt (lt_trans (Finset.mem_range.mp hi) hkt))) _))
            (sum_mem fun l _ ↦ mul_mem (pow_mem (hx k (le_of_lt hkt)) _)
              (pow_mem (hy k (le_of_lt hkt)) _)))
      obtain ⟨σk, hσk_K0, hσk_z⟩ :=
        exists_residueTowerHom T ιK A hA_V hπ_lt φ hφ hx k (le_of_lt hkt)
      let ak : IsLocalRing.ResidueField A := ψ ⟨u k, hx k (le_of_lt hkt)⟩
      have hψ_geom : ∀ d : ℕ,
          ψ ⟨∑ l ∈ Finset.range d, u k ^ l * w k ^ (d - 1 - l),
            sum_mem fun l _ ↦ mul_mem (pow_mem (hx k (le_of_lt hkt)) _)
              (pow_mem (hy k (le_of_lt hkt)) _)⟩ =
            (d : IsLocalRing.ResidueField A) * ak ^ (d - 1) := by
        intro d
        have hsumA : (⟨∑ l ∈ Finset.range d, u k ^ l * w k ^ (d - 1 - l),
              sum_mem fun l _ ↦ mul_mem (pow_mem (hx k (le_of_lt hkt)) _)
                (pow_mem (hy k (le_of_lt hkt)) _)⟩ : A) =
            ∑ l ∈ Finset.range d, ⟨u k, hx k (le_of_lt hkt)⟩ ^ l *
              ⟨w k, hy k (le_of_lt hkt)⟩ ^ (d - 1 - l) := by
          apply Subtype.ext; dsimp only
          rw [AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun l _ ↦ by rw [Subring.coe_mul, Subring.coe_pow,
            Subring.coe_pow]
        rw [hsumA, map_sum]
        have hterm : ∀ l ∈ Finset.range d,
            ψ (⟨u k, hx k (le_of_lt hkt)⟩ ^ l * ⟨w k, hy k (le_of_lt hkt)⟩ ^ (d - 1 - l)) =
              ak ^ (d - 1) := fun l hl ↦ by
          have hld : l < d := Finset.mem_range.mp hl
          rw [map_mul, map_pow, map_pow, ← hagree k hkj, ← pow_add,
            Nat.add_sub_cancel' (by omega)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hψ_QA : ψ ⟨QA, hQA_mem⟩ =
          ((minpoly (D.towerField T.z k)
            (algebraMap κ[X] (RatFunc κ) (T.z k))).map σk).derivative.eval ak := by
        rw [eval_deriv_minpoly_map_eq T hkt A σk ak]
        have hQAsplit : (⟨QA, hQA_mem⟩ : A) =
            ⟨∑ l ∈ Finset.range (T.e k), u k ^ l * w k ^ (T.e k - 1 - l),
              sum_mem fun l _ ↦ mul_mem (pow_mem (hx k (le_of_lt hkt)) _)
                (pow_mem (hy k (le_of_lt hkt)) _)⟩ +
            ∑ q ∈ Finset.range (T.e k),
              (∑ m ∈ Finset.range (towerDeg T.e k),
                ⟨ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K)), hA_V _⟩ *
                  monomProd T.e (fun i ↦ if hi : i ≤ T.t then ⟨u i, hx i hi⟩ else 0) k m) *
              ⟨∑ l ∈ Finset.range q, u k ^ l * w k ^ (q - 1 - l),
                sum_mem fun l _ ↦ mul_mem (pow_mem (hx k (le_of_lt hkt)) _)
                  (pow_mem (hy k (le_of_lt hkt)) _)⟩ := by
          apply Subtype.ext; dsimp only [QA]
          rw [Subring.coe_add, AddSubmonoidClass.coe_finsetSum]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Subring.coe_mul]; congr 1
          rw [monomProd_eq, monomProd_eq, SubmonoidClass.coe_finsetProd]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ T.t := le_of_lt (lt_trans (Finset.mem_range.mp hi) hkt)
          simp [hi_le]
        rw [hQAsplit, map_add, hψ_geom (T.e k), map_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_mul, hψ_geom q, map_sum,
          residue_minpoly_coeff_eq T ιK A hA_V φ hφ hx hkt σk hσk_K0 hσk_z q]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, map_monomProd]
      have hroot_k := eval_minpoly_map_residue_eq_zero T ιK A hA_V hπ_lt φ hφ hx hkt σk
        hσk_K0 hσk_z
      have hQA_val : v QA = 1 := val_eq_one_of_residue_ne_zero A
        (hψ_QA.symm ▸ eval_deriv_minpoly_map_ne_zero T hkt A σk hroot_k)
      have hPartA : v ((u k - w k) * QA) = v (u k - w k) := by rw [map_mul, hQA_val, mul_one]
      have hPartB : v (∑ q ∈ Finset.range (T.e k), ∑ m ∈ Finset.range (towerDeg T.e k),
          ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K)) *
            (monomProd T.e u k m - monomProd T.e w k m) * w k ^ q) < v (u k - w k) := by
        refine val_sum_lt_of_forall_lt A _ huk_wk_pos fun q _ ↦
          val_sum_lt_of_forall_lt A _ huk_wk_pos fun m _ ↦ ?_
        rw [map_mul, map_mul]
        have hc_le : v (ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K))) ≤ 1 :=
          (A.valuation_le_one_iff _).mpr (hA_V _)
        have hwk_le : v (w k ^ q) ≤ 1 :=
          (A.valuation_le_one_iff _).mpr (pow_mem (hy k (le_of_lt hkt)) _)
        have hmon_lt : v (monomProd T.e u k m - monomProd T.e w k m) < v (u k - w k) :=
          val_monomProd_sub_lt A T.e huk_wk_pos
            (fun l hl ↦ hx l (le_of_lt (lt_trans hl hkt)))
            (fun l hl ↦ hy l (le_of_lt (lt_trans hl hkt)))
            hlt_prev m
        calc v (ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K))) *
              v (monomProd T.e u k m - monomProd T.e w k m) * v (w k ^ q)
            ≤ 1 * v (monomProd T.e u k m - monomProd T.e w k m) * 1 :=
              mul_le_mul' (mul_le_mul_of_nonneg_right hc_le zero_le) hwk_le
          _ = v (monomProd T.e u k m - monomProd T.e w k m) := by rw [one_mul, mul_one]
          _ < v (u k - w k) := hmon_lt
      have hval_step : v (πΩ ^ T.r (k + 1) * (u (k + 1) - w (k + 1))) = v (u k - w k) := by
        rw [hsub_rel, A.valuation.map_add_eq_of_lt_left (hPartA.symm ▸ hPartB), hPartA]
      rw [map_mul, map_pow] at hval_step
      rw [towerJumpSum_succ, pow_add]
      calc v (u (k + 1) - w (k + 1)) * (v πΩ ^ towerJumpSum T.r k * v πΩ ^ T.r (k + 1))
          = (v πΩ ^ T.r (k + 1) * v (u (k + 1) - w (k + 1))) *
              v πΩ ^ towerJumpSum T.r k := by ac_rfl
        _ = v (u k - w k) * v πΩ ^ towerJumpSum T.r k := by rw [hval_step]
        _ = v (x - y) := hih_k

/-- Corollary of the Master Valuation Difference Lemma: if `j₀ < T.t` is the first index where
`ψ(Z_{j₀}(x)) ≠ ψ(Z_{j₀}(y))`, then `v(x - y) = v(π_Ω)^{s_{j₀}}`. -/
public theorem valuation_sub_eq_of_first_ne {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hA_lt : ∀ p : V[X],
      A.valuation (ιK (p.map (algebraMap V K))) < 1 ↔ Polynomial.C D.π ∣ p)
    (hπ_ne : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) ≠ 0)
    (hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1)
    {x y : Ω} (hx : ∀ i ≤ T.t, ((T.Z i).map ιK).eval x ∈ A)
    (hy : ∀ i ≤ T.t, ((T.Z i).map ιK).eval y ∈ A)
    {j₀ : ℕ} (hj₀ : j₀ < T.t)
    (hagree : ∀ i (hi : i < j₀),
      IsLocalRing.residue A ⟨((T.Z i).map ιK).eval x, hx i (le_of_lt (lt_trans hi hj₀))⟩ =
      IsLocalRing.residue A ⟨((T.Z i).map ιK).eval y, hy i (le_of_lt (lt_trans hi hj₀))⟩)
    (hne : IsLocalRing.residue A ⟨((T.Z j₀).map ιK).eval x, hx j₀ (le_of_lt hj₀)⟩ ≠
      IsLocalRing.residue A ⟨((T.Z j₀).map ιK).eval y, hy j₀ (le_of_lt hj₀)⟩) :
    A.valuation (x - y) =
      (A.valuation (ιK (Polynomial.C (algebraMap V K D.π)))) ^ (towerJumpSum T.r j₀) := by
  have hdiff := valuation_evalZ_sub_mul_pow T ιK A hA_V hA_lt hπ_ne hπ_lt hx hy (le_of_lt hj₀)
    hagree j₀ le_rfl
  have hne_sub : IsLocalRing.residue A
      ⟨((T.Z j₀).map ιK).eval x - ((T.Z j₀).map ιK).eval y,
        sub_mem (hx j₀ (le_of_lt hj₀)) (hy j₀ (le_of_lt hj₀))⟩ ≠ 0 := by
    have hsubA : (⟨((T.Z j₀).map ιK).eval x - ((T.Z j₀).map ιK).eval y,
        sub_mem (hx j₀ (le_of_lt hj₀)) (hy j₀ (le_of_lt hj₀))⟩ : A) =
        ⟨((T.Z j₀).map ιK).eval x, hx j₀ (le_of_lt hj₀)⟩ -
          ⟨((T.Z j₀).map ιK).eval y, hy j₀ (le_of_lt hj₀)⟩ := rfl
    rw [hsubA, map_sub]
    exact sub_ne_zero.mpr hne
  have hv1 : A.valuation (((T.Z j₀).map ιK).eval x - ((T.Z j₀).map ιK).eval y) = 1 :=
    val_eq_one_of_residue_ne_zero A hne_sub
  rw [hv1, one_mul] at hdiff
  exact hdiff.symm

/-- Helper: valuation bound on `(monomProd e P j n).derivative.eval x`. -/
private theorem val_deriv_monomProd_lt {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)
    (e : ℕ → ℕ) (P : ℕ → Ω[X]) (x : Ω) {j : ℕ} {b : A.ValueGroup} (hb : 0 < b)
    (hmem : ∀ i < j, (P i).eval x ∈ A)
    (hderiv : ∀ i < j, A.valuation ((P i).derivative.eval x) < b) (n : ℕ) :
    A.valuation ((monomProd e P j n).derivative.eval x) < b := by
  induction j with
  | zero =>
    rw [monomProd_eq, Finset.range_zero, Finset.prod_empty, Polynomial.derivative_one,
      Polynomial.eval_zero, map_zero]
    exact hb
  | succ k ih =>
    rw [monomProd_eq, Finset.prod_range_succ]
    change A.valuation ((monomProd e P k n * (P k) ^ towerDigit e k n).derivative.eval x) < b
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_pow]
    have h1 : A.valuation ((monomProd e P k n).derivative.eval x *
        (P k).eval x ^ towerDigit e k n) < b := by
      rw [map_mul]
      have hih := ih (fun i hi ↦ hmem i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hderiv i (Nat.lt_succ_of_lt hi))
      have hpk : A.valuation ((P k).eval x ^ towerDigit e k n) ≤ 1 :=
        (A.valuation_le_one_iff _).mpr (pow_mem (hmem k (Nat.lt_succ_self k)) _)
      calc A.valuation ((monomProd e P k n).derivative.eval x) *
            A.valuation ((P k).eval x ^ towerDigit e k n)
          ≤ A.valuation ((monomProd e P k n).derivative.eval x) * 1 :=
            mul_le_mul_of_nonneg_left hpk zero_le
        _ = A.valuation ((monomProd e P k n).derivative.eval x) := mul_one _
        _ < b := hih
    have h2 : A.valuation ((monomProd e P k n).eval x *
        ((towerDigit e k n : Ω) * (P k).eval x ^ (towerDigit e k n - 1) *
          (P k).derivative.eval x)) < b := by
      have hfac_mem : (monomProd e P k n).eval x *
          ((towerDigit e k n : Ω) * (P k).eval x ^ (towerDigit e k n - 1)) ∈ A := by
        refine mul_mem ?_ (mul_mem (natCast_mem A _) (pow_mem (hmem k (Nat.lt_succ_self k)) _))
        rw [monomProd_eq, Polynomial.eval_prod]
        exact prod_mem fun i hi ↦ by
          rw [Polynomial.eval_pow]
          exact pow_mem (hmem i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))) _
      have hfac_le : A.valuation ((monomProd e P k n).eval x *
          ((towerDigit e k n : Ω) * (P k).eval x ^ (towerDigit e k n - 1))) ≤ 1 :=
        (A.valuation_le_one_iff _).mpr hfac_mem
      have hre : (monomProd e P k n).eval x *
          ((towerDigit e k n : Ω) * (P k).eval x ^ (towerDigit e k n - 1) *
            (P k).derivative.eval x) =
          ((monomProd e P k n).eval x *
            ((towerDigit e k n : Ω) * (P k).eval x ^ (towerDigit e k n - 1))) *
          (P k).derivative.eval x := by ring
      rw [hre, map_mul]
      calc A.valuation _ * A.valuation ((P k).derivative.eval x)
          ≤ 1 * A.valuation ((P k).derivative.eval x) :=
            mul_le_mul_of_nonneg_right hfac_le zero_le
        _ = A.valuation ((P k).derivative.eval x) := one_mul _
        _ < b := hderiv k (Nat.lt_succ_self k)
    exact lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt h1 h2)

/-- **Derivative Valuation Formula**: whenever `∀ i ≤ T.t, Z_i(x) ∈ A`, for every `i ≤ T.t`,
`v(Z_i'(x)) * v(π_Ω)^{s_i} = 1`. -/
public theorem valuation_evalZ_deriv_mul_pow {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hA_lt : ∀ p : V[X],
      A.valuation (ιK (p.map (algebraMap V K))) < 1 ↔ Polynomial.C D.π ∣ p)
    (hπ_ne : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) ≠ 0)
    (hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1)
    {x : Ω} (hx : ∀ i ≤ T.t, ((T.Z i).map ιK).eval x ∈ A) :
    ∀ i ≤ T.t,
      A.valuation (((T.Z i).map ιK).derivative.eval x) *
        (A.valuation (ιK (Polynomial.C (algebraMap V K D.π)))) ^ (towerJumpSum T.r i) = 1 := by
  let v := A.valuation
  let ψ := IsLocalRing.residue A
  let πΩ := ιK (Polynomial.C (algebraMap V K D.π))
  let ZΩ : ℕ → Ω[X] := fun i ↦ (T.Z i).map ιK
  let u : ℕ → Ω := fun i ↦ (ZΩ i).eval x
  let u' : ℕ → Ω := fun i ↦ (ZΩ i).derivative.eval x
  obtain ⟨φ, hφ⟩ := exists_baseResidueHom D ιK A hA_V hA_lt
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      intro _
      simp only [towerJumpSum_zero, pow_zero, mul_one, T.hZ0, Polynomial.map_X,
        Polynomial.derivative_X, Polynomial.eval_one, map_one]
    | succ k =>
      intro hk1_le
      have hkt : k < T.t := Nat.lt_of_succ_le hk1_le
      have hek : ∀ l < k, 0 < T.e l := fun l hl ↦ T.he_pos (lt_trans hl hkt)
      have hih_k : v (u' k) * v πΩ ^ towerJumpSum T.r k = 1 :=
        ih k (Nat.lt_succ_self k) (le_of_lt hkt)
      have huk'_pos : 0 < v (u' k) := by
        by_contra h0
        have hv0 : v (u' k) = 0 := le_antisymm (not_lt.mp h0) zero_le
        rw [hv0, zero_mul] at hih_k; exact zero_ne_one hih_k
      have hlt_prev : ∀ l < k, v (u' l) < v (u' k) := by
        intro l hlk
        have hih_l := ih l (Nat.lt_succ_of_lt hlk) (le_of_lt (lt_trans hlk hkt))
        have hs_lt : towerJumpSum T.r l < towerJumpSum T.r k :=
          towerJumpSum_strictMono T.hr_pos hlk (le_of_lt hkt)
        have hπ_lt_pow : v πΩ ^ towerJumpSum T.r k < v πΩ ^ towerJumpSum T.r l :=
          pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hπ_ne) hπ_lt hs_lt
        by_contra hge
        have hbad : v (u' k) * v πΩ ^ towerJumpSum T.r k <
            v (u' l) * v πΩ ^ towerJumpSum T.r l :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_left hπ_lt_pow huk'_pos)
            (mul_le_mul_of_nonneg_right (not_lt.mp hge) zero_le)
        rw [hih_k, hih_l] at hbad; exact lt_irrefl _ hbad
      have hrelP : Polynomial.C (πΩ ^ T.r (k + 1)) * ZΩ (k + 1) =
          (ZΩ k) ^ (T.e k) + ∑ q ∈ Finset.range (T.e k),
            ∑ m ∈ Finset.range (towerDeg T.e k),
              Polynomial.C (ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K))) *
                (monomProd T.e ZΩ k m * (ZΩ k) ^ q) := by
        have hm := congrArg (Polynomial.map ιK) (T.hrel k hkt)
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
          Polynomial.map_sum, D.embedVX_apply] at hm
        have hπ : ιK (Polynomial.C (algebraMap V K (D.π ^ T.r (k + 1)))) =
            πΩ ^ T.r (k + 1) := by
          rw [map_pow, map_pow, map_pow]
        rw [hπ, towerDeg_succ, DvrPlaneRing.sum_range_mul_eq] at hm
        rw [hm]; congr 1
        refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun m hm' ↦ ?_
        congr 1
        rw [monomProd_succ_add_mul T.Z hek (Finset.mem_range.mp hm') (Finset.mem_range.mp hq),
          Polynomial.map_mul, Polynomial.map_pow, monomProd_eq, Polynomial.map_prod, monomProd_eq]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ Polynomial.map_pow _ _
      have hderiv_rel := congrArg (fun P : Ω[X] ↦ P.derivative.eval x) hrelP
      simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_sum,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, eval_finset_sum,
        Polynomial.eval_pow] at hderiv_rel
      let QD : Ω := (T.e k : Ω) * u k ^ (T.e k - 1) +
        ∑ q ∈ Finset.range (T.e k),
          (∑ m ∈ Finset.range (towerDeg T.e k),
            ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K)) * monomProd T.e u k m) *
          ((q : Ω) * u k ^ (q - 1))
      have hsplit : πΩ ^ T.r (k + 1) * u' (k + 1) = u' k * QD +
          ∑ q ∈ Finset.range (T.e k), ∑ m ∈ Finset.range (towerDeg T.e k),
            ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K)) *
              (monomProd T.e ZΩ k m).derivative.eval x * u k ^ q := by
        rw [hderiv_rel]
        simp only [QD, mul_add, Finset.mul_sum]
        rw [add_assoc]; congr 1
        · ring
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [mul_left_comm (u' k), Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hmon_ev : (monomProd T.e ZΩ k m).eval x = monomProd T.e u k m := by
            rw [monomProd_eq, monomProd_eq, Polynomial.eval_prod]
            refine Finset.prod_congr rfl fun i _ ↦ by rw [Polynomial.eval_pow]
          rw [hmon_ev]; ring
      have hQD_mem : QD ∈ A :=
        add_mem (mul_mem (natCast_mem A _) (pow_mem (hx k (le_of_lt hkt)) _))
          (sum_mem fun q _ ↦ mul_mem
            (sum_mem fun m _ ↦ mul_mem (hA_V _) (by
              rw [monomProd_eq]
              exact prod_mem fun i hi ↦
                pow_mem (hx i (le_of_lt (lt_trans (Finset.mem_range.mp hi) hkt))) _))
            (mul_mem (natCast_mem A _) (pow_mem (hx k (le_of_lt hkt)) _)))
      obtain ⟨σk, hσk_K0, hσk_z⟩ :=
        exists_residueTowerHom T ιK A hA_V hπ_lt φ hφ hx k (le_of_lt hkt)
      let ak : IsLocalRing.ResidueField A := ψ ⟨u k, hx k (le_of_lt hkt)⟩
      have hψ_QD : ψ ⟨QD, hQD_mem⟩ =
          ((minpoly (D.towerField T.z k)
            (algebraMap κ[X] (RatFunc κ) (T.z k))).map σk).derivative.eval ak := by
        rw [eval_deriv_minpoly_map_eq T hkt A σk ak]
        have hQDsplit : (⟨QD, hQD_mem⟩ : A) =
            (T.e k : A) * ⟨u k, hx k (le_of_lt hkt)⟩ ^ (T.e k - 1) +
            ∑ q ∈ Finset.range (T.e k),
              (∑ m ∈ Finset.range (towerDeg T.e k),
                ⟨ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K)), hA_V _⟩ *
                  monomProd T.e (fun i ↦ if hi : i ≤ T.t then ⟨u i, hx i hi⟩ else 0) k m) *
              ((q : A) * ⟨u k, hx k (le_of_lt hkt)⟩ ^ (q - 1)) := by
          apply Subtype.ext; dsimp only [QD]
          rw [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, SubringClass.coe_natCast,
            AddSubmonoidClass.coe_finsetSum]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Subring.coe_mul, Subring.coe_mul, Subring.coe_pow, SubringClass.coe_natCast,
            AddSubmonoidClass.coe_finsetSum]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Subring.coe_mul]; congr 1
          rw [monomProd_eq, monomProd_eq, SubmonoidClass.coe_finsetProd]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ T.t := le_of_lt (lt_trans (Finset.mem_range.mp hi) hkt)
          simp [hi_le]
        rw [hQDsplit, map_add, map_mul, map_natCast, map_pow, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_mul, map_mul, map_natCast, map_pow, map_sum,
          residue_minpoly_coeff_eq T ιK A hA_V φ hφ hx hkt σk hσk_K0 hσk_z q]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, map_monomProd]
      have hroot_k := eval_minpoly_map_residue_eq_zero T ιK A hA_V hπ_lt φ hφ hx hkt σk
        hσk_K0 hσk_z
      have hQD_val : v QD = 1 := val_eq_one_of_residue_ne_zero A
        (hψ_QD.symm ▸ eval_deriv_minpoly_map_ne_zero T hkt A σk hroot_k)
      have hPartA : v (u' k * QD) = v (u' k) := by rw [map_mul, hQD_val, mul_one]
      have hPartB : v (∑ q ∈ Finset.range (T.e k), ∑ m ∈ Finset.range (towerDeg T.e k),
          ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K)) *
            (monomProd T.e ZΩ k m).derivative.eval x * u k ^ q) < v (u' k) := by
        refine val_sum_lt_of_forall_lt A _ huk'_pos fun q _ ↦
          val_sum_lt_of_forall_lt A _ huk'_pos fun m _ ↦ ?_
        rw [map_mul, map_mul]
        have hc_le : v (ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K))) ≤ 1 :=
          (A.valuation_le_one_iff _).mpr (hA_V _)
        have huk_le : v (u k ^ q) ≤ 1 :=
          (A.valuation_le_one_iff _).mpr (pow_mem (hx k (le_of_lt hkt)) _)
        have hdm : v ((monomProd T.e ZΩ k m).derivative.eval x) < v (u' k) :=
          val_deriv_monomProd_lt A T.e ZΩ x huk'_pos
            (fun l hl ↦ hx l (le_of_lt (lt_trans hl hkt))) hlt_prev m
        calc v (ιK ((T.c k (m + q * towerDeg T.e k)).map (algebraMap V K))) *
              v ((monomProd T.e ZΩ k m).derivative.eval x) * v (u k ^ q)
            ≤ 1 * v ((monomProd T.e ZΩ k m).derivative.eval x) * 1 :=
              mul_le_mul' (mul_le_mul_of_nonneg_right hc_le zero_le) huk_le
          _ = v ((monomProd T.e ZΩ k m).derivative.eval x) := by rw [one_mul, mul_one]
          _ < v (u' k) := hdm
      have hval_step : v (πΩ ^ T.r (k + 1) * u' (k + 1)) = v (u' k) := by
        rw [hsplit, A.valuation.map_add_eq_of_lt_left (hPartA.symm ▸ hPartB), hPartA]
      rw [map_mul, map_pow] at hval_step
      rw [towerJumpSum_succ, pow_add]
      calc v (u' (k + 1)) * (v πΩ ^ towerJumpSum T.r k * v πΩ ^ T.r (k + 1))
          = (v πΩ ^ T.r (k + 1) * v (u' (k + 1))) * v πΩ ^ towerJumpSum T.r k := by ac_rfl
        _ = v (u' k) * v πΩ ^ towerJumpSum T.r k := by rw [hval_step]
        _ = 1 := hih_k

/-- If `(T.Q T.t).map ιV` splits over `Ω`, then its roots are simple (`Nodup`) and have
cardinality `towerDeg T.e T.t`. -/
public theorem Q_roots_nodup_and_card {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) (ιK : K[X] →+* Ω) (A : ValuationSubring Ω)
    (hA_V : ∀ p : V[X], ιK (p.map (algebraMap V K)) ∈ A)
    (hA_lt : ∀ p : V[X],
      A.valuation (ιK (p.map (algebraMap V K))) < 1 ↔ Polynomial.C D.π ∣ p)
    (hπ_ne : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) ≠ 0)
    (hπ_lt : A.valuation (ιK (Polynomial.C (algebraMap V K D.π))) < 1)
    (hsplit : ((T.Q T.t).map (ιK.comp (Polynomial.mapRingHom (algebraMap V K)))).Splits) :
    let QΩ := (T.Q T.t).map (ιK.comp (Polynomial.mapRingHom (algebraMap V K)))
    QΩ.roots.Nodup ∧ QΩ.roots.card = towerDeg T.e T.t := by
  classical
  intro QΩ
  have hQ_monic : QΩ.Monic := (T.Q_monic le_rfl).map _
  have hQ_deg : QΩ.natDegree = towerDeg T.e T.t := by
    rw [Polynomial.Monic.natDegree_map (T.Q_monic le_rfl), T.Q_natDegree le_rfl]
  have hcard : QΩ.roots.card = towerDeg T.e T.t := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, hQ_deg]
  refine ⟨?_, hcard⟩
  rw [Multiset.nodup_iff_count_le_one]
  intro r
  by_cases hr : r ∈ QΩ.roots
  · have hQ_eq : QΩ = Polynomial.C (ιK (Polynomial.C (algebraMap V K D.π)) ^
        towerExp T.e T.r T.t) * (T.Z T.t).map ιK := by
      have h1 := congrArg (Polynomial.map ιK) (T.embedV_Q le_rfl)
      simp only [D.embedV_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map] at h1
      have hπ : ιK (Polynomial.C (algebraMap V K (D.π ^ towerExp T.e T.r T.t))) =
          ιK (Polynomial.C (algebraMap V K D.π)) ^ towerExp T.e T.r T.t := by
        rw [map_pow, map_pow, map_pow]
      rw [hπ] at h1
      exact h1.symm
    have hπ_ne0 : ιK (Polynomial.C (algebraMap V K D.π)) ≠ 0 :=
      fun h0 ↦ hπ_ne (by rw [h0, map_zero])
    have hZt_r : ((T.Z T.t).map ιK).eval r = 0 := by
      have h0 : QΩ.eval r = 0 := (Polynomial.mem_roots hQ_monic.ne_zero).mp hr
      rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hπ_ne0)
    have hmem : ∀ j ≤ T.t, ((T.Z j).map ιK).eval r ∈ A :=
      evalZ_mem_of_evalZt_mem T ιK A hA_V hπ_lt (hZt_r.symm ▸ zero_mem A)
    have hderiv_val :=
      valuation_evalZ_deriv_mul_pow T ιK A hA_V hA_lt hπ_ne hπ_lt hmem T.t le_rfl
    have hZt'_ne : ((T.Z T.t).map ιK).derivative.eval r ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_mul] at hderiv_val; exact zero_ne_one hderiv_val
    have hQ'_ne : QΩ.derivative.eval r ≠ 0 := by
      rw [hQ_eq, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero (pow_ne_zero _ hπ_ne0) hZt'_ne
    by_contra hgt
    have hge2 : 2 ≤ QΩ.rootMultiplicity r := by
      rw [← Polynomial.count_roots QΩ]; omega
    obtain ⟨g, hg⟩ := Polynomial.pow_rootMultiplicity_dvd QΩ r
    have hpow2 : (Polynomial.X - Polynomial.C r) ^ 2 ∣ QΩ :=
      dvd_trans (pow_dvd_pow _ hge2) ⟨g, hg⟩
    obtain ⟨h, hh⟩ := hpow2
    have hQ'0 : QΩ.derivative.eval r = 0 := by
      simp [hh, Polynomial.derivative_mul, Polynomial.derivative_pow]
    exact hQ'_ne hQ'0
  · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le 1

/-! ### 7. Dedekind-Lemma Invertibility of the Tower Vandermonde Matrix Over `A` -/

/-- If `τ : Fin D_t → (K_t →+* ResidueField A)` are `D_t` distinct field embeddings agreeing on
`D.K0`, then any lift `M : Matrix (Fin D_t) (Fin D_t) A` of `(τ k (monomProd z n))` is invertible
in `Matrix (Fin D_t) (Fin D_t) A`. -/
public theorem isUnit_vandermonde_of_distinct_embeddings {Ω : Type*} [Field Ω]
    {D : DvrPlaneRing V K κ} (T : DiskTower D) (A : ValuationSubring Ω)
    (φ : D.K0 →+* IsLocalRing.ResidueField A)
    (τ : Fin (towerDeg T.e T.t) → (D.towerField T.z T.t →+* IsLocalRing.ResidueField A))
    (hτ_inj : Function.Injective τ)
    (hτ_K0 : ∀ k (c : D.K0), τ k (algebraMap D.K0 _ c) = φ c)
    (M : Matrix (Fin (towerDeg T.e T.t)) (Fin (towerDeg T.e T.t)) A)
    (hM : ∀ k n : Fin (towerDeg T.e T.t),
      IsLocalRing.residue A (M k n) =
        τ k ⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z T.t n.1),
          D.towerSubalg_mem_towerField T.z T.t (Subalgebra.prod_mem _ fun _ hi ↦
            pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _)⟩) :
    IsUnit M := by
  let ψ := IsLocalRing.residue A
  rw [Matrix.isUnit_iff_isUnit_det]
  by_contra hnot
  have hdet0 : ψ M.det = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hnot
  have hMψ_det : (M.map ψ).transpose.det = 0 := by
    rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det ψ M, hdet0]
  obtain ⟨c, hc_ne, hc_vec⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := (M.map ψ).transpose)).mpr hMψ_det
  obtain ⟨bt, hbt⟩ := T.towerField_basis T.t le_rfl
  have hcomb_bt : ∀ n : Fin (towerDeg T.e T.t), ∑ k, c k * τ k (bt n) = 0 := by
    intro n
    have hn := congrFun hc_vec n
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Pi.zero_apply] at hn
    rw [← hn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbt_eq : bt n = ⟨algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z T.t n.1),
        D.towerSubalg_mem_towerField T.z T.t (Subalgebra.prod_mem _ fun i hi ↦
          pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _)⟩ :=
      Subtype.ext (hbt n)
    rw [hbt_eq, hM k n, mul_comm]
  have hcomb_all : ∀ y : D.towerField T.z T.t, ∑ k, c k * τ k y = 0 := by
    intro y
    have hy := (bt.sum_repr y).symm
    conv_lhs => arg 2; ext k; rw [hy, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hrew : ∀ k : Fin (towerDeg T.e T.t),
        c k * τ k (bt.repr y n • bt n) = φ (bt.repr y n) * (c k * τ k (bt n)) := fun k ↦ by
      rw [Algebra.smul_def, map_mul, hτ_K0 k]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hrew k, ← Finset.mul_sum, hcomb_bt n, mul_zero]
  have hli := (linearIndependent_monoidHom (D.towerField T.z T.t)
      (IsLocalRing.ResidueField A)).comp (fun k ↦ (τ k).toMonoidHom)
    (fun k₁ k₂ h ↦ hτ_inj (RingHom.ext fun y ↦ congrFun (congrArg DFunLike.coe h) y))
  have hsum_fn :
      ∑ k : Fin (towerDeg T.e T.t), c k • (fun y : D.towerField T.z T.t ↦ τ k y) = 0 := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hcomb_all y
  have hc0 : ∀ k, c k = 0 := Fintype.linearIndependent_iff.mp hli c hsum_fn
  exact hc_ne (by ext k; exact hc0 k)

end DvrTower

end Polynomial.PlaneFibration
