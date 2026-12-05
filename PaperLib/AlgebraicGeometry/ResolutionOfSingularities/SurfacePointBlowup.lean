module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupCollapse
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FiniteProjective
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NodeResolution
public import TauCeti.AlgebraicGeometry.Blowup.BaseChange
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
public import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
public import TauCeti.RingTheory.RegularLocalRing.OfQuotient

import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator

/-!
# Local Algebra of Point Blowups of 2-Dimensional Regular Local Rings

This module develops the local algebra of the blowup of a 2-dimensional regular local ring `A`
at its maximal ideal `𝔪 = maximalIdeal A`.

## Main Results

- `affineBlowupQuotSpanEquivPolynomial`: the quotient of the affine blowup chart `B = A[𝔪/x]` by
  `(x)` is isomorphic to `κ(A)[T]`, sending `y/x` to `T`.
- `isRegularRing_affineBlowup_maximalIdeal` and `ringKrullDim_affineBlowup_maximalIdeal_le_two`:
  each affine blowup chart `A[𝔪/x]` is a regular ring of Krull dimension at most `2`.
- `localRNC_span_x_atPrime` and `localRNC_span_x_mul_t_atPrime`: local regular-normal-crossings
  criteria on `A[𝔪/x]` for the exceptional divisor `(x)` and the crossing divisor `(x * (y/x))`.
- `isRegularLocalRing_and_dim_stalk_proj_maximalIdeal`: every stalk of
  `Proj (grade (maximalIdeal A))` is a regular local ring of Krull dimension at most `2`.
- `exists_ne_proj_maximalIdeal_over_maximalIdeal`: the local blowup
  `Proj (grade (maximalIdeal A)) ⟶ Spec A` has at least two distinct points over `maximalIdeal A`.
-/

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace reesAlgebra
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Localization

namespace AlgebraicGeometry

noncomputable section

/-! ### 1. Local Algebra of Point Blowups of 2-Dimensional Regular Local Rings -/

section LocalSurfaceBlowup

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- In a 2-dimensional regular local ring with maximal ideal `𝔪 = (x, y)`, `(x, y)^(k + 1)` splits
as `x · 𝔪^k + (y^(k + 1))`. -/
private lemma maximalIdeal_pow_succ_eq_span_mul_sup {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) (k : ℕ) :
    maximalIdeal A ^ (k + 1) =
      Ideal.span {x} * maximalIdeal A ^ k ⊔ Ideal.span {y ^ (k + 1)} := by
  induction k with
  | zero =>
    rw [zero_add, pow_zero, pow_one, pow_one, mul_one, ← hxy, Ideal.span_insert]
  | succ k ih =>
    calc maximalIdeal A ^ (k + 2)
        = maximalIdeal A * maximalIdeal A ^ (k + 1) := pow_succ' _ _
      _ = (Ideal.span {x} ⊔ Ideal.span {y}) * maximalIdeal A ^ (k + 1) := by
          rw [← hxy, Ideal.span_insert]
      _ = Ideal.span {x} * maximalIdeal A ^ (k + 1) ⊔
            Ideal.span {y} * (Ideal.span {x} * maximalIdeal A ^ k ⊔ Ideal.span {y ^ (k + 1)}) := by
          rw [Submodule.sup_mul, ih]
      _ = Ideal.span {x} * maximalIdeal A ^ (k + 1) ⊔ Ideal.span {y ^ (k + 2)} := by
          rw [Submodule.mul_sup, Ideal.span_singleton_mul_span_singleton, ← pow_succ']
          have hle : Ideal.span {y} * (Ideal.span {x} * maximalIdeal A ^ k) ≤
              Ideal.span {x} * maximalIdeal A ^ (k + 1) := by
            rw [← mul_assoc, mul_comm (Ideal.span {y}), mul_assoc]
            refine Ideal.mul_mono_right ?_
            calc Ideal.span {y} * maximalIdeal A ^ k
                ≤ maximalIdeal A * maximalIdeal A ^ k :=
                  Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr
                    (hxy ▸ Ideal.subset_span (by simp)))
              _ = maximalIdeal A ^ (k + 1) := (pow_succ' _ _).symm
          rw [← sup_assoc, sup_eq_left.mpr hle]

/-- In a 2-dimensional regular local ring with `𝔪 = (x, y)`, dividing by `x` shifts powers of `𝔪`
by one: `x * g ∈ 𝔪^(k + 1)` implies `g ∈ 𝔪^k`. -/
public theorem mem_maximalIdeal_pow_of_mul_mem_succ (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {k : ℕ} {g : A}
    (hxg : x * g ∈ maximalIdeal A ^ (k + 1)) : g ∈ maximalIdeal A ^ k := by
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
  have hxm : x ∈ maximalIdeal A :=
    TauCeti.IsLocalRing.mem_maximalIdeal_of_span_pair_eq_maximalIdeal hxy
  have hx2 : x ∉ maximalIdeal A ^ 2 :=
    TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hxy
  have hx0 : x ≠ 0 :=
    TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hxy
  have hprime : (Ideal.span {x}).IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hxm hx2
  have hyx : y ∉ Ideal.span {x} :=
    TauCeti.IsLocalRing.notMem_span_singleton_of_span_pair_eq_maximalIdeal hprin hxy
  rw [maximalIdeal_pow_succ_eq_span_mul_sup hxy k, Submodule.mem_sup] at hxg
  obtain ⟨u, hu, v, hv, huv⟩ := hxg
  obtain ⟨h, hh, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv
  have hrx : r * y ^ (k + 1) ∈ Ideal.span {x} := by
    refine Ideal.mem_span_singleton'.mpr ⟨g - h, ?_⟩
    linear_combination -huv
  have hr : r ∈ Ideal.span {x} :=
    (hprime.mem_or_mem hrx).resolve_right (fun hyk ↦ hyx (hprime.mem_of_pow_mem _ hyk))
  obtain ⟨r', rfl⟩ := Ideal.mem_span_singleton'.mp hr
  have hg : g = h + r' * y ^ (k + 1) := mul_left_cancel₀ hx0 (by linear_combination -huv)
  rw [hg]
  refine Ideal.add_mem _ hh ?_
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hyk : y ^ (k + 1) ∈ maximalIdeal A ^ k :=
    Ideal.pow_le_pow_right (Nat.le_succ k) (Ideal.pow_mem_pow hym (k + 1))
  exact Ideal.mul_mem_left _ r' hyk

/-- Iterated version: `x^l * g ∈ 𝔪^(k + l)` implies `g ∈ 𝔪^k`. -/
public theorem mem_maximalIdeal_pow_of_pow_mul_mem (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {k l : ℕ} {g : A}
    (hxg : x ^ l * g ∈ maximalIdeal A ^ (k + l)) : g ∈ maximalIdeal A ^ k := by
  induction l generalizing g with
  | zero => simpa using hxg
  | succ l ih =>
    have hxg' : x * (x ^ l * g) ∈ maximalIdeal A ^ (k + l + 1) := by
      simpa [pow_succ', mul_assoc, Nat.add_assoc] using hxg
    exact ih (mem_maximalIdeal_pow_of_mul_mem_succ hdim hxy hxg')

/-- Homogeneous linear independence in `gr_𝔪(A)`: if `∑_{i=0}^N c_i x^(N - i) y^i ∈ 𝔪^(N + 1)`,
then every coefficient `c_i` lies in `𝔪`. -/
public theorem coeff_mem_maximalIdeal_of_homog_sum_mem (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) :
    ∀ (N : ℕ) (c : Fin (N + 1) → A),
      (∑ i : Fin (N + 1), c i * x ^ (N - i.1) * y ^ i.1) ∈ maximalIdeal A ^ (N + 1) →
      ∀ i : Fin (N + 1), c i ∈ maximalIdeal A := by
  intro N
  induction N with
  | zero =>
    intro c hc i
    fin_cases i
    simpa using hc
  | succ N ih =>
    intro c hc
    have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    have hprin : ¬ (maximalIdeal A).IsPrincipal :=
      IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
    have hx2 : x ∉ maximalIdeal A ^ 2 :=
      TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hxy
    have hyx : y ∉ Ideal.span {x} :=
      TauCeti.IsLocalRing.notMem_span_singleton_of_span_pair_eq_maximalIdeal hprin hxy
    have hprime : (Ideal.span {x}).IsPrime :=
      TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hxm hx2
    -- Split off the `y^(N + 1)` term to show its coefficient lies in `𝔪`.
    have hsplit :
        ∑ i : Fin (N + 2), c i * x ^ (N + 1 - i.1) * y ^ i.1 =
          c (Fin.last (N + 1)) * y ^ (N + 1) +
            x * ∑ j : Fin (N + 1), c j.castSucc * x ^ (N - j.1) * y ^ j.1 := by
      rw [Fin.sum_univ_castSucc, add_comm]
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : N + 1 - j.1 = (N - j.1) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    rw [hsplit] at hc
    -- First deduce `c (Fin.last (N + 1)) ∈ 𝔪` by passing modulo `x`.
    have hlast : c (Fin.last (N + 1)) ∈ maximalIdeal A := by
      rw [maximalIdeal_pow_succ_eq_span_mul_sup hxy (N + 1), Submodule.mem_sup] at hc
      obtain ⟨u, hu, v, hv, huv⟩ := hc
      obtain ⟨h, _, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv
      have hmemx : (c (Fin.last (N + 1)) - r * y) * y ^ (N + 1) ∈ Ideal.span {x} := by
        refine Ideal.mem_span_singleton'.mpr
          ⟨h - ∑ j : Fin (N + 1), c j.castSucc * x ^ (N - j.1) * y ^ j.1, ?_⟩
        have hy_pow : y ^ (N + 1 + 1) = y * y ^ (N + 1) := pow_succ' y (N + 1)
        linear_combination huv - r * hy_pow
      have hcr : c (Fin.last (N + 1)) - r * y ∈ Ideal.span {x} :=
        (hprime.mem_or_mem hmemx).resolve_right (fun hpow ↦ hyx (hprime.mem_of_pow_mem _ hpow))
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hcr
      have hceq : c (Fin.last (N + 1)) = s * x + r * y := by linear_combination -hs
      rw [hceq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ s hxm) (Ideal.mul_mem_left _ r hym)
    -- Write `c (Fin.last (N + 1)) = a * x + b * y`, absorb `b * y^(N + 2)` into `𝔪^(N + 2)`,
    -- and cancel `x`.
    have hlast_span : c (Fin.last (N + 1)) ∈ Ideal.span {x} ⊔ Ideal.span {y} := by
      rw [← Ideal.span_insert, hxy]; exact hlast
    obtain ⟨ux, hux, uy, huy, hlast_eq⟩ := Submodule.mem_sup.mp hlast_span
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hux
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp huy
    have hx_mem :
        x * (a * y ^ (N + 1) +
          ∑ j : Fin (N + 1), c j.castSucc * x ^ (N - j.1) * y ^ j.1) ∈
          maximalIdeal A ^ (N + 2) := by
      have hby : b * y ^ (N + 2) ∈ maximalIdeal A ^ (N + 2) :=
        Ideal.mul_mem_left _ b (Ideal.pow_mem_pow hym (N + 2))
      have heq :
          x * (a * y ^ (N + 1) +
            ∑ j : Fin (N + 1), c j.castSucc * x ^ (N - j.1) * y ^ j.1) =
          (c (Fin.last (N + 1)) * y ^ (N + 1) +
            x * ∑ j : Fin (N + 1), c j.castSucc * x ^ (N - j.1) * y ^ j.1) -
            b * y ^ (N + 2) := by
        rw [← hlast_eq, pow_succ']; ring
      rw [heq]
      exact Ideal.sub_mem _ hc hby
    have hred :
        ∑ j : Fin (N + 1), c j.castSucc * x ^ (N - j.1) * y ^ j.1 ∈
          maximalIdeal A ^ (N + 1) := by
      have h1 := mem_maximalIdeal_pow_of_mul_mem_succ hdim hxy hx_mem
      have hay : a * y ^ (N + 1) ∈ maximalIdeal A ^ (N + 1) :=
        Ideal.mul_mem_left _ a (Ideal.pow_mem_pow hym (N + 1))
      simpa using Ideal.sub_mem _ h1 hay
    intro i
    refine Fin.lastCases hlast (fun j ↦ ih (fun k ↦ c k.castSucc) hred j) i

/-- On the affine blowup chart `B = A[𝔪 / x]` of a 2-dim regular local ring `A` with `𝔪 = (x, y)`,
the contraction of `x^k B` to `A` is `𝔪^k`. -/
public theorem mem_maximalIdeal_pow_of_mem_span_pow_affineBlowup (hdim : ringKrullDim A = 2)
    {x y : A} (hxy : Ideal.span {x, y} = maximalIdeal A) (k : ℕ) {a : A}
    (ha : algebraMap A ((maximalIdeal A).affineBlowup x (Localization.Away x)) a ∈
      Ideal.span {algebraMap A ((maximalIdeal A).affineBlowup x (Localization.Away x)) x ^ k}) :
    a ∈ maximalIdeal A ^ k := by
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hx0 : x ≠ 0 := by
    have hprin : ¬ (maximalIdeal A).IsPrincipal :=
      IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
    exact TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hxy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨l, w, hw, hzl⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away x) hxm).mp z.2
  have hval : algebraMap A (Localization.Away x) a =
      z.1 * algebraMap A (Localization.Away x) x ^ k := by
    have h' := congrArg Subtype.val hz
    simpa [Subalgebra.coe_mul, Subalgebra.coe_pow] using h'.symm
  have hmul : algebraMap A (Localization.Away x) (x ^ l * a) =
      algebraMap A (Localization.Away x) (w * x ^ k) := by
    rw [map_mul, map_mul, map_pow, map_pow, hval]
    calc algebraMap A (Localization.Away x) x ^ l *
          (z.1 * algebraMap A (Localization.Away x) x ^ k)
        = (algebraMap A (Localization.Away x) x ^ l * z.1) *
            algebraMap A (Localization.Away x) x ^ k := by ring
      _ = algebraMap A (Localization.Away x) w *
            algebraMap A (Localization.Away x) x ^ k := by rw [hzl]
  have hinj : Function.Injective (algebraMap A (Localization.Away x)) :=
    IsLocalization.injective (M := Submonoid.powers x) (Localization.Away x) (by
      rintro _ ⟨n, rfl⟩
      exact pow_mem (mem_nonZeroDivisors_of_ne_zero hx0) n)
  have heq : x ^ l * a = w * x ^ k := hinj hmul
  have hmem : x ^ l * a ∈ maximalIdeal A ^ (k + l) := by
    rw [heq, mul_comm, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hxm k) hw
  exact mem_maximalIdeal_pow_of_pow_mul_mem hdim hxy hmem

/-- The affine blowup algebra `A[𝔪/x]` of a 2-dim regular local ring with `𝔪 = (x, y)` is
generated over `A` by `y/x`, hence is a finitely generated `A`-algebra and Noetherian. -/
private lemma aeval_divBy_surjective (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) :
    let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    Function.Surjective (Polynomial.aeval (R := A)
      (⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩ : B)) := by
  intro B hym z
  have hx0 : x ≠ 0 := by
    have hprin : ¬ (maximalIdeal A).IsPrincipal :=
      IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
    exact TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hxy
  let t : B := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  have hval : (Polynomial.aeval (R := A) t).range.map B.val = B := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, -, rfl⟩; exact w.2
    · have hB_eq : B = Algebra.adjoin A ((fun w ↦ (divBy w x : Localization.Away x)) '' {x, y}) :=
        Ideal.affineBlowup_eq_adjoin_of_span_eq (a := x) (S := Localization.Away x) hxy
      calc B = Algebra.adjoin A ((fun w ↦ (divBy w x : Localization.Away x)) '' {x, y}) := hB_eq
        _ ≤ (Polynomial.aeval (R := A) t).range.map B.val := by
            rw [Algebra.adjoin_le_iff]
            rintro _ ⟨w, hw | hw, rfl⟩
            · rw [hw]
              refine ⟨1, ⟨Polynomial.C 1, by simp⟩, ?_⟩
              change (1 : Localization.Away x) = divBy x x
              exact (IsLocalization.Away.algebraMap_isUnit x).mul_left_cancel
                (by rw [mul_one, algebraMap_mul_divBy])
            · rw [hw]
              exact ⟨t, ⟨Polynomial.X, by simp⟩, rfl⟩
  have hz : (z : Localization.Away x) ∈ (Polynomial.aeval (R := A) t).range.map B.val := by
    rw [hval]; exact z.2
  obtain ⟨u, ⟨p, hp⟩, huz⟩ := hz
  exact ⟨p, hp.trans (Subtype.ext huz)⟩

/-- **The exceptional fibre on an affine chart is an affine line**: for a 2-dim regular local ring
`A` with maximal ideal `𝔪 = (x, y)`, the quotient of the affine blowup algebra `B = A[𝔪/x]` by the
exceptional equation `x` is isomorphic to the polynomial ring `κ(A)[T]`, sending `y/x` to `T`. -/
public def affineBlowupQuotSpanEquivPolynomial (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) :
    let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
    (B ⧸ Ideal.span {algebraMap A B x}) ≃+* Polynomial (ResidueField A) := by
  intro B
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hx0 : x ≠ 0 := by
    have hprin : ¬ (maximalIdeal A).IsPrincipal :=
      IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
    exact TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hxy
  let t : B := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  let q : B →+* (B ⧸ Ideal.span {algebraMap A B x}) := Ideal.Quotient.mk _
  let φ : Polynomial A →+* B := (Polynomial.aeval t).toRingHom
  have hφ_surj : Function.Surjective φ := aeval_divBy_surjective hdim hxy
  -- The composite `A[T] → B → B / (x)` sends `𝔪 A[T]` to `0`, hence factors through `κ(A)[T]`.
  let baseToQuot : A →+* (B ⧸ Ideal.span {algebraMap A B x}) := q.comp (algebraMap A B)
  have hker_base : maximalIdeal A ≤ RingHom.ker baseToQuot := by
    rw [← hxy, Ideal.span_le]
    rintro w (hw | hw)
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hw]
      exact Ideal.mem_span_singleton_self _
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hw]
      have hyt : algebraMap A B y = algebraMap A B x * t := by
        ext
        change algebraMap A (Localization.Away x) y =
          algebraMap A (Localization.Away x) x * divBy y x
        rw [algebraMap_mul_divBy]
      rw [hyt]
      exact Ideal.mul_mem_right t _ (Ideal.mem_span_singleton_self _)
  let resToQuot : ResidueField A →+* (B ⧸ Ideal.span {algebraMap A B x}) :=
    Ideal.Quotient.lift (maximalIdeal A) baseToQuot (fun a ha ↦ hker_base ha)
  let ψ : Polynomial (ResidueField A) →+* (B ⧸ Ideal.span {algebraMap A B x}) :=
    Polynomial.eval₂RingHom resToQuot (q t)
  have hψ_comp : ψ.comp (Polynomial.mapRingHom (residue A)) = q.comp φ := by
    apply Polynomial.ringHom_ext'
    · ext a
      change Polynomial.eval₂ resToQuot (q t) (Polynomial.map (residue A) (Polynomial.C a)) =
        q ((Polynomial.aeval t) (Polynomial.C a))
      rw [Polynomial.map_C, Polynomial.eval₂_C, Polynomial.aeval_C]
      rfl
    · simp [ψ, φ]
  have hψ_surj : Function.Surjective ψ := by
    intro w
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨p, rfl⟩ := hφ_surj b
    refine ⟨p.map (residue A), ?_⟩
    exact RingHom.congr_fun hψ_comp p
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    obtain ⟨p, rfl⟩ : ∃ p : Polynomial A, p.map (residue A) = P := by
      have hsurj : Function.Surjective (Polynomial.mapRingHom (residue A)) :=
        Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
      exact hsurj P
    have hqp : q (φ p) = 0 := (RingHom.congr_fun hψ_comp p).symm.trans hP
    rw [Ideal.Quotient.eq_zero_iff_mem] at hqp
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hqp
    obtain ⟨l, w, hw, hzl⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away x) hxm).mp z.2
    let d := p.natDegree
    let N := d + l
    have hinj : Function.Injective (algebraMap A (Localization.Away x)) :=
      IsLocalization.injective (M := Submonoid.powers x) (Localization.Away x) (by
        rintro _ ⟨n, rfl⟩
        exact pow_mem (mem_nonZeroDivisors_of_ne_zero hx0) n)
    -- Clear denominators by multiplying `φ p = z * x` by `x^N`.
    have hsum_loc :
        algebraMap A (Localization.Away x)
          (∑ i : Fin (N + 1), p.coeff i.1 * x ^ (N - i.1) * y ^ i.1) =
        algebraMap A (Localization.Away x) (x ^ d * (w * x)) := by
      have hφ_val : (φ p : Localization.Away x) =
          ∑ i ∈ Finset.range (N + 1), algebraMap A (Localization.Away x) (p.coeff i) *
            (divBy y x : Localization.Away x) ^ i := by
        change B.val (Polynomial.aeval t p) = _
        rw [Polynomial.aeval_eq_sum_range' (n := N + 1) (by omega), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Algebra.smul_def, t]
      have hz_val : (φ p : Localization.Away x) =
          z.1 * algebraMap A (Localization.Away x) x := by
        have h' := congrArg Subtype.val hz
        simpa [Subalgebra.coe_mul] using h'.symm
      rw [map_sum]
      calc ∑ i : Fin (N + 1),
            algebraMap A (Localization.Away x) (p.coeff i.1 * x ^ (N - i.1) * y ^ i.1)
          = algebraMap A (Localization.Away x) x ^ N * (φ p : Localization.Away x) := by
            rw [hφ_val, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hNi : N = (N - i.1) + i.1 := by omega
            have hpow : algebraMap A (Localization.Away x) x ^ i.1 *
                (divBy y x : Localization.Away x) ^ i.1 =
                algebraMap A (Localization.Away x) y ^ i.1 := by
              rw [← mul_pow, algebraMap_mul_divBy]
            simp only [map_mul, map_pow]
            calc algebraMap A (Localization.Away x) (p.coeff i.1) *
                  algebraMap A (Localization.Away x) x ^ (N - i.1) *
                  algebraMap A (Localization.Away x) y ^ i.1
                = algebraMap A (Localization.Away x) (p.coeff i.1) *
                  algebraMap A (Localization.Away x) x ^ (N - i.1) *
                  (algebraMap A (Localization.Away x) x ^ i.1 *
                    (divBy y x : Localization.Away x) ^ i.1) := by rw [hpow]
              _ = (algebraMap A (Localization.Away x) x ^ (N - i.1) *
                    algebraMap A (Localization.Away x) x ^ i.1) *
                  (algebraMap A (Localization.Away x) (p.coeff i.1) *
                    (divBy y x : Localization.Away x) ^ i.1) := by ring
              _ = algebraMap A (Localization.Away x) x ^ N *
                  (algebraMap A (Localization.Away x) (p.coeff i.1) *
                    (divBy y x : Localization.Away x) ^ i.1) := by rw [← pow_add, ← hNi]
        _ = algebraMap A (Localization.Away x) x ^ d *
            ((algebraMap A (Localization.Away x) x ^ l * z.1) *
              algebraMap A (Localization.Away x) x) := by
            rw [hz_val, show N = d + l from rfl, pow_add]; ring
        _ = algebraMap A (Localization.Away x) (x ^ d * (w * x)) := by
            rw [hzl]; simp [map_mul, map_pow]
    have hsum_mem :
        (∑ i : Fin (N + 1), p.coeff i.1 * x ^ (N - i.1) * y ^ i.1) ∈
          maximalIdeal A ^ (N + 1) := by
      rw [hinj hsum_loc]
      have h1 : x ^ d ∈ maximalIdeal A ^ d := Ideal.pow_mem_pow hxm d
      have h2 : w * x ∈ maximalIdeal A ^ (l + 1) := by
        rw [pow_succ]; exact Ideal.mul_mem_mul hw hxm
      have h3 : x ^ d * (w * x) ∈ maximalIdeal A ^ d * maximalIdeal A ^ (l + 1) :=
        Ideal.mul_mem_mul h1 h2
      rwa [← pow_add, show d + (l + 1) = N + 1 by omega] at h3
    have hcoeffs := coeff_mem_maximalIdeal_of_homog_sum_mem hdim hxy N
      (fun i ↦ p.coeff i.1) hsum_mem
    ext n
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n ≤ d
    · have hmem : p.coeff n ∈ maximalIdeal A := hcoeffs ⟨n, by omega⟩
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  exact (RingEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

private lemma isRegularRing_polynomial_field (k : Type*) [Field k] :
    IsRegularRing (Polynomial k) := by
  refine isRegularRing_iff.mpr fun p hp ↦ ?_
  by_cases hp0 : p = ⊥
  · subst hp0
    have hfield : IsField (Localization.AtPrime (⊥ : Ideal (Polynomial k))) := by
      refine { exists_pair_ne := ⟨0, 1, zero_ne_one⟩, mul_comm := mul_comm, mul_inv_cancel := ?_ }
      intro z hz
      obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj (⊥ : Ideal (Polynomial k)).primeCompl z
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [map_zero] at hzs
        have hs_unit := IsLocalization.map_units
          (Localization.AtPrime (⊥ : Ideal (Polynomial k))) s
        exact hz (hs_unit.mul_left_eq_zero.mp hzs)
      have ha_mem : a ∈ (⊥ : Ideal (Polynomial k)).primeCompl := ha0
      have hau := IsLocalization.map_units
        (Localization.AtPrime (⊥ : Ideal (Polynomial k))) ⟨a, ha_mem⟩
      have hsu := IsLocalization.map_units
        (Localization.AtPrime (⊥ : Ideal (Polynomial k))) s
      have hzu : IsUnit z := by
        have h1 : IsUnit (z * algebraMap (Polynomial k) _ (s : Polynomial k)) := by
          rw [hzs]; exact hau
        exact isUnit_of_mul_isUnit_left h1
      obtain ⟨u, rfl⟩ := hzu
      exact ⟨u.inv, u.mul_inv⟩
    let _ : Field (Localization.AtPrime (⊥ : Ideal (Polynomial k))) := hfield.toField
    infer_instance
  · obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal p
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hp0 (by simpa using hg)
    have hmap : maximalIdeal (Localization.AtPrime p) =
        Ideal.span {algebraMap (Polynomial k) (Localization.AtPrime p) g} := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      have h1 : p.map (algebraMap (Polynomial k) (Localization.AtPrime p)) =
          (Ideal.span {g}).map (algebraMap (Polynomial k) (Localization.AtPrime p)) :=
        congrArg (Ideal.map _) hg
      rw [h1, Ideal.map_span, Set.image_singleton]
    have hreg : algebraMap (Polynomial k) (Localization.AtPrime p) g ∈
        nonZeroDivisors (Localization.AtPrime p) := by
      refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hg0 ?_
      exact IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
        (h0.trans (map_zero _).symm)
    exact TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton hreg hmap

/-- The localization of `A[𝔪/x]` away from `x` is isomorphic to `Localization.Away x`. -/
private def localizationAwayAffineBlowupEquiv (x : A) :
    let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
    Localization.Away (algebraMap A B x) ≃+* Localization.Away x := by
  intro B
  let _ : Algebra B (Localization.Away x) := B.val.toRingHom.toAlgebra
  have hloc : IsLocalization.Away (algebraMap A B x) (Localization.Away x) := by
    change IsLocalization (Submonoid.powers (algebraMap A B x)) (Localization.Away x)
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      change IsUnit ((algebraMap A (Localization.Away x) x) ^ n)
      exact (IsLocalization.Away.algebraMap_isUnit x).pow n
    · intro z
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers x) z
      obtain ⟨n, hn⟩ := s.2
      refine ⟨(algebraMap A B a, ⟨algebraMap A B x ^ n, n, rfl⟩), ?_⟩
      change z * (algebraMap A (Localization.Away x) x) ^ n =
        algebraMap A (Localization.Away x) a
      simpa [← hn, map_pow] using hs
    · intro b₁ b₂ hb
      exact ⟨1, by simpa using Subtype.ext hb⟩
  exact (IsLocalization.algEquiv (Submonoid.powers (algebraMap A B x))
    (Localization.Away (algebraMap A B x)) (Localization.Away x)).toRingEquiv

private lemma isRegularRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [hS : IsRegularRing S] (e : R ≃+* S) : IsRegularRing R := by
  have _ : IsNoetherianRing R := isNoetherianRing_of_surjective S R e.symm e.symm.surjective
  exact isRegularRing_iff.mpr fun Q _ ↦ by
    have _ : (Q.comap e.symm.toRingHom).IsPrime := Ideal.comap_isPrime e.symm.toRingHom Q
    have _ : IsRegularLocalRing (Localization.AtPrime (Q.comap e.symm.toRingHom)) :=
      isRegularRing_iff.mp hS (Q.comap e.symm.toRingHom)
    exact IsRegularLocalRing.of_ringEquiv
      (Localization.localRingEquiv (Q.comap e.symm.toRingHom) Q e.symm rfl)

/-- **Regularity of the affine blowup chart of a 2-dim regular local ring**:
`B = A[𝔪/x]` is a regular ring. -/
public theorem isRegularRing_affineBlowup_maximalIdeal (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) :
    IsRegularRing ((maximalIdeal A).affineBlowup x (Localization.Away x)) := by
  let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
  have _ : IsNoetherianRing B :=
    isNoetherianRing_of_surjective (Polynomial A) B _ (aeval_divBy_surjective hdim hxy)
  refine isRegularRing_iff.mpr fun P hP ↦ ?_
  by_cases hxP : algebraMap A B x ∈ P
  · have _ : IsRegularRing (Polynomial (ResidueField A)) :=
      isRegularRing_polynomial_field (ResidueField A)
    have hregQ : IsRegularRing (B ⧸ Ideal.span {algebraMap A B x}) :=
      isRegularRing_of_ringEquiv (affineBlowupQuotSpanEquivPolynomial hdim hxy)
    have hregx : algebraMap A B x ∈ nonZeroDivisors B :=
      mem_nonZeroDivisors_iff_left.mpr fun r hr ↦
        Ideal.isRegular_algebraMap_affineBlowup.left (hr.trans (mul_zero _).symm)
    exact TauCeti.IsRegularLocalRing.localization_of_isRegularRing_quotient hregx P hxP
  · have hregAx : IsRegularRing (Localization.Away x) :=
      TauCeti.IsRegularRing.of_isLocalization (Submonoid.powers x) _
    have hregBx : IsRegularRing (Localization.Away (algebraMap A B x)) := by
      let e := localizationAwayAffineBlowupEquiv (A := A) x
      exact isRegularRing_iff.mpr fun Q hQ ↦ by
        have _ : (Q.comap e.symm.toRingHom).IsPrime := Ideal.comap_isPrime e.symm.toRingHom Q
        have _ : IsRegularLocalRing (Localization.AtPrime (Q.comap e.symm.toRingHom)) :=
          isRegularRing_iff.mp hregAx (Q.comap e.symm.toRingHom)
        exact IsRegularLocalRing.of_ringEquiv
          (Localization.localRingEquiv (Q.comap e.symm.toRingHom) Q e.symm rfl)
    have hdisj : Disjoint (Submonoid.powers (algebraMap A B x) : Set B) (P : Set B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hmem
      exact hxP (hP.mem_of_pow_mem n hmem)
    let Q : Ideal (Localization.Away (algebraMap A B x)) :=
      P.map (algebraMap B (Localization.Away (algebraMap A B x)))
    have hQ : Q.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (.powers _) _ P hP hdisj
    have _ : IsRegularLocalRing (Localization.AtPrime Q) :=
      isRegularRing_iff.mp hregBx Q
    have hcomap : Q.comap (algebraMap B (Localization.Away (algebraMap A B x))) = P :=
      IsLocalization.under_map_of_isPrime_disjoint (.powers _) _ hP hdisj
    let e₁ : Localization.AtPrime Q ≃+*
        Localization.AtPrime (Q.comap (algebraMap B (Localization.Away (algebraMap A B x)))) :=
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
        (.powers (algebraMap A B x)) Q).symm.toRingEquiv
    let e₂ : Localization.AtPrime (Q.comap (algebraMap B (Localization.Away (algebraMap A B x))))
        ≃+* Localization.AtPrime P :=
      IsLocalization.ringEquivOfRingEquiv
        (M := (Q.comap (algebraMap B (Localization.Away (algebraMap A B x)))).primeCompl)
        (T := P.primeCompl) _ _ (RingEquiv.refl B)
        (by ext r; simp [Ideal.mem_primeCompl_iff, hcomap])
    exact IsRegularLocalRing.of_ringEquiv (e₁.trans e₂)

private lemma ringKrullDim_localization_le {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R := by
  refine (ringKrullDim_le_iff_height_le (ringKrullDim R)).mpr fun q hq ↦ ?_
  rw [← IsLocalization.height_under M q]
  exact (ringKrullDim_le_iff_height_le (ringKrullDim R)).mp le_rfl (p := q.under R)
    (Ideal.IsPrime.under R q)

private lemma ringKrullDim_atPrime_le_two_of_quotient_le_one {R : Type*} [CommRing R]
    [IsNoetherianRing R] {r : R} (hr : r ∈ nonZeroDivisors R) (P : Ideal R) [hP : P.IsPrime]
    (hrP : r ∈ P) (hdimQ : ringKrullDim (R ⧸ Ideal.span {r}) ≤ 1) :
    ringKrullDim (Localization.AtPrime P) ≤ 2 := by
  have hreg : algebraMap R (Localization.AtPrime P) r ∈
      nonZeroDivisors (Localization.AtPrime P) :=
    IsLocalization.map_nonZeroDivisors_le P.primeCompl (Localization.AtPrime P) ⟨r, hr, rfl⟩
  have hmem : algebraMap R (Localization.AtPrime P) r ∈
      maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P r).mpr hrP
  have hdrop :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hreg hmem
  let Q := P.map (Ideal.Quotient.mk (Ideal.span {r}))
  have hle : Ideal.span {r} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hrP
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rwa [Ideal.mk_ker])
  have hQcomap : Q.comap (Ideal.Quotient.mk (Ideal.span {r})) = P := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hle]
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ Ideal.span {r}) P.primeCompl = Q.primeCompl := by
    ext w
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    change (∃ a ∈ P.primeCompl, Ideal.Quotient.mk (Ideal.span {r}) a =
        Ideal.Quotient.mk (Ideal.span {r}) b) ↔ Ideal.Quotient.mk (Ideal.span {r}) b ∉ Q
    constructor
    · rintro ⟨a, ha, hab⟩ hmemQ
      have hba : a - b ∈ Ideal.span {r} := Ideal.Quotient.eq.mp hab
      have hbP : b ∈ P := by
        have : b ∈ Q.comap (Ideal.Quotient.mk (Ideal.span {r})) := hmemQ
        rwa [hQcomap] at this
      exact ha (by simpa using P.add_mem (hle hba) hbP)
    · intro hbQ
      refine ⟨b, fun hbP ↦ hbQ (Ideal.mem_map_of_mem _ hbP), rfl⟩
  have hloc : IsLocalization Q.primeCompl
      (Localization.AtPrime P ⧸ (Ideal.span {r}).map (algebraMap R (Localization.AtPrime P))) := by
    rw [← hsub]
    exact inferInstance
  have hspan : (Ideal.span {r}).map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) r} := by
    rw [Ideal.map_span, Set.image_singleton]
  let e1 : Localization.AtPrime Q ≃+*
      Localization.AtPrime P ⧸ Ideal.span {algebraMap R (Localization.AtPrime P) r} :=
    (IsLocalization.algEquiv Q.primeCompl _ (Localization.AtPrime Q)).toRingEquiv.symm.trans
      (Ideal.quotientEquivAlgOfEq R hspan).toRingEquiv
  have hdimLocQ : ringKrullDim (Localization.AtPrime Q) ≤ 1 :=
    (ringKrullDim_localization_le Q.primeCompl _).trans hdimQ
  rw [← hdrop, ← ringKrullDim_eq_of_ringEquiv e1]
  exact (add_le_add hdimLocQ le_rfl).trans (by decide : (1 : WithBot ℕ∞) + 1 ≤ 2)

/-- **Dimension bound for the affine blowup chart**: `ringKrullDim A[𝔪/x] ≤ 2`. -/
public theorem ringKrullDim_affineBlowup_maximalIdeal_le_two (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) :
    ringKrullDim ((maximalIdeal A).affineBlowup x (Localization.Away x)) ≤ 2 := by
  let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
  have _ : IsNoetherianRing B :=
    isNoetherianRing_of_surjective (Polynomial A) B _ (aeval_divBy_surjective hdim hxy)
  refine (ringKrullDim_le_iff_height_le 2).mpr fun P hP ↦ ?_
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
  by_cases hxP : algebraMap A B x ∈ P
  · have hregxB : algebraMap A B x ∈ nonZeroDivisors B :=
      mem_nonZeroDivisors_iff_left.mpr fun r hr ↦
        Ideal.isRegular_algebraMap_affineBlowup.left (hr.trans (mul_zero _).symm)
    have hdim_quot : ringKrullDim (B ⧸ Ideal.span {algebraMap A B x}) ≤ 1 := by
      let ePoly := affineBlowupQuotSpanEquivPolynomial hdim hxy
      have hdim_poly : ringKrullDim (Polynomial (ResidueField A)) ≤ 1 := by
        have h0 : ringKrullDim (ResidueField A) = 0 :=
          ringKrullDim_eq_zero_of_field (ResidueField A)
        calc ringKrullDim (Polynomial (ResidueField A))
            ≤ 2 * ringKrullDim (ResidueField A) + 1 := Polynomial.ringKrullDim_le
          _ = 1 := by rw [h0]; simp
      exact (ringKrullDim_eq_of_ringEquiv ePoly).le.trans hdim_poly
    exact ringKrullDim_atPrime_le_two_of_quotient_le_one hregxB P hxP hdim_quot
  · have hdisj : Disjoint (Submonoid.powers (algebraMap A B x) : Set B) (P : Set B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hmem
      exact hxP (hP.mem_of_pow_mem n hmem)
    let Q : Ideal (Localization.Away (algebraMap A B x)) :=
      P.map (algebraMap B (Localization.Away (algebraMap A B x)))
    have hQ : Q.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (.powers _) _ P hP hdisj
    have hcomap : Q.comap (algebraMap B (Localization.Away (algebraMap A B x))) = P :=
      IsLocalization.under_map_of_isPrime_disjoint (.powers _) _ hP hdisj
    let e₁ : Localization.AtPrime Q ≃+*
        Localization.AtPrime (Q.comap (algebraMap B (Localization.Away (algebraMap A B x)))) :=
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
        (.powers (algebraMap A B x)) Q).symm.toRingEquiv
    let e₂ : Localization.AtPrime (Q.comap (algebraMap B (Localization.Away (algebraMap A B x))))
        ≃+* Localization.AtPrime P :=
      IsLocalization.ringEquivOfRingEquiv
        (M := (Q.comap (algebraMap B (Localization.Away (algebraMap A B x)))).primeCompl)
        (T := P.primeCompl) _ _ (RingEquiv.refl B)
        (by ext r; simp [Ideal.mem_primeCompl_iff, hcomap])
    rw [← ringKrullDim_eq_of_ringEquiv (e₁.trans e₂)]
    have hdimBx : ringKrullDim (Localization.Away (algebraMap A B x)) ≤ 2 := by
      rw [ringKrullDim_eq_of_ringEquiv (localizationAwayAffineBlowupEquiv (A := A) x)]
      exact (ringKrullDim_localization_le (Submonoid.powers x) _).trans hdim.le
    exact (ringKrullDim_localization_le Q.primeCompl _).trans hdimBx

/-- `affineBlowupQuotSpanEquivPolynomial` sends the image of `y/x` to `Polynomial.X`. -/
public theorem affineBlowupQuotSpanEquivPolynomial_mk_divBy (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) :
    let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    affineBlowupQuotSpanEquivPolynomial hdim hxy
      (Ideal.Quotient.mk (Ideal.span {algebraMap A B x})
        ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩) = Polynomial.X := by
  intro B hym
  apply (affineBlowupQuotSpanEquivPolynomial hdim hxy).symm.injective
  rw [RingEquiv.symm_apply_apply]
  dsimp only [affineBlowupQuotSpanEquivPolynomial, RingEquiv.symm_symm,
    RingEquiv.ofBijective_apply]
  exact (Polynomial.eval₂_X _ _).symm

/-- In a 2-dimensional regular local ring `A`, `dim_κ (𝔪 / 𝔪²) = 2`. -/
public theorem finrank_cotangentSpace_eq_two (hdim : ringKrullDim A = 2) :
    Module.finrank (ResidueField A) (CotangentSpace A) = 2 := by
  have h1 : (maximalIdeal A).spanFinrank = Module.finrank (ResidueField A) (CotangentSpace A) :=
    IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace A
  have h2 := _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
  rw [hdim, h1] at h2
  exact_mod_cast h2

/-- In a regular local ring of dimension at most `2`, any cotangent-linearly-independent family
`Fin r → 𝔪` has `r ≤ 2`. -/
public theorem card_le_two_of_linearIndependent_cotangentSpace (hdim : ringKrullDim A ≤ 2)
    {r : ℕ} {t : Fin r → A} (ht : ∀ i, t i ∈ maximalIdeal A)
    (hli : LinearIndependent (ResidueField A) (fun i ↦ toCotangentSpace A ⟨t i, ht i⟩)) :
    r ≤ 2 := by
  have hfin : Module.finrank (ResidueField A) (CotangentSpace A) ≤ 2 := by
    have h1 := IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace A
    have h2 := _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
    have hle : (Module.finrank (ResidueField A) (CotangentSpace A) : WithBot ℕ∞) ≤ 2 := by
      rw [← h1, h2]; exact hdim
    exact_mod_cast hle
  have hcard : r ≤ Module.finrank (ResidueField A) (CotangentSpace A) := by
    simpa using hli.fintype_card_le_finrank
  exact hcard.trans hfin

/-- Nakayama lifting from cotangent generators to generators of `maximalIdeal A`. -/
private lemma eq_maximalIdeal_of_span_toCotangent_eq_top {I : Ideal A} (hI : I ≤ maximalIdeal A)
    (hspan : Submodule.span (ResidueField A)
      ((fun x : I ↦ toCotangentSpace A ⟨x.1, hI x.2⟩) '' Set.univ) = ⊤) :
    I = maximalIdeal A := by
  refine le_antisymm hI ?_
  have hle_sup : maximalIdeal A ≤ I ⊔ maximalIdeal A • maximalIdeal A := by
    intro a ha
    have hmem : toCotangentSpace A ⟨a, ha⟩ ∈
        Submodule.span (ResidueField A)
          ((fun x : I ↦ toCotangentSpace A ⟨x.1, hI x.2⟩) '' Set.univ) := by
      rw [hspan]; trivial
    have hmem' : ∀ v ∈ Submodule.span (ResidueField A)
        ((fun x : I ↦ toCotangentSpace A ⟨x.1, hI x.2⟩) '' Set.univ),
        ∃ b : A, ∃ hb : b ∈ I, toCotangentSpace A ⟨b, hI hb⟩ = v := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨x, -, rfl⟩; exact ⟨x.1, x.2, rfl⟩
      · exact ⟨0, I.zero_mem, map_zero _⟩
      · rintro _ _ _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
        exact ⟨b₁ + b₂, I.add_mem hb₁ hb₂, by
          change toCotangentSpace A (⟨b₁, hI hb₁⟩ + ⟨b₂, hI hb₂⟩) = _; rw [map_add]⟩
      · rintro c _ _ ⟨b, hb, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        refine ⟨r * b, I.mul_mem_left r hb, ?_⟩
        change (maximalIdeal A).toCotangent (r • ⟨b, hI hb⟩) =
          Ideal.Quotient.mk (maximalIdeal A) r • (maximalIdeal A).toCotangent ⟨b, hI hb⟩
        rw [map_smul]; rfl
    obtain ⟨b, hbI, hba⟩ := hmem' _ hmem
    have hdiff : a - b ∈ maximalIdeal A ^ 2 := by
      have h0 : (maximalIdeal A).toCotangent (⟨a, ha⟩ - ⟨b, hI hbI⟩) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hba.symm
      exact (Ideal.toCotangent_eq_zero _ _).mp h0
    rw [sq, ← smul_eq_mul] at hdiff
    have haeq : a = b + (a - b) := by ring
    rw [haeq]
    exact Submodule.add_mem_sup hbI hdiff
  exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge hle_sup

/-- In a 2-dim regular local ring `A`, two elements of `𝔪` whose cotangent images are linearly
independent generate `maximalIdeal A`. -/
public theorem span_pair_eq_maximalIdeal_of_linearIndependent (hdim : ringKrullDim A = 2)
    {t : Fin 2 → A} (ht : ∀ i, t i ∈ maximalIdeal A)
    (hli : LinearIndependent (ResidueField A) (fun i ↦ toCotangentSpace A ⟨t i, ht i⟩)) :
    Ideal.span {t 0, t 1} = maximalIdeal A := by
  have hle : Ideal.span {t 0, t 1} ≤ maximalIdeal A := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact ht 0
    · exact ht 1
  refine eq_maximalIdeal_of_span_toCotangent_eq_top hle ?_
  have hfin : Module.finrank (ResidueField A) (CotangentSpace A) = 2 :=
    finrank_cotangentSpace_eq_two hdim
  have hrange : Submodule.span (ResidueField A)
      (Set.range (fun i : Fin 2 ↦ toCotangentSpace A ⟨t i, ht i⟩)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [hfin])
  rw [eq_top_iff, ← hrange, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine Submodule.subset_span ?_
  have hi_mem : t i ∈ Ideal.span {t 0, t 1} := by
    fin_cases i <;> exact Ideal.subset_span (by simp)
  exact ⟨⟨t i, hi_mem⟩, trivial, rfl⟩

/-- In a 2-dim regular local ring `A`, any regular parameter `x ∈ 𝔪 \ 𝔪²` extends to a regular
system of parameters `{x, y}` generating `maximalIdeal A`. -/
public theorem exists_span_pair_eq_maximalIdeal_of_notMem_sq (hdim : ringKrullDim A = 2)
    {x : A} (hxm : x ∈ maximalIdeal A) (hx2 : x ∉ maximalIdeal A ^ 2) :
    ∃ y : A, Ideal.span {x, y} = maximalIdeal A := by
  let v₁ : CotangentSpace A := toCotangentSpace A ⟨x, hxm⟩
  have hv₁ : v₁ ≠ 0 := fun h0 ↦ hx2 ((Ideal.toCotangent_eq_zero _ _).mp h0)
  have hfin : Module.finrank (ResidueField A) (CotangentSpace A) = 2 :=
    finrank_cotangentSpace_eq_two hdim
  have hne_top : Submodule.span (ResidueField A) {v₁} ≠ ⊤ := by
    intro htop
    have h1 := finrank_span_singleton (K := ResidueField A) hv₁
    rw [htop, finrank_top] at h1
    omega
  obtain ⟨w, hw⟩ : ∃ w : CotangentSpace A, w ∉ Submodule.span (ResidueField A) {v₁} := by
    by_contra! hall
    exact hne_top (eq_top_iff.mpr fun w _ ↦ hall w)
  obtain ⟨⟨y, hym⟩, hyw⟩ := Ideal.toCotangent_surjective (maximalIdeal A) w
  refine ⟨y, ?_⟩
  let t : Fin 2 → A := ![x, y]
  have ht : ∀ i : Fin 2, t i ∈ maximalIdeal A := fun i ↦ by
    fin_cases i
    · exact hxm
    · exact hym
  have hli : LinearIndependent (ResidueField A)
      (fun i : Fin 2 ↦ toCotangentSpace A ⟨t i, ht i⟩) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • v₁ + g 1 • w = 0 := by
      rw [Fin.sum_univ_two] at hg
      have h0 : toCotangentSpace A ⟨t 0, ht 0⟩ = v₁ := rfl
      have h1 : toCotangentSpace A ⟨t 1, ht 1⟩ = w := hyw
      rwa [h0, h1] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hw_eq : w = (-(g 1)⁻¹ * g 0) • v₁ := by
        have h' : g 1 • w = (-g 0) • v₁ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg'
        calc w = (g 1)⁻¹ • (g 1 • w) := by rw [inv_smul_smul₀ h1]
          _ = (g 1)⁻¹ • ((-g 0) • v₁) := by rw [h']
          _ = (-(g 1)⁻¹ * g 0) • v₁ := by rw [smul_smul]; ring_nf
      exact hw (hw_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₁)))
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg'
      exact (smul_eq_zero.mp hg').resolve_right hv₁
    intro i
    fin_cases i <;> assumption
  simpa [t] using span_pair_eq_maximalIdeal_of_linearIndependent hdim ht hli

private lemma linearIndependent_fin_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : LinearIndependent K (fun _ : Fin 1 ↦ v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_one] at hg
  rw [Fin.eq_zero i]
  exact (smul_eq_zero.mp hg).resolve_right hv

/-- Generic opaque-ring helper: if `r` is a nonzerodivisor of a regular ring `R` such that
`R ⧸ (r)` is regular, then for every prime `P ∋ r`, `r ∉ 𝔪_{R_P}²`. -/
private lemma notMem_sq_atPrime_of_regular_quotient {R : Type*} [CommRing R] [IsRegularRing R]
    {r : R} (hr : r ∈ nonZeroDivisors R) [hregQ : IsRegularRing (R ⧸ Ideal.span {r})]
    (P : Ideal R) [hP : P.IsPrime] (hrP : r ∈ P) :
    algebraMap R (Localization.AtPrime P) r ∉ maximalIdeal (Localization.AtPrime P) ^ 2 := by
  have _ : IsRegularLocalRing (Localization.AtPrime P) := isRegularRing_iff.mp ‹_› P
  have hrne : algebraMap R (Localization.AtPrime P) r ≠ 0 :=
    nonZeroDivisors.ne_zero
      (IsLocalization.map_nonZeroDivisors_le P.primeCompl (Localization.AtPrime P) ⟨r, hr, rfl⟩)
  have hrmem : algebraMap R (Localization.AtPrime P) r ∈ maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P r).mpr hrP
  rw [← TauCeti.IsRegularLocalRing.quotient_span_singleton_iff hrmem hrne]
  let Q := P.map (Ideal.Quotient.mk (Ideal.span {r}))
  have hle : Ideal.span {r} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hrP
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rwa [Ideal.mk_ker])
  have hQcomap : Q.comap (Ideal.Quotient.mk (Ideal.span {r})) = P := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hle]
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ Ideal.span {r}) P.primeCompl = Q.primeCompl := by
    ext w
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    change (∃ a ∈ P.primeCompl, Ideal.Quotient.mk (Ideal.span {r}) a =
        Ideal.Quotient.mk (Ideal.span {r}) b) ↔ Ideal.Quotient.mk (Ideal.span {r}) b ∉ Q
    constructor
    · rintro ⟨a, ha, hab⟩ hmemQ
      have hba : a - b ∈ Ideal.span {r} := Ideal.Quotient.eq.mp hab
      have hbP : b ∈ P := by
        have : b ∈ Q.comap (Ideal.Quotient.mk (Ideal.span {r})) := hmemQ
        rwa [hQcomap] at this
      exact ha (by simpa using P.add_mem (hle hba) hbP)
    · intro hbQ
      exact ⟨b, fun hbP ↦ hbQ (Ideal.mem_map_of_mem _ hbP), rfl⟩
  have hloc : IsLocalization Q.primeCompl
      (Localization.AtPrime P ⧸ (Ideal.span {r}).map (algebraMap R (Localization.AtPrime P))) := by
    rw [← hsub]; exact inferInstance
  have hspan : (Ideal.span {r}).map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) r} := by
    rw [Ideal.map_span, Set.image_singleton]
  let e1 : Localization.AtPrime Q ≃+*
      Localization.AtPrime P ⧸ Ideal.span {algebraMap R (Localization.AtPrime P) r} :=
    (IsLocalization.algEquiv Q.primeCompl _ (Localization.AtPrime Q)).toRingEquiv.symm.trans
      (Ideal.quotientEquivAlgOfEq R hspan).toRingEquiv
  have _ : IsRegularLocalRing (Localization.AtPrime Q) := isRegularRing_iff.mp hregQ Q
  exact IsRegularLocalRing.of_ringEquiv e1

/-- Generic opaque-ring helper: if `r` is a nonzerodivisor of a regular ring `R` with `R / (r)`
regular, then `(r)` is locally regular normal crossings at every prime `P` of `R`. -/
private lemma localRNC_span_singleton_of_regular_quotient {R : Type*} [CommRing R]
    [IsRegularRing R] {r : R} (hr : r ∈ nonZeroDivisors R)
    [IsRegularRing (R ⧸ Ideal.span {r})] (P : Ideal R) [P.IsPrime] :
    ∃ (n : ℕ) (u : Fin n → Localization.AtPrime P)
      (hu : ∀ i, u i ∈ maximalIdeal (Localization.AtPrime P)),
      LinearIndependent (ResidueField (Localization.AtPrime P))
        (fun i ↦ toCotangentSpace (Localization.AtPrime P) ⟨u i, hu i⟩) ∧
      (Ideal.span {r}).map (algebraMap R (Localization.AtPrime P)) = Ideal.span {∏ i, u i} := by
  by_cases hrP : r ∈ P
  · refine ⟨1, fun _ ↦ algebraMap R (Localization.AtPrime P) r,
      fun _ ↦ (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P r).mpr hrP, ?_, ?_⟩
    · refine linearIndependent_fin_one fun h0 ↦ ?_
      exact notMem_sq_atPrime_of_regular_quotient hr P hrP ((Ideal.toCotangent_eq_zero _ _).mp h0)
    · rw [Ideal.map_span, Set.image_singleton, Fin.prod_univ_one]
  · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, ?_⟩
    rw [Fin.prod_univ_zero, Ideal.span_singleton_one, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_eq_top]
    exact IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨r, hrP⟩

/-- Generic opaque-ring helper for `(r * t)` when `R` is a regular domain of dim `≤ 2`,
`R / (r) ≃+* k[X]` sends `t` to `X`, and `r * t` is a regular parameter away from `r`. -/
private lemma localRNC_span_mul_of_polynomial_quotient {R : Type*} [CommRing R] [IsRegularRing R]
    [IsDomain R] (hdimR : ringKrullDim R ≤ 2) {k : Type*} [Field k] {r t : R}
    (hr0 : r ≠ 0) (e : R ⧸ Ideal.span {r} ≃+* Polynomial k)
    (ht : e (Ideal.Quotient.mk (Ideal.span {r}) t) = Polynomial.X)
    (haway : ∀ P : Ideal R, [P.IsPrime] → r ∉ P → t ∈ P →
      algebraMap R (Localization.AtPrime P) (r * t) ∉ maximalIdeal (Localization.AtPrime P) ^ 2)
    (P : Ideal R) [hP : P.IsPrime] :
    ∃ (n : ℕ) (u : Fin n → Localization.AtPrime P)
      (hu : ∀ i, u i ∈ maximalIdeal (Localization.AtPrime P)),
      LinearIndependent (ResidueField (Localization.AtPrime P))
        (fun i ↦ toCotangentSpace (Localization.AtPrime P) ⟨u i, hu i⟩) ∧
      (Ideal.span {r * t}).map (algebraMap R (Localization.AtPrime P)) =
        Ideal.span {∏ i, u i} := by
  have _ : IsRegularRing (Polynomial k) := isRegularRing_polynomial_field k
  have hregQ : IsRegularRing (R ⧸ Ideal.span {r}) := isRegularRing_of_ringEquiv e
  have _ : IsRegularLocalRing (Localization.AtPrime P) := isRegularRing_iff.mp ‹_› P
  by_cases hrP : r ∈ P
  · by_cases htP : t ∈ P
    · let q : R →+* (R ⧸ Ideal.span {r}) := Ideal.Quotient.mk _
      have hP_eq : P = Ideal.span {r, t} := by
        let Q := P.map q
        have hle : Ideal.span {r} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hrP
        have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rwa [Ideal.mk_ker])
        let S := Q.map e.toRingHom
        have hS : S.IsPrime := Ideal.map_isPrime_of_surjective e.surjective
          (fun a ha ↦ (e.injective (ha.trans (map_zero _).symm)).symm ▸ Q.zero_mem)
        have hXS : Polynomial.X ∈ S := ht ▸ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ htP)
        have hmaxX : (Ideal.span {Polynomial.X} : Ideal (Polynomial k)).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
        have hS_eq : S = Ideal.span {Polynomial.X} :=
          (hmaxX.eq_of_le hS.ne_top ((Ideal.span_singleton_le_iff_mem S).mpr hXS)).symm
        refine le_antisymm ?_ (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption))
        intro b hb
        have hqb : e (q b) ∈ Ideal.span {Polynomial.X} :=
          hS_eq ▸ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hb)
        obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hqb
        obtain ⟨w, hw⟩ := e.surjective p
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective w
        have hdiff : q b = q (c * t) := e.injective (by rw [map_mul, map_mul, hw, ht, hp])
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hdiff)
        have hbeq : b = a * r + c * t := by linear_combination -ha
        rw [hbeq]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ a (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ c (Ideal.subset_span (by simp)))
      have hprime_r : (Ideal.span {r}).IsPrime := by
        rw [← Ideal.Quotient.isDomain_iff_prime]
        exact Function.Injective.isDomain e.toRingHom e.injective
      have hbot_lt : (⊥ : Ideal R) < Ideal.span {r} := by
        rw [bot_lt_iff_ne_bot]
        intro hbot
        exact hr0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self r))
      have hr_lt : Ideal.span {r} < P := by
        refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem P).mpr hrP) fun heq ↦ ?_
        have h0 : e (q t) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (heq.symm ▸ htP), map_zero]
        exact Polynomial.X_ne_zero (ht.symm.trans h0)
      have hdim_P : ringKrullDim (Localization.AtPrime P) = 2 := by
        refine le_antisymm ?_ ?_
        · rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
          exact (ringKrullDim_le_iff_height_le 2).mp hdimR hP
        · rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
          have h1 : (⊥ : Ideal R).height < (Ideal.span {r}).height :=
            Ideal.height_strict_mono_of_isPrime hbot_lt
          have h2 : (Ideal.span {r}).height < P.height :=
            Ideal.height_strict_mono_of_isPrime hr_lt
          have h1' : (1 : ℕ∞) ≤ (Ideal.span {r}).height := by
            simpa using Order.add_one_le_of_lt (lt_of_le_of_lt zero_le h1)
          have h2' : (2 : ℕ∞) ≤ P.height := Order.add_one_le_of_lt (lt_of_le_of_lt h1' h2)
          exact WithBot.coe_le_coe.mpr h2'
      let u : Fin 2 → Localization.AtPrime P :=
        ![algebraMap R (Localization.AtPrime P) r, algebraMap R (Localization.AtPrime P) t]
      have hu : ∀ i : Fin 2, u i ∈ maximalIdeal (Localization.AtPrime P) := fun i ↦ by
        fin_cases i
        · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P r).mpr hrP
        · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P t).mpr htP
      have hli : LinearIndependent (ResidueField (Localization.AtPrime P))
          (fun i : Fin 2 ↦ toCotangentSpace (Localization.AtPrime P) ⟨u i, hu i⟩) := by
        have hfin := finrank_cotangentSpace_eq_two hdim_P
        refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp [hfin])
        rw [top_le_iff, eq_top_iff]
        intro w _
        obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.toCotangent_surjective _ w
        have hz_span : z ∈ Ideal.span {u 0, u 1} := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal] at hz
          have hmap : P.map (algebraMap R (Localization.AtPrime P)) = Ideal.span {u 0, u 1} := by
            have h1 := congrArg (Ideal.map (algebraMap R (Localization.AtPrime P))) hP_eq
            rw [h1, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
            rfl
          rwa [hmap] at hz
        obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hz_span
        have hvec : (⟨z, hz⟩ : maximalIdeal (Localization.AtPrime P)) =
            a • ⟨u 0, hu 0⟩ + b • ⟨u 1, hu 1⟩ := by
          ext; simpa [smul_eq_mul] using hab.symm
        change (maximalIdeal _).toCotangent ⟨z, hz⟩ ∈ _
        rw [hvec, map_add, map_smul, map_smul]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ (residue _ a)
            (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
          (Submodule.smul_mem _ (residue _ b)
            (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))
      refine ⟨2, u, hu, hli, ?_⟩
      rw [Ideal.map_span, Set.image_singleton, map_mul, Fin.prod_univ_two]
      rfl
    · obtain ⟨n, u, hu, hli, hspan⟩ :=
        localRNC_span_singleton_of_regular_quotient (mem_nonZeroDivisors_of_ne_zero hr0) P
      refine ⟨n, u, hu, hli, ?_⟩
      rw [← hspan, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
        map_mul, Ideal.span_singleton_mul_right_unit
          (IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨t, htP⟩)]
  · by_cases htP : t ∈ P
    · refine ⟨1, fun _ ↦ algebraMap R (Localization.AtPrime P) (r * t),
        fun _ ↦ (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr (P.mul_mem_left r htP),
        ?_, ?_⟩
      · refine linearIndependent_fin_one fun h0 ↦ ?_
        exact haway P hrP htP ((Ideal.toCotangent_eq_zero _ _).mp h0)
      · rw [Ideal.map_span, Set.image_singleton, Fin.prod_univ_one]
    · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, ?_⟩
      rw [Fin.prod_univ_zero, Ideal.span_singleton_one, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_eq_top]
      exact IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P)
        ⟨r * t, P.primeCompl.mul_mem hrP htP⟩

/-- Local regular-normal-crossings criterion on the `x`-chart `B = A[𝔪/x]` for the exceptional
divisor `(x)`. -/
public theorem localRNC_span_x_atPrime (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A)
    (P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))) [P.IsPrime] :
    let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
    ∃ (r : ℕ) (u : Fin r → Localization.AtPrime P)
      (hu : ∀ i, u i ∈ maximalIdeal (Localization.AtPrime P)),
      LinearIndependent (ResidueField (Localization.AtPrime P))
        (fun i ↦ toCotangentSpace (Localization.AtPrime P) ⟨u i, hu i⟩) ∧
      (Ideal.span {algebraMap A B x}).map (algebraMap B (Localization.AtPrime P)) =
        Ideal.span {∏ i, u i} := by
  intro B
  have _ : IsRegularRing B := isRegularRing_affineBlowup_maximalIdeal hdim hxy
  have _ : IsRegularRing (Polynomial (ResidueField A)) :=
    isRegularRing_polynomial_field (ResidueField A)
  have hregQ : IsRegularRing (B ⧸ Ideal.span {algebraMap A B x}) :=
    isRegularRing_of_ringEquiv (affineBlowupQuotSpanEquivPolynomial hdim hxy)
  have hregx : algebraMap A B x ∈ nonZeroDivisors B :=
    mem_nonZeroDivisors_iff_left.mpr fun r hr ↦
      Ideal.isRegular_algebraMap_affineBlowup.left (hr.trans (mul_zero _).symm)
  exact localRNC_span_singleton_of_regular_quotient hregx P

/-- Transport `y ∉ 𝔪²` across an isomorphism of local rings `e : R₁ ≃+* R₂`. -/
private lemma notMem_sq_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [IsLocalRing R₁]
    [CommRing R₂] [IsLocalRing R₂] (e : R₁ ≃+* R₂) {y : R₁} (hy : y ∉ maximalIdeal R₁ ^ 2) :
    e y ∉ maximalIdeal R₂ ^ 2 := by
  intro hsq
  apply hy
  have hmap_max : (maximalIdeal R₁).map e.toRingHom = maximalIdeal R₂ := by
    ext z
    constructor
    · intro hz
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [IsLocalRing.mem_maximalIdeal] at hw ⊢
      exact fun hu ↦ hw (by simpa using hu.map e.symm.toRingHom)
    · intro hz
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      rw [IsLocalRing.mem_maximalIdeal] at hz ⊢
      exact fun hu ↦ hz (by simpa using hu.map e.toRingHom)
  have hmem_map : e y ∈ (maximalIdeal R₁ ^ 2).map e.toRingHom := by
    rw [Ideal.map_pow, hmap_max]; exact hsq
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hmem_map
  obtain ⟨w, hw, hweq⟩ := hmem_map
  exact e.injective hweq ▸ hw

/-- Local regular-normal-crossings criterion on the `x`-chart `B = A[𝔪/x]` for the crossing
divisor `(x * (y/x))`. -/
public theorem localRNC_span_x_mul_t_atPrime (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A)
    (P : Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x))) [P.IsPrime] :
    let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    let t : B := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
    ∃ (r : ℕ) (u : Fin r → Localization.AtPrime P)
      (hu : ∀ i, u i ∈ maximalIdeal (Localization.AtPrime P)),
      LinearIndependent (ResidueField (Localization.AtPrime P))
        (fun i ↦ toCotangentSpace (Localization.AtPrime P) ⟨u i, hu i⟩) ∧
      (Ideal.span {algebraMap A B x * t}).map (algebraMap B (Localization.AtPrime P)) =
        Ideal.span {∏ i, u i} := by
  intro B hym t
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have _ : IsRegularRing B := isRegularRing_affineBlowup_maximalIdeal hdim hxy
  have hdimB : ringKrullDim B ≤ 2 := ringKrullDim_affineBlowup_maximalIdeal_le_two hdim hxy
  have hx0 : x ≠ 0 :=
    TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal
      (IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)) hxy
  have hpow_nzd : Submonoid.powers x ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hx0) n
  have _ : IsDomain (Localization.Away x) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers x) hpow_nzd
  have _ : IsDomain B := Subalgebra.isDomain B
  have hrx0 : algebraMap A B x ≠ 0 := by
    intro h0
    exact hx0 (IsLocalization.injective (M := Submonoid.powers x) (Localization.Away x) hpow_nzd
      ((congrArg Subtype.val h0).trans (map_zero _).symm))
  have hyt : algebraMap A B x * t = algebraMap A B y := by
    ext
    change algebraMap A (Localization.Away x) x * divBy y x =
      algebraMap A (Localization.Away x) y
    rw [algebraMap_mul_divBy]
  refine localRNC_span_mul_of_polynomial_quotient hdimB hrx0
    (affineBlowupQuotSpanEquivPolynomial hdim hxy)
    (affineBlowupQuotSpanEquivPolynomial_mk_divBy hdim hxy) ?_ P
  intro P' hP' hxP' htP'
  -- Away from `x`, `B_{P'}` is DIRECTLY a localization of `A` at `PA := P' ∩ A`!
  let PA : Ideal A := P'.comap (algebraMap A B)
  have hPA : PA.IsPrime := Ideal.comap_isPrime (algebraMap A B) P'
  have hloc_PA : IsLocalization PA.primeCompl (Localization.AtPrime P') := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, ha⟩
      exact IsLocalization.map_units (M := P'.primeCompl) (Localization.AtPrime P')
        ⟨algebraMap A B a, ha⟩
    · intro z
      obtain ⟨⟨b, s⟩, hzs⟩ := IsLocalization.surj P'.primeCompl z
      obtain ⟨k, w, _, hbk⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away x) hxm).mp b.2
      obtain ⟨l, v, _, hsl⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away x) hxm).mp s.1.2
      have hbk' : algebraMap A B x ^ k * b = algebraMap A B w := Subtype.ext (by
        simpa [Subalgebra.coe_mul, Subalgebra.coe_pow] using hbk)
      have hsl' : algebraMap A B x ^ l * s.1 = algebraMap A B v := Subtype.ext (by
        simpa [Subalgebra.coe_mul, Subalgebra.coe_pow] using hsl)
      have hv_not : x ^ k * v ∈ PA.primeCompl := by
        change algebraMap A B (x ^ k * v) ∉ P'
        rw [map_mul, map_pow, ← hsl', ← mul_assoc]
        exact P'.primeCompl.mul_mem
          (P'.primeCompl.mul_mem (P'.primeCompl.pow_mem hxP' k) (P'.primeCompl.pow_mem hxP' l)) s.2
      refine ⟨(x ^ l * w, ⟨x ^ k * v, hv_not⟩), ?_⟩
      change z * algebraMap B (Localization.AtPrime P') (algebraMap A B (x ^ k * v)) =
        algebraMap B (Localization.AtPrime P') (algebraMap A B (x ^ l * w))
      have hzs' : z * algebraMap B (Localization.AtPrime P') s.1 =
          algebraMap B (Localization.AtPrime P') b := hzs
      simp only [map_mul, map_pow, ← hsl', ← hbk']
      linear_combination
        (algebraMap B (Localization.AtPrime P') (algebraMap A B x) ^ k *
          algebraMap B (Localization.AtPrime P') (algebraMap A B x) ^ l) * hzs'
    · intro a₁ a₂ ha
      obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists P'.primeCompl (Localization.AtPrime P')).mp ha
      obtain ⟨l, v, _, hsl⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away x) hxm).mp s.1.2
      have hsl' : algebraMap A B x ^ l * s.1 = algebraMap A B v := Subtype.ext (by
        simpa [Subalgebra.coe_mul, Subalgebra.coe_pow] using hsl)
      have hv_not : v ∈ PA.primeCompl := by
        change algebraMap A B v ∉ P'
        rw [← hsl']
        exact P'.primeCompl.mul_mem (P'.primeCompl.pow_mem hxP' l) s.2
      refine ⟨⟨v, hv_not⟩, ?_⟩
      have hinjA : Function.Injective (algebraMap A B) := fun u₁ u₂ hu ↦
        IsLocalization.injective (M := Submonoid.powers x) (Localization.Away x) hpow_nzd
          (congrArg Subtype.val hu)
      apply hinjA
      rw [map_mul, map_mul, ← hsl', mul_assoc, mul_assoc]
      exact congrArg (algebraMap A B x ^ l * ·) hs
  let e : Localization.AtPrime PA ≃ₐ[A] Localization.AtPrime P' :=
    IsLocalization.algEquiv PA.primeCompl (Localization.AtPrime PA) (Localization.AtPrime P')
  have hyPA : y ∈ PA := by
    change algebraMap A B y ∈ P'
    rw [← hyt]; exact P'.mul_mem_left _ htP'
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
  have hyx_span : Ideal.span {y, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
  have hy2 : y ∉ maximalIdeal A ^ 2 :=
    TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hyx_span
  have hy0 : y ≠ 0 :=
    TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hyx_span
  have _ : IsRegularLocalRing (A ⧸ Ideal.span {y}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hym hy2
  have hnot_sq_PA : algebraMap A (Localization.AtPrime PA) y ∉
      maximalIdeal (Localization.AtPrime PA) ^ 2 :=
    notMem_sq_atPrime_of_regular_quotient (mem_nonZeroDivisors_of_ne_zero hy0) PA hyPA
  have hcomm : e (algebraMap A (Localization.AtPrime PA) y) =
      algebraMap B (Localization.AtPrime P') (algebraMap A B y) := e.commutes y
  rw [hyt, ← hcomm]
  exact notMem_sq_of_ringEquiv e.toRingEquiv hnot_sq_PA

/-- Every stalk of `Proj (grade (maximalIdeal A))` is a regular local ring of Krull dimension
at most `2`. -/
public theorem isRegularLocalRing_and_dim_stalk_proj_maximalIdeal (hdim : ringKrullDim A = 2)
    (w : Proj (grade (maximalIdeal A))) :
    IsRegularLocalRing ((Proj (grade (maximalIdeal A))).presheaf.stalk w) ∧
      ringKrullDim ((Proj (grade (maximalIdeal A))).presheaf.stalk w) ≤ 2 := by
  obtain ⟨x, y, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let s : Fin 2 → A := ![x, y]
  have hs : Ideal.span (Set.range s) = maximalIdeal A := by
    rw [show Set.range s = {x, y} by ext a; simp [s, or_comm]]; exact hxy
  have hcov := TauCeti.AlgebraicGeometry.iSup_opensRange_affineBlowupι (I := maximalIdeal A) hs
  have hw : w ∈ ⨆ i : Fin 2,
      (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away (s i))
        (hs ▸ Ideal.subset_span (Set.mem_range_self i))).opensRange := by
    rw [hcov]; trivial
  rw [Opens.mem_iSup] at hw
  obtain ⟨i, hi⟩ := hw
  obtain ⟨z, hzw⟩ := hi
  have hstalk_of : ∀ {a b : A} (hab : Ideal.span {a, b} = maximalIdeal A)
      (ham : a ∈ maximalIdeal A)
      (z : Spec (.of ((maximalIdeal A).affineBlowup a (Localization.Away a))))
      (hz : TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a) ham z = w),
      IsRegularLocalRing ((Proj (grade (maximalIdeal A))).presheaf.stalk w) ∧
        ringKrullDim ((Proj (grade (maximalIdeal A))).presheaf.stalk w) ≤ 2 := by
    intro a b hab ham z hz
    have _ : IsRegularRing ((maximalIdeal A).affineBlowup a (Localization.Away a)) :=
      isRegularRing_affineBlowup_maximalIdeal hdim hab
    have hdimB : ringKrullDim ((maximalIdeal A).affineBlowup a (Localization.Away a)) ≤ 2 :=
      ringKrullDim_affineBlowup_maximalIdeal_le_two hdim hab
    let f := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a) ham
    have hreg_z : IsRegularLocalRing ((Spec (.of _)).presheaf.stalk z) :=
      (isRegular_Spec (.of _)).isRegularLocalRing_stalk z
    have hdim_z : ringKrullDim ((Spec (.of _)).presheaf.stalk z) ≤ 2 := by
      rw [ringKrullDim_stalk_eq_coheight, ← idealHeight_eq_coheight]
      exact (ringKrullDim_le_iff_height_le 2).mp hdimB z.isPrime
    subst hz
    have hreg_w : IsRegularLocalRing ((Proj (grade (maximalIdeal A))).presheaf.stalk (f z)) :=
      (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion f z).mpr hreg_z
    have hdim_w : ringKrullDim ((Proj (grade (maximalIdeal A))).presheaf.stalk (f z)) ≤ 2 := by
      have e := (asIso (f.stalkMap z)).commRingCatIsoToRingEquiv
      rw [ringKrullDim_eq_of_ringEquiv e]
      exact hdim_z
    exact ⟨hreg_w, hdim_w⟩
  fin_cases i
  · exact hstalk_of hxy hxm z hzw
  · exact hstalk_of (by rw [Set.pair_comm]; exact hxy) hym z hzw

/-- The local blowup `Proj (grade (maximalIdeal A)) ⟶ Spec A` of a 2-dim regular local ring has
at least two distinct points lying over the closed point `maximalIdeal A`. -/
public theorem exists_ne_proj_maximalIdeal_over_maximalIdeal (hdim : ringKrullDim A = 2) :
    ∃ w₁ w₂ : Proj (grade (maximalIdeal A)), w₁ ≠ w₂ ∧
      (Proj.toSpecCoeff (grade (maximalIdeal A))) w₁ =
        ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ ∧
      (Proj.toSpecCoeff (grade (maximalIdeal A))) w₂ =
        ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ := by
  obtain ⟨x, y, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hyx : Ideal.span {y, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
  let B₁ := (maximalIdeal A).affineBlowup x (Localization.Away x)
  let B₂ := (maximalIdeal A).affineBlowup y (Localization.Away y)
  let t : B₁ := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  let s : B₂ := ⟨divBy x y, Ideal.divBy_mem_affineBlowup hxm⟩
  let e₁ := affineBlowupQuotSpanEquivPolynomial hdim hxy
  let e₂ := affineBlowupQuotSpanEquivPolynomial hdim hyx
  let q₁ : B₁ →+* (B₁ ⧸ Ideal.span {algebraMap A B₁ x}) := Ideal.Quotient.mk _
  let q₂ : B₂ →+* (B₂ ⧸ Ideal.span {algebraMap A B₂ y}) := Ideal.Quotient.mk _
  let P₁ : Ideal B₁ :=
    (Ideal.span {Polynomial.X} : Ideal (Polynomial (ResidueField A))).comap
      (e₁.toRingHom.comp q₁)
  let P₂ : Ideal B₂ :=
    (Ideal.span {Polynomial.X} : Ideal (Polynomial (ResidueField A))).comap
      (e₂.toRingHom.comp q₂)
  have hmaxX : (Ideal.span {Polynomial.X} : Ideal (Polynomial (ResidueField A))).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have hP₁ : P₁.IsPrime := Ideal.comap_isPrime _ _
  have hP₂ : P₂.IsPrime := Ideal.comap_isPrime _ _
  let ι₁ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away x) hxm
  let ι₂ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y) hym
  let p₁ : Spec (.of B₁) := ⟨P₁, hP₁⟩
  let p₂ : Spec (.of B₂) := ⟨P₂, hP₂⟩
  let w₁ : Proj (grade (maximalIdeal A)) := ι₁ p₁
  let w₂ : Proj (grade (maximalIdeal A)) := ι₂ p₂
  have hcomp₁ : ι₁ ≫ Proj.toSpecCoeff (grade (maximalIdeal A)) =
      Spec.map (CommRingCat.ofHom (algebraMap A B₁)) := by
    rw [TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra,
      TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero]
  have hcomp₂ : ι₂ ≫ Proj.toSpecCoeff (grade (maximalIdeal A)) =
      Spec.map (CommRingCat.ofHom (algebraMap A B₂)) := by
    rw [TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra,
      TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero]
  have hw₁_over : (Proj.toSpecCoeff (grade (maximalIdeal A))) w₁ =
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ := by
    have h1 : (Proj.toSpecCoeff (grade (maximalIdeal A))) w₁ =
        Spec.map (CommRingCat.ofHom (algebraMap A B₁)) p₁ := by
      rw [← hcomp₁]; rfl
    rw [h1]
    refine PrimeSpectrum.ext ?_
    change P₁.comap (algebraMap A B₁) = maximalIdeal A
    have hle : maximalIdeal A ≤ P₁.comap (algebraMap A B₁) := by
      rw [← hxy, Ideal.span_le]
      rintro c (hc | hc)
      · rw [hc]
        change e₁ (q₁ (algebraMap A B₁ x)) ∈ Ideal.span {Polynomial.X}
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
        exact Ideal.zero_mem _
      · rw [hc]
        change e₁ (q₁ (algebraMap A B₁ y)) ∈ Ideal.span {Polynomial.X}
        have hyt : algebraMap A B₁ y = algebraMap A B₁ x * t := by
          ext; change algebraMap A (Localization.Away x) y =
            algebraMap A (Localization.Away x) x * divBy y x
          rw [algebraMap_mul_divBy]
        rw [hyt, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right t _ (Ideal.mem_span_singleton_self _)), map_zero]
        exact Ideal.zero_mem _
    exact ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
      (Ideal.comap_isPrime _ P₁).ne_top hle).symm
  have hw₂_over : (Proj.toSpecCoeff (grade (maximalIdeal A))) w₂ =
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ := by
    have h2 : (Proj.toSpecCoeff (grade (maximalIdeal A))) w₂ =
        Spec.map (CommRingCat.ofHom (algebraMap A B₂)) p₂ := by
      rw [← hcomp₂]; rfl
    rw [h2]
    refine PrimeSpectrum.ext ?_
    change P₂.comap (algebraMap A B₂) = maximalIdeal A
    have hle : maximalIdeal A ≤ P₂.comap (algebraMap A B₂) := by
      rw [← hyx, Ideal.span_le]
      rintro c (hc | hc)
      · rw [hc]
        change e₂ (q₂ (algebraMap A B₂ y)) ∈ Ideal.span {Polynomial.X}
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
        exact Ideal.zero_mem _
      · rw [hc]
        change e₂ (q₂ (algebraMap A B₂ x)) ∈ Ideal.span {Polynomial.X}
        have hxs : algebraMap A B₂ x = algebraMap A B₂ y * s := by
          ext; change algebraMap A (Localization.Away y) x =
            algebraMap A (Localization.Away y) y * divBy x y
          rw [algebraMap_mul_divBy]
        rw [hxs, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right s _ (Ideal.mem_span_singleton_self _)), map_zero]
        exact Ideal.zero_mem _
    exact ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
      (Ideal.comap_isPrime _ P₂).ne_top hle).symm
  -- `w₁ ∈ D₊(x t)` whereas `w₂ ∉ D₊(x t)` since `ι₂⁻¹(D₊(x t)) = D(x/y)` and `x/y ∈ P₂`!
  have hsP₂ : s ∈ P₂ := by
    change e₂ (q₂ s) ∈ Ideal.span {Polynomial.X}
    rw [affineBlowupQuotSpanEquivPolynomial_mk_divBy hdim hyx]
    exact Ideal.mem_span_singleton_self _
  have hne : w₁ ≠ w₂ := by
    intro heq
    have hw₁_mem : w₁ ∈ Proj.basicOpen (grade (maximalIdeal A))
        (reesAlgebra.monomialDegreeOne hxm) := by
      rw [← TauCeti.AlgebraicGeometry.opensRange_affineBlowupι (S := Localization.Away x) hxm]
      exact ⟨p₁, rfl⟩
    rw [heq] at hw₁_mem
    have hp₂_mem : p₂ ∈ ι₂ ⁻¹ᵁ Proj.basicOpen (grade (maximalIdeal A))
        (reesAlgebra.monomialDegreeOne hxm) := hw₁_mem
    rw [TauCeti.AlgebraicGeometry.affineBlowupι_preimage_basicOpen] at hp₂_mem
    exact hp₂_mem hsP₂
  exact ⟨w₁, w₂, hne, hw₁_over, hw₂_over⟩

end LocalSurfaceBlowup

end

end AlgebraicGeometry

