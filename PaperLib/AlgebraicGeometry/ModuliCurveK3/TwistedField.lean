/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwistedSection

/-!
# Generic Fiber Function Field and Base Change for Twisted Plumbings

This module constructs the generic-fiber coordinate ring `twistedChainAlg`, its fraction field
`twistedChainField`, component evaluation homomorphisms `twistedChainEval`, exact constants
(`isIntegrallyClosedIn_twistedChainField`), the base-change embedding `chainFieldBaseChange` from
the `A_0`-chain field `chainField 1 g`, exact dimensions of `twistedChainSectionSubspace`, and
the one-variable function field structure `isFunctionField_twistedChainField`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

universe u

namespace AlgebraicGeometry

section TwistedChainField

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (hE : IsFunctionField K E) (O : Place K E)
variable {p q : Place K E} {up uq : E} (hup : p.ord up = 1) (huq : q.ord uq = 1)

/-- The generic-fiber coordinate ring `twistedChainAlg e u₀ g ⊂ Fin g → LaurentSeries E`. -/
noncomputable def twistedChainAlg {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (g : ℕ) :
    Subring (Fin g → LaurentSeries E) where
  carrier :=
    { f | ∃ (k : ℕ) (s : Fin g → PowerSeries E),
        s ∈ twistedChainRing hE O hup huq he u₀ g ∧
        ∀ i : Fin g, f i = HahnSeries.single (-(k : ℤ)) (1 : E) *
          HahnSeries.ofPowerSeries ℤ E (s i) }
  mul_mem' := by
    rintro _ _ ⟨k₁, s₁, hs₁, hf₁⟩ ⟨k₂, s₂, hs₂, hf₂⟩
    refine ⟨k₁ + k₂, s₁ * s₂, Subalgebra.mul_mem _ hs₁ hs₂, fun i ↦ ?_⟩
    simp only [Pi.mul_apply, hf₁ i, hf₂ i, map_mul]
    have hsingle : HahnSeries.single (-((k₁ + k₂ : ℕ) : ℤ)) (1 : E) =
        HahnSeries.single (-(k₁ : ℤ)) (1 : E) * HahnSeries.single (-(k₂ : ℤ)) (1 : E) := by
      rw [HahnSeries.single_mul_single, one_mul, Nat.cast_add, neg_add]
    rw [hsingle]; ring
  one_mem' := ⟨0, 1, Subalgebra.one_mem _, fun i ↦ by
    simp only [Nat.cast_zero, neg_zero, Pi.one_apply, map_one, mul_one]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨k₁, s₁, hs₁, hf₁⟩ ⟨k₂, s₂, hs₂, hf₂⟩
    let k := max k₁ k₂
    let s := (PowerSeries.X : PowerSeries K) ^ (k - k₁) • s₁ +
      (PowerSeries.X : PowerSeries K) ^ (k - k₂) • s₂
    have hs : s ∈ twistedChainRing hE O hup huq he u₀ g :=
      Subalgebra.add_mem _ (Subalgebra.smul_mem _ hs₁ _) (Subalgebra.smul_mem _ hs₂ _)
    refine ⟨k, s, hs, fun i ↦ ?_⟩
    simp only [Pi.add_apply, hf₁ i, hf₂ i, s, map_add, mul_add]
    have hshift : ∀ (r : ℕ) (t : PowerSeries E),
        HahnSeries.ofPowerSeries ℤ E
            (PowerSeries.map (algebraMap K E) ((PowerSeries.X : PowerSeries K) ^ r) * t) =
          HahnSeries.single (r : ℤ) (1 : E) * HahnSeries.ofPowerSeries ℤ E t := fun r t ↦ by
      rw [map_pow, PowerSeries.map_X, map_mul, HahnSeries.ofPowerSeries_X_pow]
    have h1 : HahnSeries.single (-(k : ℤ)) (1 : E) *
        HahnSeries.ofPowerSeries ℤ E (((PowerSeries.X : PowerSeries K) ^ (k - k₁) • s₁) i) =
        HahnSeries.single (-(k₁ : ℤ)) (1 : E) * HahnSeries.ofPowerSeries ℤ E (s₁ i) := by
      change HahnSeries.single (-(k : ℤ)) (1 : E) * HahnSeries.ofPowerSeries ℤ E
          (PowerSeries.map (algebraMap K E) ((PowerSeries.X : PowerSeries K) ^ (k - k₁)) *
            s₁ i) = _
      rw [hshift, ← mul_assoc, HahnSeries.single_mul_single, one_mul]
      have : -(k : ℤ) + ((k - k₁ : ℕ) : ℤ) = -(k₁ : ℤ) := by
        have := le_max_left k₁ k₂; omega
      rw [this]
    have h2 : HahnSeries.single (-(k : ℤ)) (1 : E) *
        HahnSeries.ofPowerSeries ℤ E (((PowerSeries.X : PowerSeries K) ^ (k - k₂) • s₂) i) =
        HahnSeries.single (-(k₂ : ℤ)) (1 : E) * HahnSeries.ofPowerSeries ℤ E (s₂ i) := by
      change HahnSeries.single (-(k : ℤ)) (1 : E) * HahnSeries.ofPowerSeries ℤ E
          (PowerSeries.map (algebraMap K E) ((PowerSeries.X : PowerSeries K) ^ (k - k₂)) *
            s₂ i) = _
      rw [hshift, ← mul_assoc, HahnSeries.single_mul_single, one_mul]
      have : -(k : ℤ) + ((k - k₂ : ℕ) : ℤ) = -(k₂ : ℤ) := by
        have := le_max_right k₁ k₂; omega
      rw [this]
    rw [h1, h2]
  zero_mem' := ⟨0, 0, Subalgebra.zero_mem _, fun _ ↦ by simp⟩
  neg_mem' := fun ⟨k, s, hs, hf⟩ ↦ ⟨k, -s, Subalgebra.neg_mem _ hs, fun i ↦ by simp [hf i]⟩

/-- Membership characterization for `twistedChainAlg`. -/
@[simp]
theorem mem_twistedChainAlg_iff {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ}
    {f : Fin g → LaurentSeries E} :
    f ∈ twistedChainAlg hE O hup huq he u₀ g ↔
      ∃ (k : ℕ) (s : Fin g → PowerSeries E),
        s ∈ twistedChainRing hE O hup huq he u₀ g ∧
        ∀ i : Fin g, f i = HahnSeries.single (-(k : ℤ)) (1 : E) *
          HahnSeries.ofPowerSeries ℤ E (s i) :=
  Iff.rfl

/-- Scalar homomorphism `LaurentSeries K →+* twistedChainAlg e u₀ g`. -/
noncomputable def twistedChainAlgScalarHom {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (g : ℕ) :
    LaurentSeries K →+* twistedChainAlg hE O hup huq he u₀ g where
  toFun c := ⟨fun _ ↦ laurentMap (algebraMap K E) c, by
    by_cases hc : c = 0
    · subst hc
      have h0 : (fun _ : Fin g ↦ laurentMap (algebraMap K E) 0) = 0 := by ext i; simp
      rw [h0]; exact (twistedChainAlg hE O hup huq he u₀ g).zero_mem
    let k : ℕ := (-c.order).toNat
    let cPS : PowerSeries K := PowerSeries.mk fun n ↦ c.coeff ((n : ℤ) - (k : ℤ))
    refine ⟨k, algebraMap (PowerSeries K) (Fin g → PowerSeries E) cPS,
      Subalgebra.algebraMap_mem _ cPS, fun i ↦ ?_⟩
    change laurentMap (algebraMap K E) c =
      HahnSeries.single (-(k : ℤ)) (1 : E) *
        HahnSeries.ofPowerSeries ℤ E (PowerSeries.map (algebraMap K E) cPS)
    ext n
    rw [laurentMap_coeff, HahnSeries.coeff_single_mul, one_mul]
    have hshift : n - -(k : ℤ) = n + (k : ℤ) := by ring
    by_cases hnn : 0 ≤ n + (k : ℤ)
    · have hcast : ((n + (k : ℤ)).toNat : ℤ) = n + (k : ℤ) := Int.toNat_of_nonneg hnn
      have hidx : n - -(k : ℤ) = ((n + (k : ℤ)).toNat : ℤ) := by rw [hshift, hcast]
      rw [hidx, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
      simp only [cPS, PowerSeries.coeff_mk, hcast, add_sub_cancel_right]
    · have hlt : n - -(k : ℤ) < 0 := by omega
      rw [ofPowerSeries_coeff_of_neg _ hlt,
        HahnSeries.coeff_eq_zero_of_lt_order (by omega : n < c.order), map_zero]⟩
  map_one' := by apply Subtype.ext; ext i; simp
  map_mul' _ _ := by apply Subtype.ext; ext i; simp
  map_zero' := by apply Subtype.ext; ext i; simp
  map_add' _ _ := by apply Subtype.ext; ext i; simp

/-- `Algebra (LaurentSeries K) (twistedChainAlg e u₀ g)` instance. -/
noncomputable instance instAlgebraTwistedChainAlg {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (g : ℕ) : Algebra (LaurentSeries K) (twistedChainAlg hE O hup huq he u₀ g) :=
  (twistedChainAlgScalarHom hE O hup huq he u₀ g).toAlgebra

/-- Component-zero propagation for `twistedChainAlg e u₀ g`. -/
theorem twistedChainAlg_eq_zero_of_component_eq_zero {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} {f : Fin g → LaurentSeries E} (hf : f ∈ twistedChainAlg hE O hup huq he u₀ g)
    {i₀ : Fin g} (hi₀ : f i₀ = 0) : f = 0 := by
  obtain ⟨k, s, hs, hfeq⟩ := hf
  have hsi₀ : s i₀ = 0 := by
    have hmul : HahnSeries.single (-(k : ℤ)) (1 : E) * HahnSeries.ofPowerSeries ℤ E (s i₀) = 0 :=
      (hfeq i₀).symm.trans hi₀
    have hne : HahnSeries.single (-(k : ℤ)) (1 : E) ≠ 0 := by
      intro h0
      have := congrArg (fun x : LaurentSeries E ↦ x.coeff (-(k : ℤ))) h0
      simp [HahnSeries.coeff_single_same] at this
    exact IsFractionRing.injective (PowerSeries E) (LaurentSeries E)
      (((mul_eq_zero.mp hmul).resolve_left hne).trans (map_zero _).symm)
  have hs0 := twistedChainRing_eq_zero_of_component_eq_zero hE O hup huq he u₀ hs hsi₀
  ext i; rw [hfeq i, hs0, Pi.zero_apply, map_zero, mul_zero]; rfl

/-- `twistedChainAlg e u₀ g` is an integral domain whenever `NeZero g`. -/
instance instIsDomainTwistedChainAlg {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] : IsDomain (twistedChainAlg hE O hup huq he u₀ g) := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have _ : Nontrivial (twistedChainAlg hE O hup huq he u₀ g) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) ⟨0, hg⟩)⟩⟩
  have _ : NoZeroDivisors (twistedChainAlg hE O hup huq he u₀ g) := ⟨fun {a b} hab ↦ by
    have h0 : a.1 ⟨0, hg⟩ * b.1 ⟨0, hg⟩ = 0 := congrFun (congrArg Subtype.val hab) ⟨0, hg⟩
    rcases mul_eq_zero.mp h0 with ha0 | hb0
    · exact Or.inl (Subtype.ext (twistedChainAlg_eq_zero_of_component_eq_zero
        hE O hup huq he u₀ a.2 ha0))
    · exact Or.inr (Subtype.ext (twistedChainAlg_eq_zero_of_component_eq_zero
        hE O hup huq he u₀ b.2 hb0))⟩
  exact NoZeroDivisors.to_isDomain _

/-- Canonical inclusion `twistedChainRing e u₀ g →+* twistedChainAlg e u₀ g`. -/
noncomputable def twistedChainRingToAlg {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (g : ℕ) :
    twistedChainRing hE O hup huq he u₀ g →+* twistedChainAlg hE O hup huq he u₀ g where
  toFun s := ⟨ofPowerSeriesPi g s.1, ⟨0, s.1, s.2, fun i ↦ by
    simp only [ofPowerSeriesPi_apply, Nat.cast_zero, neg_zero]
    change HahnSeries.ofPowerSeries ℤ E (s.1 i) = 1 * HahnSeries.ofPowerSeries ℤ E (s.1 i)
    rw [one_mul]⟩⟩
  map_one' := by apply Subtype.ext; ext i; simp
  map_mul' _ _ := by apply Subtype.ext; ext i; simp
  map_zero' := by apply Subtype.ext; ext i; simp
  map_add' _ _ := by apply Subtype.ext; ext i; simp

/-- Evaluation of `twistedChainRingToAlg` on component `i`. -/
@[simp]
theorem twistedChainRingToAlg_val_apply {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (g : ℕ)
    (s : twistedChainRing hE O hup huq he u₀ g) (i : Fin g) :
    (twistedChainRingToAlg hE O hup huq he u₀ g s).1 i = HahnSeries.ofPowerSeries ℤ E (s.1 i) :=
  rfl

/-- The function field `twistedChainField e u₀ g := FractionRing (twistedChainAlg e u₀ g)` over
`LaurentSeries K`. -/
def twistedChainField {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (g : ℕ) : Type u :=
  FractionRing (twistedChainAlg hE O hup huq he u₀ g)

/-- `Field` instance on `twistedChainField`. -/
noncomputable instance instFieldTwistedChainField {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (g : ℕ) [NeZero g] : Field (twistedChainField hE O hup huq he u₀ g) :=
  inferInstanceAs (Field (FractionRing (twistedChainAlg hE O hup huq he u₀ g)))

/-- `Algebra (twistedChainAlg ...)` instance on `twistedChainField`. -/
noncomputable instance instAlgebraTwistedChainAlgField {e : ℕ} (he : 1 ≤ e)
    (u₀ : (PowerSeries K)ˣ) (g : ℕ) [NeZero g] :
    Algebra (twistedChainAlg hE O hup huq he u₀ g) (twistedChainField hE O hup huq he u₀ g) :=
  inferInstanceAs
    (Algebra (twistedChainAlg hE O hup huq he u₀ g)
      (FractionRing (twistedChainAlg hE O hup huq he u₀ g)))

/-- `IsFractionRing` instance on `twistedChainField`. -/
noncomputable instance instIsFractionRingTwistedChainField {e : ℕ} (he : 1 ≤ e)
    (u₀ : (PowerSeries K)ˣ) (g : ℕ) [NeZero g] :
    IsFractionRing (twistedChainAlg hE O hup huq he u₀ g)
      (twistedChainField hE O hup huq he u₀ g) :=
  inferInstanceAs
    (IsFractionRing (twistedChainAlg hE O hup huq he u₀ g)
      (FractionRing (twistedChainAlg hE O hup huq he u₀ g)))

/-- `Algebra (LaurentSeries K)` instance on `twistedChainField`. -/
noncomputable instance instAlgebraLaurentTwistedChainField {e : ℕ} (he : 1 ≤ e)
    (u₀ : (PowerSeries K)ˣ) (g : ℕ) [NeZero g] :
    Algebra (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g) :=
  inferInstanceAs (Algebra (LaurentSeries K) (FractionRing (twistedChainAlg hE O hup huq he u₀ g)))

/-- Scalar tower `LaurentSeries K → twistedChainAlg → twistedChainField`. -/
instance instIsScalarTowerTwistedChainField {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (g : ℕ) [NeZero g] :
    IsScalarTower (LaurentSeries K) (twistedChainAlg hE O hup huq he u₀ g)
      (twistedChainField hE O hup huq he u₀ g) :=
  inferInstanceAs
    (IsScalarTower (LaurentSeries K) (twistedChainAlg hE O hup huq he u₀ g)
      (FractionRing (twistedChainAlg hE O hup huq he u₀ g)))

/-- Component evaluation `twistedChainEval i : twistedChainField e u₀ g →+* LaurentSeries E`. -/
noncomputable def twistedChainEval {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ} [NeZero g]
    (i : Fin g) : twistedChainField hE O hup huq he u₀ g →+* LaurentSeries E :=
  IsFractionRing.lift
    (g := (Pi.evalRingHom _ i).comp (twistedChainAlg hE O hup huq he u₀ g).subtype)
    fun a b hab ↦ by
      have hsub : (a - b).1 i = 0 := sub_eq_zero.mpr hab
      exact sub_eq_zero.mp
        (Subtype.ext (twistedChainAlg_eq_zero_of_component_eq_zero hE O hup huq he u₀ (a - b).2
          hsub))

/-- `twistedChainEval` on `algebraMap (twistedChainAlg ...)`. -/
@[simp]
theorem twistedChainEval_algebraMap {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] (i : Fin g) (a : twistedChainAlg hE O hup huq he u₀ g) :
    twistedChainEval hE O hup huq he u₀ i
        (algebraMap (twistedChainAlg hE O hup huq he u₀ g) _ a) = a.1 i :=
  IsFractionRing.lift_algebraMap _ a

/-- `twistedChainEval` on `LaurentSeries K`-scalars. -/
theorem twistedChainEval_scalar {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] (i : Fin g) (c : LaurentSeries K) :
    twistedChainEval hE O hup huq he u₀ i (algebraMap (LaurentSeries K) _ c) =
      laurentMap (algebraMap K E) c := by
  rw [IsScalarTower.algebraMap_apply (LaurentSeries K) (twistedChainAlg hE O hup huq he u₀ g)
    (twistedChainField hE O hup huq he u₀ g), twistedChainEval_algebraMap]
  rfl

/-- Exact constant field: `LaurentSeries K` is integrally closed in `twistedChainField e u₀ g`. -/
theorem isIntegrallyClosedIn_twistedChainField {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] :
    IsIntegrallyClosedIn (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g) := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  rw [isIntegrallyClosedIn_iff]
  refine ⟨RingHom.injective _, fun {x} hx ↦ ?_⟩
  obtain ⟨P, hPmonic, hPeval⟩ := hx
  let i0 : Fin g := ⟨0, hg⟩
  have hP0 : Polynomial.aeval (twistedChainEval hE O hup huq he u₀ i0 x)
      (P.map (laurentMap (algebraMap K E))) = 0 := by
    have hmap := congrArg (twistedChainEval hE O hup huq he u₀ i0) hPeval
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at hmap
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.natDegree_map_eq_of_injective (laurentMap_injective (algebraMap K E).injective),
      ← hmap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [map_mul, map_pow, twistedChainEval_scalar, Polynomial.coeff_map]
  obtain ⟨c, hc⟩ := mem_range_laurentMap_of_isIntegral ⟨P, hPmonic, hP0⟩
  refine ⟨c, (twistedChainEval hE O hup huq he u₀ i0).injective ?_⟩
  rw [twistedChainEval_scalar, hc]

/-- Pullback ring homomorphism `chainAlg 1 g →+* twistedChainAlg e u₀ g` induced by componentwise
`laurentSubst he u₀`. -/
noncomputable def chainAlgBaseChange {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (g : ℕ) :
    chainAlg hE O hup huq le_rfl g →+* twistedChainAlg hE O hup huq he u₀ g where
  toFun f := ⟨fun i ↦ laurentSubst he u₀ (f.1 i), by
    obtain ⟨k, s, hs, hfeq⟩ := f.2
    let uInvK : PowerSeries K := ((u₀⁻¹ ^ k : (PowerSeries K)ˣ) : PowerSeries K)
    let s' : Fin g → PowerSeries E := uInvK • fun i ↦ substUnitPow he u₀ (s i)
    have hs' : s' ∈ twistedChainRing hE O hup huq he u₀ g := by
      obtain ⟨m, hm⟩ := hs
      exact ⟨m, Submodule.smul_mem _ uInvK
        (pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hm)⟩
    refine ⟨e * k, s', hs', fun i ↦ ?_⟩
    dsimp only
    rw [hfeq i, map_mul, laurentSubst_ofPowerSeries]
    have hsing_neg : laurentSubst he u₀ (HahnSeries.single (-(k : ℤ)) (1 : E)) =
        HahnSeries.single (-((e * k : ℕ) : ℤ)) (1 : E) *
          HahnSeries.ofPowerSeries ℤ E (PowerSeries.map (algebraMap K E) uInvK) := by
      have hmul1 : HahnSeries.single (-(k : ℤ)) (1 : E) *
          (HahnSeries.single (1 : ℤ) (1 : E)) ^ k = 1 := by
        rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one,
          HahnSeries.single_mul_single, one_mul, neg_add_cancel]; rfl
      have hunit_ne : (HahnSeries.ofPowerSeries ℤ E
          (PowerSeries.map (algebraMap K E) (u₀.1 * PowerSeries.X ^ e))) ^ k ≠ 0 := by
        refine pow_ne_zero k fun h0 ↦ ?_
        have h1 := IsFractionRing.injective (PowerSeries E) (LaurentSeries E)
          (h0.trans (map_zero _).symm)
        have h2 := congrArg (PowerSeries.coeff e) h1
        rw [PowerSeries.coeff_map, PowerSeries.coeff_mul_X_pow'] at h2
        simp only [le_rfl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
          map_zero] at h2
        exact (PowerSeries.isUnit_iff_constantCoeff.mp u₀.isUnit).ne_zero
          ((algebraMap K E).injective (h2.trans (map_zero _).symm))
      apply mul_right_cancel₀ hunit_ne
      rw [← laurentSubst_single_one he u₀, ← map_pow, ← map_mul, hmul1, map_one,
        map_pow, laurentSubst_single_one, ← map_pow, ← map_pow, mul_pow, ← pow_mul, mul_comm e k,
        map_mul, map_pow, map_pow, PowerSeries.map_X, map_mul, HahnSeries.ofPowerSeries_X_pow]
      have hu_mul : PowerSeries.map (algebraMap K E) uInvK *
          PowerSeries.map (algebraMap K E) (u₀.1 ^ k) = 1 := by
        rw [← map_mul]
        have : uInvK * u₀.1 ^ k = 1 := by
          simp only [uInvK, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow,
            inv_mul_cancel, one_pow, Units.val_one]
        rw [this, map_one]
      calc (1 : LaurentSeries E)
          = HahnSeries.single (-((e * k : ℕ) : ℤ)) (1 : E) *
              HahnSeries.single (((k * e : ℕ) : ℤ)) (1 : E) := by
            rw [HahnSeries.single_mul_single, one_mul, mul_comm k e, neg_add_cancel]; rfl
        _ = HahnSeries.single (-((e * k : ℕ) : ℤ)) (1 : E) *
              (HahnSeries.ofPowerSeries ℤ E
                (PowerSeries.map (algebraMap K E) uInvK *
                  PowerSeries.map (algebraMap K E) (u₀.1 ^ k)) *
                HahnSeries.single (((k * e : ℕ) : ℤ)) (1 : E)) := by
            rw [hu_mul, map_one (HahnSeries.ofPowerSeries ℤ E), one_mul]
        _ = _ := by
            rw [map_mul, map_pow (PowerSeries.map (algebraMap K E)), mul_comm k e]; ring
    rw [hsing_neg, mul_assoc, ← map_mul]
    rfl⟩
  map_one' := Subtype.ext <| funext fun _ ↦ map_one (laurentSubst (R := E) he u₀)
  map_mul' a b := Subtype.ext <| funext fun i ↦
    map_mul (laurentSubst (R := E) he u₀) (a.1 i) (b.1 i)
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero (laurentSubst (R := E) he u₀)
  map_add' a b := Subtype.ext <| funext fun i ↦
    map_add (laurentSubst (R := E) he u₀) (a.1 i) (b.1 i)

/-- Field base-change embedding `chainField 1 g →+* twistedChainField e u₀ g` over
`laurentSubst he u₀ : K⸨π⸩ →+* K⸨T⸩`. -/
noncomputable def chainFieldBaseChange {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] :
    chainField hE O hup huq le_rfl g →+* twistedChainField hE O hup huq he u₀ g :=
  IsFractionRing.lift
    (g := (algebraMap (twistedChainAlg hE O hup huq he u₀ g) _).comp
      (chainAlgBaseChange hE O hup huq he u₀ g))
    ((IsFractionRing.injective (twistedChainAlg hE O hup huq he u₀ g) _).comp fun _ _ hab ↦
      Subtype.ext <| funext fun i ↦
        (laurentSubst (R := E) he u₀).injective (congrFun (congrArg Subtype.val hab) i))

/-- `chainFieldBaseChange` intertwines `chainEval i` with `twistedChainEval i` via
`laurentSubst he u₀`. -/
theorem twistedChainEval_chainFieldBaseChange {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] (i : Fin g) (z : chainField hE O hup huq le_rfl g) :
    twistedChainEval hE O hup huq he u₀ i (chainFieldBaseChange hE O hup huq he u₀ z) =
      laurentSubst he u₀ (chainEval hE O hup huq le_rfl i z) := by
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (chainAlg hE O hup huq le_rfl g)) z
  have hb0 : (b : chainAlg hE O hup huq le_rfl g) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hb_ne : laurentSubst he u₀ (chainEval hE O hup huq le_rfl i
      (algebraMap _ _ (b : chainAlg hE O hup huq le_rfl g))) ≠ 0 := by
    intro h0
    have h1 := (laurentSubst (R := E) he u₀).injective (h0.trans (map_zero _).symm)
    have h2 := (chainEval hE O hup huq le_rfl i).injective (h1.trans (map_zero _).symm)
    exact hb0 (IsFractionRing.injective (chainAlg hE O hup huq le_rfl g) _
      (h2.trans (map_zero _).symm))
  apply mul_right_cancel₀ hb_ne
  have hcomm_alg : ∀ t : chainAlg hE O hup huq le_rfl g,
      twistedChainEval hE O hup huq he u₀ i
        (chainFieldBaseChange hE O hup huq he u₀ (algebraMap _ _ t)) =
      laurentSubst he u₀ (chainEval hE O hup huq le_rfl i (algebraMap _ _ t)) := fun t ↦ by
    rw [chainFieldBaseChange, IsFractionRing.lift_algebraMap, RingHom.comp_apply,
      twistedChainEval_algebraMap, chainEval_algebraMap]; rfl
  let bF : chainField hE O hup huq le_rfl g :=
    algebraMap (chainAlg hE O hup huq le_rfl g) _ (b : chainAlg hE O hup huq le_rfl g)
  have hLHS :
      twistedChainEval hE O hup huq he u₀ i (chainFieldBaseChange hE O hup huq he u₀ z) *
        laurentSubst he u₀ (chainEval hE O hup huq le_rfl i bF) =
      twistedChainEval hE O hup huq he u₀ i
        (chainFieldBaseChange hE O hup huq he u₀ (z * bF)) := by
    rw [← hcomm_alg (b : chainAlg hE O hup huq le_rfl g), ← map_mul, ← map_mul]
  have hRHS :
      laurentSubst he u₀ (chainEval hE O hup huq le_rfl i z) *
        laurentSubst he u₀ (chainEval hE O hup huq le_rfl i bF) =
      laurentSubst he u₀ (chainEval hE O hup huq le_rfl i (z * bF)) := by
    rw [← map_mul, ← map_mul]
  change twistedChainEval hE O hup huq he u₀ i (chainFieldBaseChange hE O hup huq he u₀ z) *
      laurentSubst he u₀ (chainEval hE O hup huq le_rfl i bF) =
    laurentSubst he u₀ (chainEval hE O hup huq le_rfl i z) *
      laurentSubst he u₀ (chainEval hE O hup huq le_rfl i bF)
  rw [hLHS, hRHS, hz, hcomm_alg a]

/-- `chainFieldBaseChange` restricts to `laurentSubst he u₀` on `LaurentSeries K`-scalars. -/
theorem chainFieldBaseChange_scalar {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] (c : LaurentSeries K) :
    chainFieldBaseChange hE O hup huq he u₀ (g := g)
        (algebraMap (LaurentSeries K) (chainField hE O hup huq le_rfl g) c) =
      algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g)
        (laurentSubst he u₀ c) := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
  rw [twistedChainEval_chainFieldBaseChange, chainEval_scalar, twistedChainEval_scalar]
  exact (laurentMap_laurentSubst (Algebra.ofId K E) he u₀ c).symm

/-- The `LaurentSeries K`-subspace of `twistedChainField e u₀ g` spanned by
`twistedChainSectionSpace e u₀ g m`. -/
noncomputable def twistedChainSectionSubspace {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] (m : ℕ) :
    Submodule (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g) :=
  Submodule.span (LaurentSeries K)
    { z | ∃ s : Fin g → PowerSeries E,
        ∃ hs : s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m,
        z = algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
          (twistedChainRingToAlg hE O hup huq he u₀ g ⟨s, ⟨m, hs⟩⟩) }

/-- Every `twistedChainSectionSubspace m` (`m ≥ 1`) is spanned over `L'` by the image of a
lifted basis from `chainSectionSpace 1 g m` and has `finrank = d₀ * m * g + 1 - g`. -/
theorem finrank_twistedChainSectionSubspace (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g m : ℕ} [NeZero g] (hm : 1 ≤ m) :
    Module.finrank (LaurentSeries K) (twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m) =
      ellipticPoleDegree K * m * g + 1 - g ∧
    twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m =
      Submodule.span (LaurentSeries K)
        (chainFieldBaseChange hE O hup huq he u₀ ''
          (chainSectionSubspace hE O hup huq le_rfl (g := g) m : Set _)) := by
  classical
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hfin_spec : FiniteDimensional K (chainSpecialSpace hE O hup huq g m) := by
    let D : Divisor K E :=
      ((ellipticPoleDegree K * m : ℕ) : ℤ) • WeilDivisor.ofPoint O
    have : FiniteDimensional K (riemannRochSpace D) := finiteDimensional_riemannRochSpace hE D
    let ι : chainSpecialSpace hE O hup huq g m →ₗ[K] (Fin g → riemannRochSpace D) :=
      { toFun := fun s i ↦ ⟨s.1 i, s.2.1 i⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.of_injective ι fun a b hab ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun hab i))
  let N : ℕ := Module.finrank K (chainSpecialSpace hE O hup huq g m)
  have hN : N = ellipticPoleDegree K * m * g + 1 - g :=
    finrank_chainSpecialSpace hE O hup huq hgE hOp hOq hpq hg hm
  let b : Module.Basis (Fin N) K (chainSpecialSpace hE O hup huq g m) :=
    Module.finBasis K (chainSpecialSpace hE O hup huq g m)
  let liftB₁ : ∀ j : Fin N, { s : Fin g → PowerSeries E //
      s ∈ chainSectionSpace hE O hup huq le_rfl g m ∧
      ∀ i : Fin g, PowerSeries.constantCoeff (s i) = (b j).1 i } := fun j ↦
    let h := exists_chainSection_lift hE O hup huq hgE hOp hOq hpq le_rfl hm (b j).2
    ⟨Classical.choose h, Classical.choose_spec h⟩
  let B : Fin N → Fin g → PowerSeries E := fun j i ↦ substUnitPow he u₀ ((liftB₁ j).1 i)
  have hB_mem : ∀ j : Fin N, B j ∈ twistedChainSectionSpace hE O hup huq he u₀ g m := fun j ↦
    pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ (liftB₁ j).2.1
  have hB_const : ∀ (j : Fin N) (i : Fin g), PowerSeries.constantCoeff (B j i) = (b j).1 i :=
    fun j i ↦ by rw [constantCoeff_substUnitPow, (liftB₁ j).2.2 i]
  let imgB : Fin N → twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m := fun j ↦
    ⟨algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
        (twistedChainRingToAlg hE O hup huq he u₀ g ⟨B j, ⟨m, hB_mem j⟩⟩),
      Submodule.subset_span ⟨B j, hB_mem j, rfl⟩⟩
  have himgB_eq : ∀ j : Fin N, (imgB j).1 = chainFieldBaseChange hE O hup huq he u₀
      (algebraMap (chainAlg hE O hup huq le_rfl g) _
        (chainRingToAlg hE O hup huq le_rfl g ⟨(liftB₁ j).1, ⟨m, (liftB₁ j).2.1⟩⟩)) := fun j ↦ by
    apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
    rw [twistedChainEval_chainFieldBaseChange, chainEval_algebraMap, chainRingToAlg_val_apply,
      laurentSubst_ofPowerSeries, twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply]
  have hspan_B : Submodule.span (LaurentSeries K) (Set.range imgB) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨z, hz⟩ _
    suffices hsub : twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m ≤
        Submodule.map (twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m).subtype
          (Submodule.span (LaurentSeries K) (Set.range imgB)) by
      obtain ⟨y, hy, hyeq⟩ := hsub hz
      have hy' : y = ⟨z, hz⟩ := Subtype.ext hyeq
      rwa [← hy']
    refine Submodule.span_le.mpr ?_
    rintro z ⟨s, hs, rfl⟩
    obtain ⟨c, hc, _⟩ :=
      existsUnique_coords_of_basis_lift_twisted hE O hup huq he u₀ b hB_mem hB_const hs
    refine ⟨∑ j : Fin N, HahnSeries.ofPowerSeries ℤ K (c j) • imgB j,
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
    apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
    rw [Submodule.coe_subtype, Submodule.coe_sum, map_sum, twistedChainEval_algebraMap,
      twistedChainRingToAlg_val_apply]
    change ∑ j : Fin N, twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩
        (HahnSeries.ofPowerSeries ℤ K (c j) • (imgB j).1) =
      HahnSeries.ofPowerSeries ℤ E (s ⟨0, hg⟩)
    rw [congrFun hc ⟨0, hg⟩, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, twistedChainEval_scalar, twistedChainEval_algebraMap,
      twistedChainRingToAlg_val_apply, laurentMap_ofPowerSeries, ← map_mul]
    rfl
  have hli : LinearIndependent (LaurentSeries K) imgB := by
    rw [Fintype.linearIndependent_iff]; intro a ha; by_contra hne; push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    let S : Finset (Fin N) := Finset.univ.filter fun j ↦ a j ≠ 0
    have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    obtain ⟨j₁, hj₁S, hj₁min⟩ := S.exists_min_image (fun j ↦ (a j).order) hS
    let M : ℤ := (a j₁).order
    let c : Fin N → PowerSeries K := fun j ↦ PowerSeries.mk fun n ↦ (a j).coeff (M + (n : ℤ))
    have hc_sum : ∑ j : Fin N, c j • B j = 0 := by
      apply ofPowerSeriesPi_injective g; ext i n
      have hev := congrArg (twistedChainEval hE O hup huq he u₀ i) (congrArg Subtype.val ha)
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, map_sum, map_zero] at hev
      have hcoeff := congrArg (fun f : LaurentSeries E ↦ f.coeff (M + (n : ℤ))) hev
      rw [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeff
      rw [ofPowerSeriesPi_apply, map_zero, Pi.zero_apply, HahnSeries.coeff_zero]
      cases n with
      | negSucc m => exact ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero m)
      | ofNat m =>
        change (HahnSeries.ofPowerSeries ℤ E ((∑ j, c j • B j) i)).coeff (m : ℤ) = 0
        rw [HahnSeries.ofPowerSeries_apply_coeff, Finset.sum_apply, map_sum]
        have hcoeff' : ∑ j : Fin N,
            (twistedChainEval hE O hup huq he u₀ i (a j • (imgB j).1)).coeff (M + (m : ℤ)) = 0 :=
          by simpa using hcoeff
        rw [← hcoeff']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsmul : twistedChainEval hE O hup huq he u₀ i (a j • (imgB j).1) =
            laurentMap (algebraMap K E) (a j) * HahnSeries.ofPowerSeries ℤ E (B j i) := by
          rw [Algebra.smul_def, map_mul, twistedChainEval_scalar, twistedChainEval_algebraMap]; rfl
        rw [hsmul]
        by_cases haj : a j = 0
        · have hcj0 : c j = 0 := by ext l; simp [c, haj]
          simp [haj, hcj0]
        · have hMle : M ≤ (a j).order := hj₁min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩)
          have hfact : a j = HahnSeries.single M 1 * HahnSeries.ofPowerSeries ℤ K (c j) := by
            ext l; rw [HahnSeries.coeff_single_mul, one_mul]
            by_cases hge : M ≤ l
            · have hcast : ((l - M).toNat : ℤ) = l - M := Int.toNat_of_nonneg (by omega)
              rw [← hcast, HahnSeries.ofPowerSeries_apply_coeff]
              simp only [c, PowerSeries.coeff_mk, hcast, add_sub_cancel]
            · rw [ofPowerSeries_coeff_of_neg _ (by omega)]
              exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
          rw [hfact, map_mul, laurentMap_single, map_one, laurentMap_ofPowerSeries, mul_assoc,
            ← map_mul, HahnSeries.coeff_single_mul, one_mul, show M + (m : ℤ) - M = (m : ℤ) by ring,
            HahnSeries.ofPowerSeries_apply_coeff]; rfl
    have hzero_eq : (0 : Fin g → PowerSeries E) =
        ∑ j : Fin N, (0 : Fin N → PowerSeries K) j • B j := by
      simp
    have huniq := (existsUnique_coords_of_basis_lift_twisted hE O hup huq he u₀ b hB_mem hB_const
      (Submodule.zero_mem _)).unique hc_sum.symm hzero_eq
    have hc0 : PowerSeries.coeff 0 (c j₁) = 0 := by
      have := congrFun huniq j₁; simp [this]
    simp only [c, PowerSeries.coeff_mk, Nat.cast_zero, add_zero] at hc0
    exact HahnSeries.leadingCoeff_ne_zero.mpr (Finset.mem_filter.mp hj₁S).2
      (by rwa [HahnSeries.leadingCoeff_eq])
  let B_L : Module.Basis (Fin N) (LaurentSeries K)
      (twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m) :=
    Module.Basis.mk hli (le_of_eq hspan_B.symm)
  refine ⟨by rw [Module.finrank_eq_card_basis B_L, Fintype.card_fin, hN], le_antisymm ?_ ?_⟩
  · intro z hz
    have hmem : (⟨z, hz⟩ : twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m) ∈
        Submodule.span (LaurentSeries K) (Set.range imgB) := by rw [hspan_B]; trivial
    have hmap := Submodule.apply_mem_span_image_of_mem_span
      (twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m).subtype hmem
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨(liftB₁ j).1, (liftB₁ j).2.1, rfl⟩, (himgB_eq j).symm⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨s, hs, rfl⟩ := hw
      have heq : chainFieldBaseChange hE O hup huq he u₀
          (algebraMap (chainAlg hE O hup huq le_rfl g) (chainField hE O hup huq le_rfl g)
            (chainRingToAlg hE O hup huq le_rfl g ⟨s, ⟨m, hs⟩⟩)) =
          algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
            (twistedChainRingToAlg hE O hup huq he u₀ g
              ⟨fun i ↦ substUnitPow he u₀ (s i),
                ⟨m, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hs⟩⟩) := by
        apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
        rw [twistedChainEval_chainFieldBaseChange, chainEval_algebraMap, chainRingToAlg_val_apply,
          laurentSubst_ofPowerSeries, twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply]
      rw [heq]
      exact Submodule.subset_span ⟨_, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hs,
        rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha =>
      rw [Algebra.smul_def, map_mul, chainFieldBaseChange_scalar, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ha

/-- `twistedChainField e u₀ g` is an algebraic function field over `LaurentSeries K`, with
separating-candidate `xF' = chainFieldBaseChange xF₁` of degree `≤ [F₁ : L⟮xF₁⟯]`. -/
theorem isFunctionField_twistedChainField (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ} [NeZero g]
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace
      (((ellipticPoleDegree K : ℕ) : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain₁ : Fin g → PowerSeries E}
    (hx_mem₁ : xChain₁ ∈ chainSectionSpace hE O hup huq le_rfl g 1)
    (hx_const₁ : ∀ i : Fin g, PowerSeries.constantCoeff (xChain₁ i) = fE) :
    let xChain' : Fin g → PowerSeries E := fun i ↦ substUnitPow he u₀ (xChain₁ i)
    let xF' : twistedChainField hE O hup huq he u₀ g :=
      algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
        (twistedChainRingToAlg hE O hup huq he u₀ g
          ⟨xChain', ⟨1, pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁⟩⟩)
    Transcendental (LaurentSeries K) xF' ∧
      FiniteDimensional (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g) ∧
      IsFunctionField (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g) := by
  classical
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let xChain' : Fin g → PowerSeries E := fun i ↦ substUnitPow he u₀ (xChain₁ i)
  have hx_mem' : xChain' ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1 :=
    pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem₁
  let xF₁ : chainField hE O hup huq le_rfl g :=
    algebraMap (chainAlg hE O hup huq le_rfl g) _
      (chainRingToAlg hE O hup huq le_rfl g ⟨xChain₁, ⟨1, hx_mem₁⟩⟩)
  let xF' : twistedChainField hE O hup huq he u₀ g :=
    algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
      (twistedChainRingToAlg hE O hup huq he u₀ g ⟨xChain', ⟨1, hx_mem'⟩⟩)
  have hxF_eq : chainFieldBaseChange hE O hup huq he u₀ xF₁ = xF' := by
    apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
    rw [twistedChainEval_chainFieldBaseChange, chainEval_algebraMap, chainRingToAlg_val_apply,
      laurentSubst_ofPowerSeries, twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply]
  have htr : Transcendental (LaurentSeries K) xF' := by
    intro halg
    obtain ⟨P, hP0, hPeval⟩ := halg
    let i0 : Fin g := ⟨0, hg⟩
    let S : Finset ℕ := P.support
    have hS : S.Nonempty := Polynomial.support_nonempty.mpr hP0
    obtain ⟨j₀, hj₀S, hj₀min⟩ := S.exists_min_image (fun j ↦ (P.coeff j).order) hS
    let M : ℤ := (P.coeff j₀).order
    let Q : Polynomial K := ∑ j ∈ S.filter (fun j ↦ (P.coeff j).order = M),
      Polynomial.C (P.coeff j).leadingCoeff * Polynomial.X ^ j
    have hQne : Q ≠ 0 := by
      intro hQ0
      have hj₀mem : j₀ ∈ S.filter (fun j ↦ (P.coeff j).order = M) :=
        Finset.mem_filter.mpr ⟨hj₀S, rfl⟩
      have hcj₀ : Q.coeff j₀ = (P.coeff j₀).leadingCoeff := by
        change (Polynomial.lcoeff K j₀) Q = _
        rw [map_sum, Finset.sum_eq_single j₀]
        · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro b _ hbj
          simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Ne.symm hbj]
        · intro hnot; exact absurd hj₀mem hnot
      rw [hQ0, Polynomial.coeff_zero] at hcj₀
      exact HahnSeries.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj₀S) hcj₀.symm
    have hQeval : Polynomial.aeval fE Q = 0 := by
      have hmap := congrArg (twistedChainEval hE O hup huq he u₀ i0) hPeval
      rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum] at hmap
      have hcoeffM := congrArg (fun f : LaurentSeries E ↦ f.coeff M) hmap
      rw [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeffM
      have hconst' : PowerSeries.constantCoeff (xChain' i0) = fE := by
        rw [constantCoeff_substUnitPow, hx_const₁ i0]
      have hfE0 : fE ≠ 0 := by
        intro h; rw [h, Place.ord_zero] at hfE_ord
        have := four_le_ellipticPoleDegree K; omega
      have hsumS : ∑ j ∈ S,
          (laurentMap (algebraMap K E) (P.coeff j) *
            HahnSeries.ofPowerSeries ℤ E (xChain' i0) ^ j).coeff M = 0 := by
        rw [← hcoeffM]
        have htm : ∀ j ∈ Finset.range (P.natDegree + 1),
            (twistedChainEval hE O hup huq he u₀ i0
              (algebraMap (LaurentSeries K) _ (P.coeff j) * xF' ^ j)).coeff M =
              (laurentMap (algebraMap K E) (P.coeff j) *
                HahnSeries.ofPowerSeries ℤ E (xChain' i0) ^ j).coeff M := fun j _ ↦ by
          rw [map_mul, map_pow, twistedChainEval_scalar, twistedChainEval_algebraMap]; rfl
        rw [Finset.sum_congr rfl htm]
        refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))) fun j _ hnot ↦ ?_
        simp [Polynomial.notMem_support_iff.mp hnot]
      have hterm : ∀ j ∈ S,
          (laurentMap (algebraMap K E) (P.coeff j) *
            HahnSeries.ofPowerSeries ℤ E (xChain' i0) ^ j).coeff M =
            if (P.coeff j).order = M then
              algebraMap K E (P.coeff j).leadingCoeff * fE ^ j
            else 0 := by
        intro j hj
        have hPj : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
        have hMle : M ≤ (P.coeff j).order := hj₀min j hj
        have hpow_ne : HahnSeries.ofPowerSeries ℤ E (xChain' i0) ^ j ≠ 0 := by
          rw [← map_pow]; intro h0
          have hc0 := congrArg (fun f : LaurentSeries E ↦ f.coeff ((0 : ℕ) : ℤ)) h0
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
            map_pow, hconst', HahnSeries.coeff_zero] at hc0
          exact pow_ne_zero j hfE0 hc0
        have hpow_ord : (HahnSeries.ofPowerSeries ℤ E (xChain' i0) ^ j).order = 0 := by
          rw [← map_pow]; apply le_antisymm
          · refine HahnSeries.order_le_of_coeff_ne_zero (g := ((0 : ℕ) : ℤ)) ?_
            rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
              map_pow, hconst']; exact pow_ne_zero j hfE0
          · by_contra hlt; push Not at hlt
            exact HahnSeries.coeff_order_eq_zero.not.mpr (by simpa [map_pow] using hpow_ne)
              (ofPowerSeries_coeff_of_neg _ hlt)
        have hpow_lead : (HahnSeries.ofPowerSeries ℤ E (xChain' i0) ^ j).leadingCoeff = fE ^ j := by
          rw [HahnSeries.leadingCoeff_eq, hpow_ord, ← map_pow]
          change (HahnSeries.ofPowerSeries ℤ E (xChain' i0 ^ j)).coeff ((0 : ℕ) : ℤ) = fE ^ j
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
            map_pow, hconst']
        have hmap_ne : laurentMap (algebraMap K E) (P.coeff j) ≠ 0 := fun h0 ↦
          hPj (laurentMap_injective (algebraMap K E).injective (by rwa [map_zero]))
        have hord_map : (laurentMap (algebraMap K E) (P.coeff j)).order = (P.coeff j).order := by
          apply le_antisymm
          · exact HahnSeries.order_le_of_coeff_ne_zero fun h0 ↦
              HahnSeries.leadingCoeff_ne_zero.mpr hPj (by
                rw [HahnSeries.leadingCoeff_eq]
                exact (algebraMap K E).injective (h0.trans (map_zero _).symm))
          · by_contra hlt; push Not at hlt
            exact HahnSeries.coeff_order_eq_zero.not.mpr hmap_ne
              (by rw [laurentMap_coeff, HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero])
        have hord_prod : (laurentMap (algebraMap K E) (P.coeff j) *
            HahnSeries.ofPowerSeries ℤ E (xChain' i0) ^ j).order = (P.coeff j).order := by
          rw [HahnSeries.order_mul hmap_ne hpow_ne, hord_map, hpow_ord, add_zero]
        by_cases hEq : (P.coeff j).order = M
        · simp only [hEq, ↓reduceIte]
          rw [← hEq, ← hord_prod, ← HahnSeries.leadingCoeff_eq,
            HahnSeries.leadingCoeff_mul, hpow_lead, HahnSeries.leadingCoeff_eq,
            HahnSeries.leadingCoeff_eq, hord_map, laurentMap_coeff]
        · simp only [hEq, ↓reduceIte]
          exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at hsumS
      simpa [Q, map_sum, Polynomial.aeval_C, Polynomial.aeval_X_pow] using hsumS
    have htrE : Transcendental K fE :=
      O.transcendental_of_ord_ne_zero (by rw [hfE_ord]; have := four_le_ellipticPoleDegree K; omega)
    exact htrE ⟨Q, hQne, hQeval⟩
  -- Finite dimensionality over `L'⟮xF'⟯`: push forward an `L⟮xF₁⟯`-basis of `chainField 1 g`.
  have hFF₁ := isFunctionField_chainField hE O hup huq hgE hOp hOq hpq le_rfl
    hfE_mem hfE_ord hfE_p hfE_q hx_mem₁ hx_const₁
  have _ : FiniteDimensional (LaurentSeries K)⟮xF₁⟯ (chainField hE O hup huq le_rfl g) := hFF₁.2.1
  let d : ℕ := Module.finrank (LaurentSeries K)⟮xF₁⟯ (chainField hE O hup huq le_rfl g)
  let B₁ : Module.Basis (Fin d) (LaurentSeries K)⟮xF₁⟯ (chainField hE O hup huq le_rfl g) :=
    Module.finBasis _ _
  let ι := chainFieldBaseChange hE O hup huq he u₀ (g := g)
  have hι_rat : ∀ q : (LaurentSeries K)⟮xF₁⟯, ι q.1 ∈ (LaurentSeries K)⟮xF'⟯ := by
    intro q
    let Tsub : Subfield (chainField hE O hup huq le_rfl g) :=
      ((LaurentSeries K)⟮xF'⟯).toSubfield.comap ι
    have hle : ((LaurentSeries K)⟮xF₁⟯).toSubfield ≤ Tsub := by
      have hadj : ((LaurentSeries K)⟮xF₁⟯).toSubfield =
          Subfield.closure (Set.range (algebraMap (LaurentSeries K) _) ∪ {xF₁}) := by
        rw [IntermediateField.adjoin_toSubfield]
      rw [hadj, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | rfl)
      · change ι (algebraMap (LaurentSeries K) _ c) ∈ (LaurentSeries K)⟮xF'⟯
        rw [chainFieldBaseChange_scalar]
        exact IntermediateField.algebraMap_mem _ _
      · change ι xF₁ ∈ (LaurentSeries K)⟮xF'⟯
        rw [hxF_eq]
        exact IntermediateField.mem_adjoin_simple_self _ _
    exact hle q.2
  let S : Submodule (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g) :=
    Submodule.span (LaurentSeries K)⟮xF'⟯ (Set.range fun j : Fin d ↦ ι (B₁ j))
  have hι_mem_S : ∀ z : chainField hE O hup huq le_rfl g, ι z ∈ S := by
    intro z
    have hrepr := B₁.sum_repr z
    rw [← hrepr, map_sum]
    refine Submodule.sum_mem S fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    let cj : (LaurentSeries K)⟮xF'⟯ := ⟨ι (B₁.repr z j).1, hι_rat (B₁.repr z j)⟩
    change cj • ι (B₁ j) ∈ S
    exact Submodule.smul_mem S cj (Submodule.subset_span ⟨j, rfl⟩)
  have hmul_S : ∀ {a b}, a ∈ S → b ∈ S → a * b ∈ S := by
    intro a b ha hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j₁, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j₂, rfl⟩ := hy
        rw [← map_mul]; exact hι_mem_S _
      | zero => rw [mul_zero]; exact S.zero_mem
      | add _ _ _ _ h1 h2 => rw [mul_add]; exact S.add_mem h1 h2
      | smul r _ _ h1 =>
        rw [mul_smul_comm]; exact S.smul_mem r h1
    | zero => rw [zero_mul]; exact S.zero_mem
    | add _ _ _ _ h1 h2 => rw [add_mul]; exact S.add_mem h1 h2
    | smul r _ _ h1 => rw [smul_mul_assoc]; exact S.smul_mem r h1
  let SA : Subalgebra (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g) :=
    { carrier := S
      mul_mem' := fun ha hb ↦ hmul_S ha hb
      one_mem' := by simpa using hι_mem_S 1
      add_mem' := fun ha hb ↦ S.add_mem ha hb
      zero_mem' := S.zero_mem
      algebraMap_mem' := fun r ↦ by
        have h1 : (1 : twistedChainField hE O hup huq he u₀ g) ∈ S := by
          simpa using hι_mem_S 1
        simpa [Algebra.algebraMap_eq_smul_one] using S.smul_mem r h1 }
  have hSA_fin : FiniteDimensional (LaurentSeries K)⟮xF'⟯ SA :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hSA_inv : ∀ {z : twistedChainField hE O hup huq he u₀ g}, z ∈ SA → z ≠ 0 → z⁻¹ ∈ SA := by
    intro z hz hz0
    have hint : IsIntegral (LaurentSeries K)⟮xF'⟯ (⟨z, hz⟩ : SA) :=
      Algebra.IsIntegral.isIntegral _
    have hint' : IsIntegral (LaurentSeries K)⟮xF'⟯ z := by
      obtain ⟨P, hPm, hPe⟩ := hint
      refine ⟨P, hPm, ?_⟩
      have := congrArg Subtype.val hPe
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using this
    let P := minpoly (LaurentSeries K)⟮xF'⟯ z
    have hP0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint' hz0
    let Q : Polynomial (LaurentSeries K)⟮xF'⟯ := -Polynomial.C (P.coeff 0)⁻¹ * P.divX
    have hQeq : z⁻¹ = Polynomial.aeval z Q := by
      have h1 := congrArg (Polynomial.aeval z) (Polynomial.X_mul_divX_add P).symm
      rw [minpoly.aeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h1
      refine inv_eq_of_mul_eq_one_right ?_
      simp only [Q, map_mul, map_neg, Polynomial.aeval_C]
      have h3 : z * Polynomial.aeval z P.divX = -(algebraMap _ _ (P.coeff 0)) := by
        linear_combination -h1
      calc _ = -(algebraMap _ _ (P.coeff 0)⁻¹) * (z * Polynomial.aeval z P.divX) := by ring
        _ = -(algebraMap _ _ (P.coeff 0)⁻¹) * -(algebraMap _ _ (P.coeff 0)) := by rw [h3]
        _ = algebraMap _ _ ((P.coeff 0)⁻¹ * P.coeff 0) := by rw [neg_mul_neg, map_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hP0, map_one]
    rw [hQeq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    exact SA.sum_mem fun j _ ↦ SA.mul_mem (SA.algebraMap_mem _) (SA.pow_mem hz j)
  have hL_in_SA : ∀ c : LaurentSeries K,
      algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g) c ∈ SA := fun c ↦
    SA.algebraMap_mem ⟨algebraMap (LaurentSeries K) _ c, IntermediateField.algebraMap_mem _ c⟩
  have hAlg_in_SA : ∀ a : twistedChainAlg hE O hup huq he u₀ g,
      algebraMap (twistedChainAlg hE O hup huq he u₀ g) _ a ∈ SA := by
    intro a
    obtain ⟨k, s, ⟨m, hs⟩, hfeq⟩ := a.2
    let m' := max 1 m
    have hs' : s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m' :=
      twistedChainSectionSpace_mono hE O hup huq he u₀ (le_max_right 1 m) hs
    have hsub_span := (finrank_twistedChainSectionSubspace hE O hup huq hgE hOp hOq hpq he u₀
      (g := g) (le_max_left 1 m)).2
    have hs_in_sub : algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
        (twistedChainRingToAlg hE O hup huq he u₀ g ⟨s, ⟨m', hs'⟩⟩) ∈
        twistedChainSectionSubspace hE O hup huq he u₀ (g := g) m' :=
      Submodule.subset_span ⟨s, hs', rfl⟩
    rw [hsub_span] at hs_in_sub
    have hs_in_SA : algebraMap (twistedChainAlg hE O hup huq he u₀ g) _
        (twistedChainRingToAlg hE O hup huq he u₀ g ⟨s, ⟨m', hs'⟩⟩) ∈ SA :=
      Submodule.span_induction (p := fun u _ ↦ u ∈ SA)
        (fun w hw ↦ by obtain ⟨y, _, rfl⟩ := hw; exact hι_mem_S y)
        SA.zero_mem
        (fun _ _ _ _ h1 h2 ↦ SA.add_mem h1 h2)
        (fun c _ _ h1 ↦ by rw [Algebra.smul_def]; exact SA.mul_mem (hL_in_SA c) h1)
        hs_in_sub
    have ha_eq : algebraMap (twistedChainAlg hE O hup huq he u₀ g)
          (twistedChainField hE O hup huq he u₀ g) a =
        algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g)
            (HahnSeries.single (-(k : ℤ)) (1 : K)) *
          algebraMap (twistedChainAlg hE O hup huq he u₀ g)
            (twistedChainField hE O hup huq he u₀ g)
            (twistedChainRingToAlg hE O hup huq he u₀ g ⟨s, ⟨m', hs'⟩⟩) := by
      apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
      rw [map_mul, twistedChainEval_scalar, twistedChainEval_algebraMap,
        twistedChainEval_algebraMap, twistedChainRingToAlg_val_apply, laurentMap_single, map_one]
      exact hfeq ⟨0, hg⟩
    rw [ha_eq]
    exact SA.mul_mem (hL_in_SA _) hs_in_SA
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨⟨a, b⟩, hz⟩ :=
      IsLocalization.surj (nonZeroDivisors (twistedChainAlg hE O hup huq he u₀ g)) z
    have hb_ne : algebraMap (twistedChainAlg hE O hup huq he u₀ g)
        (twistedChainField hE O hup huq he u₀ g)
        (b : twistedChainAlg hE O hup huq he u₀ g) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero b.2
        (IsFractionRing.injective (twistedChainAlg hE O hup huq he u₀ g) _
          (h0.trans (map_zero _).symm))
    have hzeq : z = algebraMap (twistedChainAlg hE O hup huq he u₀ g)
          (twistedChainField hE O hup huq he u₀ g) a *
        (algebraMap (twistedChainAlg hE O hup huq he u₀ g)
          (twistedChainField hE O hup huq he u₀ g)
          (b : twistedChainAlg hE O hup huq he u₀ g))⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hb_ne).mpr hz
    rw [hzeq]
    exact SA.mul_mem (hAlg_in_SA a) (hSA_inv (hAlg_in_SA b) hb_ne)
  have hfin : FiniteDimensional (LaurentSeries K)⟮xF'⟯
      (twistedChainField hE O hup huq he u₀ g) := by
    have : FiniteDimensional (LaurentSeries K)⟮xF'⟯
        (⊤ : Submodule (LaurentSeries K)⟮xF'⟯ (twistedChainField hE O hup huq he u₀ g)) := by
      rw [← hS_top]; exact hSA_fin
    exact Module.Finite.equiv Submodule.topEquiv
  exact ⟨htr, hfin, IsFunctionField.of_finiteDimensional_adjoin htr⟩

end TwistedChainField

end AlgebraicGeometry

