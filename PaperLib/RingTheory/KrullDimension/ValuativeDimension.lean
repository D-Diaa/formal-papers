module

public import PaperLib.RingTheory.KrullDimension.Valuation
public import TauCeti.Algebra.Order.Group.ConvexSubgroup

import PaperLib.RingTheory.Valuation.Composite
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Valuation.LinearIndependent
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Valuative Dimension, Chain Domination, Arnold's Formula, and Transcendence Bounds

This module develops Jaffard's valuative dimension for commutative algebras inside fields and for
integral domains, establishes Krull's valuation chain domination theorem (`dim D ≤ dim_v D`),
proves the relative valuation-rank transcendence inequality across arbitrary field extensions, and
deduces transcendence-degree Krull dimension bounds and Arnold's univariate polynomial valuative
dimension formula:

1. **Valuative dimension (`Ring.valuativeDimIn`, `Ring.valuativeDim`)**:
   * `Ring.valuativeDimIn D K` takes the supremum in `WithBot ℕ∞` of `ringKrullDim W` over all
     valuation subrings `W : ValuationSubring K` containing `(algebraMap D K).range`, and
     `Ring.valuativeDim D := Ring.valuativeDimIn D (FractionRing D)` for an integral domain `D`.
   * Invariance under `D`-algebra equivalences (`Ring.valuativeDimIn_eq_of_algEquiv`), agreement
     with any fraction field (`Ring.valuativeDimIn_eq_valuativeDim`), invariance under ring
     isomorphisms (`RingEquiv.valuativeDim_eq`), vanishing on fields
     (`Ring.valuativeDim_of_isField`, `Ring.valuativeDim_field`), and agreement with
     `ringKrullDim V` on valuation domains (`ValuationRing.valuativeDim_eq_ringKrullDim`).
2. **Convex-subgroup hull extension and Krull's valuation chain domination**:
   * Along a monotone group homomorphism `f : Γ₁ →* Γ₂` between ordered commutative groups, every
     convex subgroup `H : TauCeti.ConvexSubgroup Γ₁` pushes forward to its convex hull
     `TauCeti.ConvexSubgroup.map f hf H : TauCeti.ConvexSubgroup Γ₂`; when `Γ₁` is linearly ordered
     and `StrictMono f`, preimage under `f` recovers `H`, yielding an order embedding
     `TauCeti.ConvexSubgroup Γ₁ ↪o TauCeti.ConvexSubgroup Γ₂` and
     `Order.krullDim (TauCeti.ConvexSubgroup Γ₁) ≤ Order.krullDim (TauCeti.ConvexSubgroup Γ₂)`.
   * **Krull's valuation chain domination**
     (`ValuationSubring.exists_valuationSubring_ltSeries_of_ltSeries`): every strict chain of prime
     ideals in an integral domain `D` is matched in length by a strict chain of prime ideals in some
     valuation subring `W ⊆ K` containing `D` (`IsFractionRing D K`), constructed inductively via
     prime localization, residue-field valuation domination, and composite pullback
     `ValuationSubring.comapResidue`. Consequently `ringKrullDim D ≤ Ring.valuativeDim D`
     (`Ring.ringKrullDim_le_valuativeDim`), while overrings inside a common fraction field satisfy
     `Ring.valuativeDim T ≤ Ring.valuativeDim D` (`Ring.valuativeDim_le_of_isFractionRing`).
3. **Relative valuation-rank transcendence inequality, transcendence bounds, and Arnold's formula**:
   * For any field extension `L / K` and `W : ValuationSubring L`,
     `ringKrullDim W ≤ ringKrullDim (W.comap (algebraMap K L)) + (Algebra.trdeg K L).toENat`
     (`ValuationSubring.ringKrullDim_le_comap_add_trdeg`), proved by splitting steps of any convex
     subgroup chain of `(W.ValueGroup)ˣ` into strict contraction steps in `W ∩ K` and
     equal-contraction steps whose value-group witnesses yield `K`-algebraically independent units
     via `Valuation.linearIndependent_of_map_smul_ne`.
   * Every integral domain `T` over a field `k` with fraction field `M` (without finite-generation
     or Noetherian hypotheses) satisfies `Ring.valuativeDim T ≤ (Algebra.trdeg k M).toENat`
     (`Ring.valuativeDim_le_trdeg`) and `ringKrullDim T ≤ (Algebra.trdeg k M).toENat`
     (`Ring.ringKrullDim_le_trdeg`).
   * **Arnold's polynomial valuative dimension formula** (`Polynomial.valuativeDim_eq`): for every
     integral domain `D`, `Ring.valuativeDim D[X] = Ring.valuativeDim D + 1`, with multivariate
     corollaries (`MvPolynomial.valuativeDim_of_finite`, `Ring.valuativeDim_mvPolynomial_of_field`),
     `Ring.valuativeDim ℤ = 1` (`Ring.valuativeDim_int`), and strict separation
     `ringKrullDim (ValuationRing.seidenbergSubring k) <
     Ring.valuativeDim (ValuationRing.seidenbergSubring k)` on Seidenberg's non-Noetherian domain.

## Main declarations

* `Ring.valuativeDimIn`, `Ring.valuativeDim`, `Ring.valuativeDimIn_eq_of_algEquiv`,
  `Ring.valuativeDimIn_eq_valuativeDim`, `RingEquiv.valuativeDim_eq`,
  `Ring.valuativeDim_of_isField`, `Ring.valuativeDim_field`,
  `ValuationRing.valuativeDim_eq_ringKrullDim`.
* `TauCeti.ConvexSubgroup.map`, `TauCeti.ConvexSubgroup.comap_map_of_strictMono`,
  `TauCeti.ConvexSubgroup.orderEmbeddingOfStrictMono`,
  `TauCeti.ConvexSubgroup.krullDim_le_of_strictMono`,
  `ValuationSubring.exists_valuationSubring_ltSeries_of_ltSeries`,
  `Ring.ringKrullDim_le_valuativeDimIn`, `Ring.ringKrullDim_le_valuativeDim`,
  `Ring.valuativeDim_le_of_isFractionRing`.
* `ValuationSubring.ringKrullDim_le_comap_add_trdeg`, `Ring.valuativeDimIn_le_trdeg`,
  `Ring.valuativeDim_le_trdeg`, `Ring.ringKrullDim_le_trdeg`,
  `Ring.ringKrullDim_le_trdeg_of_eq_natCast`, `Polynomial.valuativeDim_eq`,
  `MvPolynomial.valuativeDim_of_finite`, `Ring.valuativeDim_int`,
  `Ring.valuativeDim_mvPolynomial_of_field`,
  `ValuationRing.ringKrullDim_lt_valuativeDim_seidenbergSubring`.
-/

public section

open Polynomial nonZeroDivisors

/-! ### 1. Valuative dimension of algebras in fields and of integral domains -/

namespace ValuationSubring

section BasicHelpers

variable {K L : Type*} [Field K] [Field L]

/-- Inclusion of valuation subrings `A ≤ B` inside a field `K` reverses Krull dimension:
`ringKrullDim B ≤ ringKrullDim A`. -/
theorem ringKrullDim_le_of_le {A B : ValuationSubring K} (h : A ≤ B) :
    ringKrullDim B ≤ ringKrullDim A := by
  have heq : ∀ R : ValuationSubring K,
      ringKrullDim R = Order.krullDim {S : ValuationSubring K // R ≤ S} := fun R ↦ by
    rw [ringKrullDim, ← Order.krullDim_orderDual,
      Order.krullDim_eq_of_orderIso R.primeSpectrumOrderEquiv]
  rw [heq B, heq A]
  exact Order.krullDim_le_of_strictMono (fun S ↦ ⟨S.1, h.trans S.2⟩) fun _ _ hlt ↦ hlt

/-- Canonical ring equivalence `W.comap (e : K →+* L) ≃+* W` along `e : K ≃+* L`. -/
def comapRingEquiv (W : ValuationSubring L) (e : K ≃+* L) : W.comap (e : K →+* L) ≃+* W where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by simp [y.2]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

@[simp, grind =]
theorem coe_comapRingEquiv_apply (W : ValuationSubring L) (e : K ≃+* L)
    (x : W.comap (e : K →+* L)) : ((W.comapRingEquiv e x : W) : L) = e x.1 := by
  rfl

@[simp, grind =]
theorem coe_comapRingEquiv_symm_apply (W : ValuationSubring L) (e : K ≃+* L) (y : W) :
    ((W.comapRingEquiv e).symm y : K) = e.symm y.1 := by
  rfl

end BasicHelpers

end ValuationSubring

namespace Ring

section ValuativeDimIn

variable (D K : Type*) [CommRing D] [Field K] [Algebra D K]

/-- The *valuative dimension* of a commutative ring `D` inside a field `K` (`[Algebra D K]`),
defined as the supremum of `ringKrullDim W` over all valuation subrings `W : ValuationSubring K`
containing the image `(algebraMap D K).range`. -/
noncomputable def valuativeDimIn : WithBot ℕ∞ :=
  ⨆ W : {W : ValuationSubring K // (algebraMap D K).range ≤ W.toSubring}, ringKrullDim W.1

/-- Unfolded defining formula for `Ring.valuativeDimIn`. -/
theorem valuativeDimIn_def :
    valuativeDimIn D K =
      ⨆ W : {W : ValuationSubring K // (algebraMap D K).range ≤ W.toSubring}, ringKrullDim W.1 := by
  rfl

variable {D K}

/-- Every valuation subring `W` of `K` containing `(algebraMap D K).range` has
`ringKrullDim W ≤ Ring.valuativeDimIn D K`. -/
theorem le_valuativeDimIn (W : ValuationSubring K)
    (hW : (algebraMap D K).range ≤ W.toSubring) :
    ringKrullDim W ≤ valuativeDimIn D K := by
  rw [valuativeDimIn_def]
  exact le_iSup (fun V : {V : ValuationSubring K // (algebraMap D K).range ≤ V.toSubring} ↦
    ringKrullDim V.1) ⟨W, hW⟩

/-- Universal upper-bound characterization of `Ring.valuativeDimIn D K`. -/
@[grind =]
theorem valuativeDimIn_le_iff {d : WithBot ℕ∞} :
    valuativeDimIn D K ≤ d ↔
      ∀ W : ValuationSubring K, (algebraMap D K).range ≤ W.toSubring → ringKrullDim W ≤ d := by
  rw [valuativeDimIn_def]
  exact iSup_le_iff.trans Subtype.forall

variable (D K)

/-- `Ring.valuativeDimIn D K` is always nonnegative (`0 ≤ Ring.valuativeDimIn D K`), witnessed by
the trivial valuation subring `⊤ : ValuationSubring K`. -/
theorem valuativeDimIn_nonneg : 0 ≤ valuativeDimIn D K := by
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (⊤ : ValuationSubring K) :=
    ringKrullDim_nonneg_of_nontrivial
  exact h0.trans (le_valuativeDimIn ⊤ (show _ ≤ (⊤ : Subring K) from le_top))

/-- `Ring.valuativeDimIn D K` is never `⊥`. -/
theorem valuativeDimIn_ne_bot : valuativeDimIn D K ≠ ⊥ := by
  intro h
  have h0 := valuativeDimIn_nonneg D K
  rw [h] at h0
  exact not_le_of_gt (WithBot.bot_lt_coe 0) h0

end ValuativeDimIn

section ValuativeDim

/-- The *valuative dimension* `dim_v D` of an integral domain `D`, defined as
`Ring.valuativeDimIn D (FractionRing D)`. -/
noncomputable def valuativeDim (D : Type*) [CommRing D] [IsDomain D] : WithBot ℕ∞ :=
  valuativeDimIn D (FractionRing D)

/-- Unfolded defining formula for `Ring.valuativeDim`. -/
theorem valuativeDim_def (D : Type*) [CommRing D] [IsDomain D] :
    valuativeDim D = valuativeDimIn D (FractionRing D) := by
  rfl

/-- Every valuation subring `W` of `FractionRing D` containing
`(algebraMap D (FractionRing D)).range` satisfies `ringKrullDim W ≤ Ring.valuativeDim D`. -/
theorem le_valuativeDim {D : Type*} [CommRing D] [IsDomain D]
    (W : ValuationSubring (FractionRing D))
    (hW : (algebraMap D (FractionRing D)).range ≤ W.toSubring) :
    ringKrullDim W ≤ valuativeDim D := by
  rw [valuativeDim_def]
  exact le_valuativeDimIn W hW

/-- Universal upper-bound characterization of `Ring.valuativeDim D`. -/
@[grind =]
theorem valuativeDim_le_iff {D : Type*} [CommRing D] [IsDomain D] {d : WithBot ℕ∞} :
    valuativeDim D ≤ d ↔
      ∀ W : ValuationSubring (FractionRing D),
        (algebraMap D (FractionRing D)).range ≤ W.toSubring → ringKrullDim W ≤ d := by
  rw [valuativeDim_def, valuativeDimIn_le_iff]

/-- `Ring.valuativeDim D` is always nonnegative (`0 ≤ Ring.valuativeDim D`). -/
theorem valuativeDim_nonneg (D : Type*) [CommRing D] [IsDomain D] : 0 ≤ valuativeDim D := by
  rw [valuativeDim_def]
  exact valuativeDimIn_nonneg D (FractionRing D)

/-- `Ring.valuativeDim D` is never `⊥`. -/
theorem valuativeDim_ne_bot (D : Type*) [CommRing D] [IsDomain D] : valuativeDim D ≠ ⊥ := by
  rw [valuativeDim_def]
  exact valuativeDimIn_ne_bot D (FractionRing D)

private theorem valuativeDimIn_le_of_algEquiv {D K₁ K₂ : Type*} [CommRing D] [Field K₁] [Field K₂]
    [Algebra D K₁] [Algebra D K₂] (e : K₁ ≃ₐ[D] K₂) :
    valuativeDimIn D K₂ ≤ valuativeDimIn D K₁ := by
  rw [valuativeDimIn_le_iff]
  intro W hW
  have hW' : (algebraMap D K₁).range ≤ (W.comap e.toRingHom).toSubring := by
    rintro _ ⟨d, rfl⟩
    change e (algebraMap D K₁ d) ∈ W
    rw [e.commutes]
    exact hW ⟨d, rfl⟩
  rw [← ringKrullDim_eq_of_ringEquiv (W.comapRingEquiv e.toRingEquiv)]
  exact le_valuativeDimIn (W.comap e.toRingHom) hW'

/-- `Ring.valuativeDimIn D K` is invariant under `D`-algebra field equivalences `K₁ ≃ₐ[D] K₂`. -/
theorem valuativeDimIn_eq_of_algEquiv {D K₁ K₂ : Type*} [CommRing D] [Field K₁] [Field K₂]
    [Algebra D K₁] [Algebra D K₂] (e : K₁ ≃ₐ[D] K₂) :
    valuativeDimIn D K₁ = valuativeDimIn D K₂ :=
  le_antisymm (valuativeDimIn_le_of_algEquiv e.symm) (valuativeDimIn_le_of_algEquiv e)

/-- For any fraction field `K` of an integral domain `D` (`[IsFractionRing D K]`),
`Ring.valuativeDimIn D K` coincides with `Ring.valuativeDim D`. -/
theorem valuativeDimIn_eq_valuativeDim {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] :
    valuativeDimIn D K = valuativeDim D := by
  rw [valuativeDim_def]
  exact valuativeDimIn_eq_of_algEquiv (IsLocalization.algEquiv D⁰ K (FractionRing D))

/-- Isomorphic integral domains have equal valuative dimension. -/
theorem _root_.RingEquiv.valuativeDim_eq {D₁ D₂ : Type*} [CommRing D₁] [IsDomain D₁]
    [CommRing D₂] [IsDomain D₂] (e : D₁ ≃+* D₂) :
    valuativeDim D₁ = valuativeDim D₂ := by
  let K₂ := FractionRing D₂
  let _ : Algebra D₁ K₂ := ((algebraMap D₂ K₂).comp e.toRingHom).toAlgebra
  have halg : ∀ x : D₁, algebraMap D₁ K₂ x = algebraMap D₂ K₂ (e x) := fun _ ↦ rfl
  have _ : IsFractionRing D₁ K₂ := IsFractionRing.of_ringEquiv_left e halg
  rw [← valuativeDimIn_eq_valuativeDim (D := D₁) (K := K₂), valuativeDim_def,
    valuativeDimIn_def, valuativeDimIn_def]
  have hrange : (algebraMap D₁ K₂).range = (algebraMap D₂ K₂).range := by
    ext z
    simp only [RingHom.mem_range, halg]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using hy⟩⟩
  refine le_antisymm (iSup_le fun W ↦ le_iSup_of_le ⟨W.1, hrange ▸ W.2⟩ le_rfl)
    (iSup_le fun W ↦ le_iSup_of_le ⟨W.1, hrange.symm ▸ W.2⟩ le_rfl)

/-- Every integral domain satisfying `IsField D` has valuative dimension `0`. -/
@[simp]
theorem valuativeDim_of_isField {D : Type*} [CommRing D] [IsDomain D] (hD : IsField D) :
    valuativeDim D = 0 := by
  refine le_antisymm ?_ (valuativeDim_nonneg D)
  rw [valuativeDim_le_iff]
  intro W hW
  have htop : W = ⊤ := by
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj D⁰ x
    have hs0 : (s : D) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
    obtain ⟨b, hb⟩ := hD.mul_inv_cancel hs0
    have h1 : algebraMap D (FractionRing D) s * algebraMap D (FractionRing D) b = 1 := by
      rw [← map_mul, hb, map_one]
    have hxeq : x = algebraMap D (FractionRing D) a * algebraMap D (FractionRing D) b := by
      calc
        x = x * (algebraMap D (FractionRing D) s * algebraMap D (FractionRing D) b) := by
          rw [h1, mul_one]
        _ = (x * algebraMap D (FractionRing D) s) * algebraMap D (FractionRing D) b := by ring
        _ = algebraMap D (FractionRing D) a * algebraMap D (FractionRing D) b := by rw [hx]
    rw [hxeq]
    exact W.mul_mem _ _ (hW ⟨a, rfl⟩) (hW ⟨b, rfl⟩)
  rw [htop, ringKrullDim_eq_zero_of_field]

/-- Every field `F` has valuative dimension `0`. -/
@[simp]
theorem valuativeDim_field (F : Type*) [Field F] : valuativeDim F = 0 :=
  valuativeDim_of_isField (Field.toIsField F)

end ValuativeDim

end Ring

namespace ValuationRing

/-- For every valuation domain `V`, its valuative dimension equals its Krull dimension:
`Ring.valuativeDim V = ringKrullDim V`. -/
@[simp]
theorem valuativeDim_eq_ringKrullDim (V : Type*) [CommRing V] [IsDomain V] [ValuationRing V] :
    Ring.valuativeDim V = ringKrullDim V := by
  let K := FractionRing V
  let V₀ : ValuationSubring K :=
    ⟨(algebraMap V K).range, ValuationRing.isInteger_or_isInteger V⟩
  have hbij : Function.Bijective (algebraMap V K).rangeRestrict :=
    ⟨fun a b h ↦ IsFractionRing.injective V K (congrArg Subtype.val h),
      (algebraMap V K).rangeRestrict_surjective⟩
  let e : V ≃+* V₀ := RingEquiv.ofBijective (algebraMap V K).rangeRestrict hbij
  have hdim : ringKrullDim V₀ = ringKrullDim V :=
    (ringKrullDim_eq_of_ringEquiv e).symm
  refine le_antisymm ?_ ?_
  · rw [Ring.valuativeDim_le_iff]
    intro W hW
    exact (ValuationSubring.ringKrullDim_le_of_le hW).trans_eq hdim
  · rw [← hdim]
    exact Ring.le_valuativeDim V₀ le_rfl

end ValuationRing

/-! ### 2. Convex-subgroup hull extension and Krull's valuation chain domination -/

namespace TauCeti.ConvexSubgroup

section HullExtension

variable {Γ₁ Γ₂ : Type*} [CommGroup Γ₁] [PartialOrder Γ₁]
  [CommGroup Γ₂] [PartialOrder Γ₂] [IsOrderedMonoid Γ₂]

/-- Convex-hull pushforward of a convex subgroup `H : TauCeti.ConvexSubgroup Γ₁` along a monotone
group homomorphism `f : Γ₁ →* Γ₂`, with carrier
`{x : Γ₂ | ∃ a ∈ H, ∃ b ∈ H, f a ≤ x ∧ x ≤ f b}`. -/
def map (f : Γ₁ →* Γ₂) (_hf : Monotone f) (H : TauCeti.ConvexSubgroup Γ₁) :
    TauCeti.ConvexSubgroup Γ₂ where
  toSubgroup :=
    { carrier := {x : Γ₂ | ∃ a ∈ H, ∃ b ∈ H, f a ≤ x ∧ x ≤ f b}
      one_mem' := ⟨1, one_mem H, 1, one_mem H, by simp⟩
      mul_mem' := fun ⟨a₁, ha₁, b₁, hb₁, h₁, h₂⟩ ⟨a₂, ha₂, b₂, hb₂, h₃, h₄⟩ ↦
        ⟨a₁ * a₂, mul_mem ha₁ ha₂, b₁ * b₂, mul_mem hb₁ hb₂,
          (f.map_mul a₁ a₂).le.trans (mul_le_mul' h₁ h₃),
          (mul_le_mul' h₂ h₄).trans (f.map_mul b₁ b₂).ge⟩
      inv_mem' := fun ⟨a, ha, b, hb, h₁, h₂⟩ ↦
        ⟨b⁻¹, inv_mem hb, a⁻¹, inv_mem ha,
          (f.map_inv b).le.trans (inv_le_inv' h₂),
          (inv_le_inv' h₁).trans (f.map_inv a).ge⟩ }
  ordConnected' :=
    ⟨fun _ ⟨a, ha, _, _, h₁, _⟩ _ ⟨_, _, b, hb, _, h₂⟩ _ hz ↦
      ⟨a, ha, b, hb, h₁.trans hz.1, hz.2.trans h₂⟩⟩

/-- Unfolded carrier identity for `TauCeti.ConvexSubgroup.map`. -/
theorem map_def (f : Γ₁ →* Γ₂) (hf : Monotone f) (H : TauCeti.ConvexSubgroup Γ₁) :
    (map f hf H : Set Γ₂) = {x : Γ₂ | ∃ a ∈ H, ∃ b ∈ H, f a ≤ x ∧ x ≤ f b} := by
  rfl

/-- Membership criterion for the convex-hull pushforward `TauCeti.ConvexSubgroup.map`. -/
@[simp, grind =]
theorem mem_map_iff {f : Γ₁ →* Γ₂} {hf : Monotone f} {H : TauCeti.ConvexSubgroup Γ₁} {x : Γ₂} :
    x ∈ map f hf H ↔ ∃ a ∈ H, ∃ b ∈ H, f a ≤ x ∧ x ≤ f b := by
  rfl

/-- Monotonicity of `TauCeti.ConvexSubgroup.map` with respect to subgroup inclusion. -/
theorem map_mono (f : Γ₁ →* Γ₂) (hf : Monotone f) {H₁ H₂ : TauCeti.ConvexSubgroup Γ₁}
    (h : H₁ ≤ H₂) : map f hf H₁ ≤ map f hf H₂ :=
  fun _ hx ↦
    let ⟨a, ha, b, hb, h₁, h₂⟩ := mem_map_iff.mp hx
    mem_map_iff.mpr ⟨a, h ha, b, h hb, h₁, h₂⟩

end HullExtension

section StrictMonoExtension

variable {Γ₁ Γ₂ : Type*} [CommGroup Γ₁] [LinearOrder Γ₁]
  [CommGroup Γ₂] [PartialOrder Γ₂] [IsOrderedMonoid Γ₂]

/-- Along a strictly monotone group homomorphism `f : Γ₁ →* Γ₂` from a linearly ordered commutative
group `Γ₁`, the preimage of `map f hf.monotone H` under `f` equals `H`. -/
@[simp]
theorem comap_map_of_strictMono (f : Γ₁ →* Γ₂) (hf : StrictMono f)
    (H : TauCeti.ConvexSubgroup Γ₁) :
    comap (OrderMonoidHom.mk f hf.monotone) (map f hf.monotone H) = H := by
  ext x
  simp only [mem_comap, OrderMonoidHom.coe_mk, mem_map_iff, hf.le_iff_le]
  exact ⟨fun ⟨a, ha, b, hb, hax, hxb⟩ ↦ H.convex ha hb hax hxb,
    fun hx ↦ ⟨x, hx, x, hx, le_rfl, le_rfl⟩⟩

/-- Order-embedding property of `TauCeti.ConvexSubgroup.map` for `StrictMono f`. -/
@[simp]
theorem map_le_map_iff_of_strictMono (f : Γ₁ →* Γ₂) (hf : StrictMono f)
    {H₁ H₂ : TauCeti.ConvexSubgroup Γ₁} :
    map f hf.monotone H₁ ≤ map f hf.monotone H₂ ↔ H₁ ≤ H₂ := by
  refine ⟨fun h x hx ↦ ?_, map_mono f hf.monotone⟩
  have hx' : f x ∈ map f hf.monotone H₂ := h (mem_map_iff.mpr ⟨x, hx, x, hx, le_rfl, le_rfl⟩)
  have hmem : x ∈ comap (OrderMonoidHom.mk f hf.monotone) (map f hf.monotone H₂) :=
    mem_comap.mpr hx'
  rwa [comap_map_of_strictMono f hf H₂] at hmem

/-- Strict-inclusion preservation of `TauCeti.ConvexSubgroup.map` for `StrictMono f`. -/
@[simp]
theorem map_lt_map_iff_of_strictMono (f : Γ₁ →* Γ₂) (hf : StrictMono f)
    {H₁ H₂ : TauCeti.ConvexSubgroup Γ₁} :
    map f hf.monotone H₁ < map f hf.monotone H₂ ↔ H₁ < H₂ := by
  simp [lt_iff_le_not_ge, map_le_map_iff_of_strictMono f hf]

/-- Canonical order embedding `TauCeti.ConvexSubgroup Γ₁ ↪o TauCeti.ConvexSubgroup Γ₂` induced by a
strictly monotone group homomorphism `f : Γ₁ →* Γ₂`. -/
def orderEmbeddingOfStrictMono (f : Γ₁ →* Γ₂) (hf : StrictMono f) :
    TauCeti.ConvexSubgroup Γ₁ ↪o TauCeti.ConvexSubgroup Γ₂ where
  toFun := map f hf.monotone
  inj' {H₁ H₂} h := le_antisymm
    ((map_le_map_iff_of_strictMono f hf (H₁ := H₁) (H₂ := H₂)).mp h.le)
    ((map_le_map_iff_of_strictMono f hf (H₁ := H₂) (H₂ := H₁)).mp h.ge)
  map_rel_iff' := map_le_map_iff_of_strictMono f hf

@[simp]
theorem orderEmbeddingOfStrictMono_apply (f : Γ₁ →* Γ₂) (hf : StrictMono f)
    (H : TauCeti.ConvexSubgroup Γ₁) :
    orderEmbeddingOfStrictMono f hf H = map f hf.monotone H := by
  rfl

/-- An ordered group embedding `f : Γ₁ →* Γ₂` (`StrictMono f`) induces
`Order.krullDim (TauCeti.ConvexSubgroup Γ₁) ≤ Order.krullDim (TauCeti.ConvexSubgroup Γ₂)`. -/
theorem krullDim_le_of_strictMono (f : Γ₁ →* Γ₂) (hf : StrictMono f) :
    Order.krullDim (TauCeti.ConvexSubgroup Γ₁) ≤ Order.krullDim (TauCeti.ConvexSubgroup Γ₂) :=
  Order.krullDim_le_of_strictMono (orderEmbeddingOfStrictMono f hf)
    (orderEmbeddingOfStrictMono f hf).strictMono

end StrictMonoExtension

end TauCeti.ConvexSubgroup

namespace ValuationSubring

section ValueGroupExtensionHelpers

variable {K L : Type*} [Field K] [Field L]

private theorem valuation_comap_le_iff {B : ValuationSubring L} {f : K →+* L} {x y : K} :
    B.valuation (f x) ≤ B.valuation (f y) ↔ (B.comap f).valuation x ≤ (B.comap f).valuation y := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, le_zero_iff, map_eq_zero]
  · have hfy : f y ≠ 0 := (map_ne_zero_iff f f.injective).mpr hy
    rw [← div_le_one₀ (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hfy)),
      ← div_le_one₀ (zero_lt_iff.mpr ((B.comap f).valuation.ne_zero_iff.mpr hy)),
      ← map_div₀, ← map_div₀ (B.comap f).valuation, ← map_div₀ f,
      B.valuation_le_one_iff, (B.comap f).valuation_le_one_iff, mem_comap]

private theorem valuation_comap_eq_iff {B : ValuationSubring L} {f : K →+* L} {x y : K} :
    B.valuation (f x) = B.valuation (f y) ↔ (B.comap f).valuation x = (B.comap f).valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_comap_le_iff, valuation_comap_le_iff]

private theorem exists_units_val_eq (A : ValuationSubring K) (γ : (A.ValueGroup)ˣ) :
    ∃ u : Kˣ, Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr u.ne_zero) = γ := by
  obtain ⟨x, hx⟩ := A.valuation_surjective (γ : A.ValueGroup)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact γ.ne_zero (by simpa using hx.symm)
  exact ⟨Units.mk0 x hx0, Units.ext hx⟩

private noncomputable def comapValueGroupUnitsHom (B : ValuationSubring L) (f : K →+* L) :
    ((B.comap f).ValueGroup)ˣ →* (B.ValueGroup)ˣ where
  toFun γ :=
    let u := (exists_units_val_eq (B.comap f) γ).choose
    Units.mk0 (B.valuation (f u))
      (B.valuation.ne_zero_iff.mpr ((map_ne_zero_iff f f.injective).mpr u.ne_zero))
  map_one' := by
    let u := (exists_units_val_eq (B.comap f) 1).choose
    have hu : (B.comap f).valuation u = 1 :=
      congrArg Units.val (exists_units_val_eq (B.comap f) 1).choose_spec
    ext
    change B.valuation (f u) = 1
    rw [← B.valuation.map_one, ← f.map_one, valuation_comap_eq_iff, map_one]
    exact hu
  map_mul' γ₁ γ₂ := by
    let u₁ := (exists_units_val_eq (B.comap f) γ₁).choose
    let u₂ := (exists_units_val_eq (B.comap f) γ₂).choose
    let u₁₂ := (exists_units_val_eq (B.comap f) (γ₁ * γ₂)).choose
    have hu₁₂ : (B.comap f).valuation u₁₂ = (B.comap f).valuation (u₁ * u₂) := by
      have h1 := congrArg Units.val (exists_units_val_eq (B.comap f) γ₁).choose_spec
      have h2 := congrArg Units.val (exists_units_val_eq (B.comap f) γ₂).choose_spec
      have h12 := congrArg Units.val (exists_units_val_eq (B.comap f) (γ₁ * γ₂)).choose_spec
      rw [Units.val_mul, ← h1, ← h2] at h12
      simpa [map_mul] using h12
    ext
    change B.valuation (f u₁₂) = B.valuation (f u₁) * B.valuation (f u₂)
    rw [← map_mul, ← map_mul, valuation_comap_eq_iff]
    exact hu₁₂

private theorem coe_comapValueGroupUnitsHom_mk0 (B : ValuationSubring L) (f : K →+* L) {x : K}
    (hx : (B.comap f).valuation x ≠ 0) :
    ((comapValueGroupUnitsHom B f (Units.mk0 ((B.comap f).valuation x) hx) : (B.ValueGroup)ˣ) :
        B.ValueGroup) = B.valuation (f x) := by
  let γ : ((B.comap f).ValueGroup)ˣ := Units.mk0 ((B.comap f).valuation x) hx
  change B.valuation (f (exists_units_val_eq (B.comap f) γ).choose) = B.valuation (f x)
  rw [valuation_comap_eq_iff]
  exact congrArg Units.val (exists_units_val_eq (B.comap f) γ).choose_spec

private theorem comapValueGroupUnitsHom_strictMono (B : ValuationSubring L) (f : K →+* L) :
    StrictMono (comapValueGroupUnitsHom B f) := by
  have hle : ∀ γ₁ γ₂ : ((B.comap f).ValueGroup)ˣ,
      comapValueGroupUnitsHom B f γ₁ ≤ comapValueGroupUnitsHom B f γ₂ ↔ γ₁ ≤ γ₂ := by
    intro γ₁ γ₂
    obtain ⟨u₁, rfl⟩ := exists_units_val_eq (B.comap f) γ₁
    obtain ⟨u₂, rfl⟩ := exists_units_val_eq (B.comap f) γ₂
    rw [← Units.val_le_val, ← Units.val_le_val, coe_comapValueGroupUnitsHom_mk0,
      coe_comapValueGroupUnitsHom_mk0, Units.val_mk0, Units.val_mk0, valuation_comap_le_iff]
  intro γ₁ γ₂ hlt
  simpa only [not_le] using (hle γ₂ γ₁).not.mpr (not_le.mpr hlt)

private theorem exists_comap_ringHom_eq (A : ValuationSubring K) (f : K →+* L) :
    ∃ B : ValuationSubring L, B.comap f = A := by
  let ψ : A →+* L := f.comp A.subtype
  have hker : RingHom.ker ψ ≤ IsLocalRing.maximalIdeal A := by
    have hinj : Function.Injective ψ := f.injective.comp A.subtype_injective
    rw [(RingHom.injective_iff_ker_eq_bot ψ).mp hinj]
    exact bot_le
  obtain ⟨B, hmem, hnon⟩ := RingHom.exists_valuationSubring_mem_and_image_subset_nonunits ψ
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top hker
  exact ⟨B, A.comap_eq_of_map_maximalIdeal_le (RingHom.id A) ψ (by simp) hmem hnon f fun _ ↦ rfl⟩

private def ltSeriesToDual {α : Type*} [PartialOrder α] (s : LTSeries α) : LTSeries αᵒᵈ where
  length := s.length
  toFun i := OrderDual.toDual (s (Fin.rev i))
  step i := s.strictMono (show Fin.rev i.succ < Fin.rev i.castSucc from
    Fin.rev_lt_rev.mpr Fin.castSucc_lt_succ)

private def ltSeriesOfDual {α : Type*} [PartialOrder α] (s : LTSeries αᵒᵈ) : LTSeries α where
  length := s.length
  toFun i := OrderDual.ofDual (s (Fin.rev i))
  step i := s.strictMono (show Fin.rev i.succ < Fin.rev i.castSucc from
    Fin.rev_lt_rev.mpr Fin.castSucc_lt_succ)

private noncomputable def liftLTSeriesAlongComap {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (hAB : B.comap f = A) (s : LTSeries (PrimeSpectrum A)) :
    LTSeries (PrimeSpectrum B) := by
  subst hAB
  let sDual := ltSeriesToDual s
  let sConvA := sDual.map (B.comap f).primeSpectrumOrderIsoConvexSubgroup
    (B.comap f).primeSpectrumOrderIsoConvexSubgroup.strictMono
  let emb := TauCeti.ConvexSubgroup.orderEmbeddingOfStrictMono
    (comapValueGroupUnitsHom B f) (comapValueGroupUnitsHom_strictMono B f)
  let sConvB := sConvA.map emb emb.strictMono
  let tDual := sConvB.map B.primeSpectrumOrderIsoConvexSubgroup.symm
    B.primeSpectrumOrderIsoConvexSubgroup.symm.strictMono
  exact ltSeriesOfDual tDual

private theorem length_liftLTSeriesAlongComap {A : ValuationSubring K} {B : ValuationSubring L}
    {f : K →+* L} (hAB : B.comap f = A) (s : LTSeries (PrimeSpectrum A)) :
    (liftLTSeriesAlongComap hAB s).length = s.length := by
  subst hAB
  simp [liftLTSeriesAlongComap, ltSeriesOfDual, ltSeriesToDual]

end ValueGroupExtensionHelpers

section KrullChainDomination

private theorem exists_valuationSubring_ltSeries_fractionRing :
    ∀ (n : ℕ) {D : Type*} [CommRing D] [IsDomain D] (s : LTSeries (PrimeSpectrum D)),
      s.length = n →
        ∃ W : ValuationSubring (FractionRing D),
          (algebraMap D (FractionRing D)).range ≤ W.toSubring ∧
            ∃ t : LTSeries (PrimeSpectrum W), t.length = n
  | 0, D, _, _, _, _ =>
    ⟨⊤, show _ ≤ (⊤ : Subring (FractionRing D)) from _root_.le_top,
      ⟨0, fun _ ↦ ⊥, fun i ↦ Fin.elim0 i⟩, rfl⟩
  | n + 1, D, _, _, s, hs => by
    let K := FractionRing D
    let p₁ : Ideal D := (s ⟨1, by omega⟩).asIdeal
    have hp₁_prime : p₁.IsPrime := (s ⟨1, by omega⟩).isPrime
    have hbot_lt_p₁ : (⊥ : Ideal D) < p₁ := by
      have h01 : s ⟨0, by omega⟩ < s ⟨1, by omega⟩ :=
        s.strictMono (show (⟨0, by omega⟩ : Fin (s.length + 1)) < ⟨1, by omega⟩ by
          simp [Fin.lt_def])
      exact bot_le.trans_lt h01
    let R₀ : Subring K := (algebraMap D K).range
    have hbij : Function.Bijective (algebraMap D K).rangeRestrict :=
      ⟨fun a b h ↦ IsFractionRing.injective D K (congrArg Subtype.val h),
        (algebraMap D K).rangeRestrict_surjective⟩
    let eR₀ : D ≃+* R₀ := RingEquiv.ofBijective (algebraMap D K).rangeRestrict hbij
    let p₁' : Ideal R₀ := p₁.comap eR₀.symm.toRingHom
    have hp₁'_prime : p₁'.IsPrime := p₁.comap_isPrime eR₀.symm.toRingHom
    let Lloc : LocalSubring K := LocalSubring.ofPrime R₀ p₁'
    obtain ⟨A, hLA⟩ := Lloc.exists_le_valuationSubring
    have hR₀A : R₀ ≤ A.toSubring := (LocalSubring.le_ofPrime R₀ p₁').trans hLA.1
    let φ : D →+* A := (algebraMap D K).codRestrict A.toSubring fun d ↦ hR₀A ⟨d, rfl⟩
    have hmem_p₁ : ∀ d : D, φ d ∈ IsLocalRing.maximalIdeal A ↔ d ∈ p₁ := by
      intro d
      have heR₀ : eR₀ d ∈ p₁' ↔ d ∈ p₁ := by simp [p₁']
      have hisUnit : IsUnit (φ d) ↔
          IsUnit (Subring.inclusion hLA.1 (algebraMap R₀ Lloc.toSubring (eR₀ d))) :=
        Iff.rfl
      have _ := hLA.2
      rw [← heR₀, IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff, hisUnit,
        isUnit_map_iff (Subring.inclusion hLA.1),
        IsLocalization.AtPrime.isUnit_to_map_iff Lloc.toSubring p₁' (eR₀ d)]
      simp [Ideal.primeCompl]
    let κ := IsLocalRing.ResidueField A
    let resD : D →+* κ := (IsLocalRing.residue A).comp φ
    have hker_resD : RingHom.ker resD = p₁ := by
      ext d
      rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, hmem_p₁]
    have _ : IsDomain (D ⧸ p₁) := (Ideal.Quotient.isDomain_iff_prime p₁).mpr hp₁_prime
    let ψ₀ : D ⧸ p₁ →+* κ :=
      Ideal.Quotient.lift p₁ resD fun d hd ↦ RingHom.mem_ker.mp (hker_resD.symm ▸ hd)
    have hψ₀_inj : Function.Injective ψ₀ := by
      rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hker_resD]
      exact RingHom.mem_ker.mp hq
    let L := FractionRing (D ⧸ p₁)
    let ψ : L →+* κ := IsFractionRing.lift hψ₀_inj
    have hψ_alg : ∀ q : D ⧸ p₁, ψ (algebraMap (D ⧸ p₁) L q) = ψ₀ q :=
      fun q ↦ IsFractionRing.lift_algebraMap hψ₀_inj q
    -- Build the tail strict chain of length `n` in `PrimeSpectrum (D ⧸ p₁)`.
    have hs_ge_p₁ : ∀ j : Fin (n + 1), p₁ ≤ (s ⟨j.1 + 1, by omega⟩).asIdeal := fun j ↦
      s.monotone (show (⟨1, by omega⟩ : Fin (s.length + 1)) ≤ ⟨j.1 + 1, by omega⟩ by
        simp [Fin.le_def])
    let tailFun : Fin (n + 1) → PrimeSpectrum (D ⧸ p₁) := fun j ↦
      ⟨(s ⟨j.1 + 1, by omega⟩).asIdeal.map (Ideal.Quotient.mk p₁),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by simpa [Ideal.mk_ker] using hs_ge_p₁ j)⟩
    let sTail : LTSeries (PrimeSpectrum (D ⧸ p₁)) :=
      { length := n
        toFun := tailFun
        step := fun i ↦ by
          have hlt : (s ⟨i.1 + 1, by omega⟩).asIdeal < (s ⟨i.1 + 2, by omega⟩).asIdeal :=
            s.strictMono (show (⟨i.1 + 1, by omega⟩ : Fin (s.length + 1)) < ⟨i.1 + 2, by omega⟩ by
              simp [Fin.lt_def])
          refine (Ideal.map_mono hlt.le).lt_of_ne fun heq ↦ hlt.ne ?_
          have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk p₁)) heq
          have hp₁_left : p₁ ≤ (s ⟨i.1 + 1, by omega⟩).asIdeal := hs_ge_p₁ ⟨i.1, by omega⟩
          have hp₁_right : p₁ ≤ (s ⟨i.1 + 2, by omega⟩).asIdeal := hs_ge_p₁ ⟨i.1 + 1, by omega⟩
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
            sup_eq_left.mpr hp₁_left, sup_eq_left.mpr hp₁_right] at hcomap
          exact hcomap }
    obtain ⟨B₀, hB₀_range, t₀, ht₀_len⟩ :=
      exists_valuationSubring_ltSeries_fractionRing n sTail rfl
    obtain ⟨B, hB_comap⟩ := exists_comap_ringHom_eq B₀ ψ
    let tB : LTSeries (PrimeSpectrum B) := liftLTSeriesAlongComap hB_comap t₀
    have htB_len : tB.length = n := (length_liftLTSeriesAlongComap hB_comap t₀).trans ht₀_len
    let W : ValuationSubring K := A.comapResidue B
    have hDW : R₀ ≤ W.toSubring := by
      rintro _ ⟨d, rfl⟩
      rw [mem_toSubring, A.mem_comapResidue_iff]
      refine ⟨hR₀A ⟨d, rfl⟩, ?_⟩
      change resD d ∈ B
      have hres : resD d = ψ (algebraMap (D ⧸ p₁) L (Ideal.Quotient.mk p₁ d)) := by
        rw [hψ_alg]
        rfl
      rw [hres, ← mem_comap, hB_comap]
      exact hB₀_range ⟨Ideal.Quotient.mk p₁ d, rfl⟩
    -- Pull back `tB` along the surjective map `π : W →+* B` and prepend `⊥`.
    let π : W →+* B := A.comapResidueToSubring B
    have hπ_surj : Function.Surjective π := A.comapResidueToSubring_surjective B
    have hcomap_strict : StrictMono (PrimeSpectrum.comap π) := fun Q₁ Q₂ hlt ↦
      (Ideal.comap_mono hlt.le).lt_of_ne fun heq ↦ hlt.ne <| PrimeSpectrum.ext <| by
        rw [← Ideal.map_comap_of_surjective π hπ_surj Q₁.asIdeal, heq,
          Ideal.map_comap_of_surjective π hπ_surj Q₂.asIdeal]
    let tLift : LTSeries (PrimeSpectrum W) := tB.map (PrimeSpectrum.comap π) hcomap_strict
    have htLift_len : tLift.length = n := htB_len
    have hbot_lt_first : (⊥ : PrimeSpectrum W) < tLift 0 := by
      obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot_lt_p₁.ne'
      let w₀ : W := ⟨algebraMap D K x₀, hDW ⟨x₀, rfl⟩⟩
      have hw₀_ne : w₀ ≠ 0 := by
        intro h0
        have hval : algebraMap D K x₀ = 0 := congrArg Subtype.val h0
        exact hx₀_ne ((map_eq_zero_iff _ (IsFractionRing.injective D K)).mp hval)
      have hw₀_ker : π w₀ = 0 := by
        apply Subtype.ext
        rw [A.coe_comapResidueToSubring_apply, ZeroMemClass.coe_zero]
        exact (IsLocalRing.residue_eq_zero_iff (φ x₀)).mpr ((hmem_p₁ x₀).mpr hx₀_mem)
      have hw₀_mem : w₀ ∈ (tLift 0).asIdeal := by
        change π w₀ ∈ (tB 0).asIdeal
        rw [hw₀_ker]
        exact (tB 0).asIdeal.zero_mem
      refine bot_le.lt_of_ne fun heq ↦ hw₀_ne ?_
      have hbot_id : (tLift 0).asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal heq.symm
      exact Ideal.mem_bot.mp (hbot_id ▸ hw₀_mem)
    let tFull : LTSeries (PrimeSpectrum W) :=
      { length := n + 1
        toFun := Fin.cons ⊥ (fun k : Fin (n + 1) ↦ tLift ⟨k.1, by omega⟩)
        step := fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa using hbot_lt_first
          · change tLift ⟨j.1, by omega⟩ < tLift ⟨j.1 + 1, by omega⟩
            exact tLift.strictMono (show (⟨j.1, by omega⟩ : Fin (tLift.length + 1)) <
              ⟨j.1 + 1, by omega⟩ by simp [Fin.lt_def]) }
    exact ⟨W, hDW, tFull, rfl⟩

/-- **Krull's valuation chain domination**: for any integral domain `D` with fraction field `K`
(`[IsFractionRing D K]`) and any strict chain `s : LTSeries (PrimeSpectrum D)`, there exists a
valuation subring `W : ValuationSubring K` containing `(algebraMap D K).range` together with a
strict chain `t : LTSeries (PrimeSpectrum W)` of the same length `t.length = s.length`. -/
theorem exists_valuationSubring_ltSeries_of_ltSeries {D K : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] (s : LTSeries (PrimeSpectrum D)) :
    ∃ W : ValuationSubring K,
      (algebraMap D K).range ≤ W.toSubring ∧
        ∃ t : LTSeries (PrimeSpectrum W), t.length = s.length := by
  obtain ⟨W₀, hW₀, t₀, ht₀⟩ := exists_valuationSubring_ltSeries_fractionRing s.length s rfl
  let e : K ≃ₐ[D] FractionRing D := IsLocalization.algEquiv D⁰ K (FractionRing D)
  let W : ValuationSubring K := W₀.comap e.toRingHom
  have hW : (algebraMap D K).range ≤ W.toSubring := by
    rintro _ ⟨d, rfl⟩
    change e (algebraMap D K d) ∈ W₀
    rw [e.commutes]
    exact hW₀ ⟨d, rfl⟩
  let re : W ≃+* W₀ := W₀.comapRingEquiv e.toRingEquiv
  have hstrict : StrictMono (PrimeSpectrum.comap re.toRingHom) := fun Q₁ Q₂ hlt ↦
    (Ideal.comap_mono hlt.le).lt_of_ne fun heq ↦ hlt.ne <| PrimeSpectrum.ext <| by
      rw [← Ideal.map_comap_of_surjective re.toRingHom re.surjective Q₁.asIdeal, heq,
        Ideal.map_comap_of_surjective re.toRingHom re.surjective Q₂.asIdeal]
  exact ⟨W, hW, t₀.map (PrimeSpectrum.comap re.toRingHom) hstrict, ht₀⟩

end KrullChainDomination

end ValuationSubring

namespace Ring

/-- For any integral domain `D` embedded into a field `K` (`[FaithfulSMul D K]`), its Krull
dimension is bounded above by `Ring.valuativeDimIn D K`. -/
theorem ringKrullDim_le_valuativeDimIn (D K : Type*) [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [FaithfulSMul D K] :
    ringKrullDim D ≤ valuativeDimIn D K := by
  refine iSup_le fun s ↦ ?_
  obtain ⟨W₀, hW₀, t₀, ht₀⟩ := ValuationSubring.exists_valuationSubring_ltSeries_of_ltSeries
    (K := FractionRing D) s
  let ψ : FractionRing D →+* K := IsFractionRing.lift (FaithfulSMul.algebraMap_injective D K)
  obtain ⟨W, hW_comap⟩ := ValuationSubring.exists_comap_ringHom_eq W₀ ψ
  have hDW : (algebraMap D K).range ≤ W.toSubring := by
    rintro _ ⟨d, rfl⟩
    have hψd : algebraMap D K d = ψ (algebraMap D (FractionRing D) d) :=
      (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective D K) d).symm
    rw [hψd, ValuationSubring.mem_toSubring, ← ValuationSubring.mem_comap, hW_comap]
    exact hW₀ ⟨d, rfl⟩
  let t : LTSeries (PrimeSpectrum W) := ValuationSubring.liftLTSeriesAlongComap hW_comap t₀
  have ht : t.length = s.length :=
    (ValuationSubring.length_liftLTSeriesAlongComap hW_comap t₀).trans ht₀
  calc
    (s.length : WithBot ℕ∞) = (t.length : WithBot ℕ∞) := by rw [ht]
    _ ≤ ringKrullDim W := Order.LTSeries.length_le_krullDim t
    _ ≤ valuativeDimIn D K := le_valuativeDimIn W hDW

/-- Every integral domain `D` satisfies `ringKrullDim D ≤ Ring.valuativeDim D`. -/
theorem ringKrullDim_le_valuativeDim (D : Type*) [CommRing D] [IsDomain D] :
    ringKrullDim D ≤ valuativeDim D := by
  rw [valuativeDim_def]
  exact ringKrullDim_le_valuativeDimIn D (FractionRing D)

/-- **Overring monotonicity of valuative dimension**: if `D ⊆ T` are integral domains sharing a
common fraction field `K`, then `Ring.valuativeDim T ≤ Ring.valuativeDim D`. -/
theorem valuativeDim_le_of_isFractionRing (D T K : Type*) [CommRing D] [IsDomain D]
    [CommRing T] [IsDomain T] [Field K] [Algebra D T] [Algebra D K] [Algebra T K]
    [IsScalarTower D T K] [IsFractionRing D K] [IsFractionRing T K] :
    valuativeDim T ≤ valuativeDim D := by
  rw [← valuativeDimIn_eq_valuativeDim (D := T) (K := K),
    ← valuativeDimIn_eq_valuativeDim (D := D) (K := K), valuativeDimIn_le_iff]
  intro W hWT
  refine le_valuativeDimIn W ?_
  rintro _ ⟨d, rfl⟩
  rw [IsScalarTower.algebraMap_apply D T K]
  exact hWT ⟨algebraMap D T d, rfl⟩

end Ring

/-! ### 3. Relative valuation-rank transcendence inequality and transcendence bounds -/

namespace ValuationSubring

section RelativeTranscendenceBound

private theorem mem_convexSubgroup_of_zpow_mem {Γ : Type*} [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] {H : TauCeti.ConvexSubgroup Γ} {g : Γ} {n : ℤ} (hn : n ≠ 0)
    (hmem : g ^ n ∈ H) : g ∈ H := by
  have hpow_nat : ∀ {x : Γ} {k : ℕ}, 0 < k → 1 ≤ x → x ^ k ∈ H → x ∈ H := by
    intro x k hk hx1 hxk
    exact H.convex (OneMemClass.one_mem H) hxk hx1
      ((pow_one x).symm.le.trans (pow_le_pow_right' hx1 hk))
  have hpow : ∀ {x : Γ} {k : ℕ}, 0 < k → x ^ k ∈ H → x ∈ H := by
    intro x k hk hxk
    rcases le_total 1 x with hx | hx
    · exact hpow_nat hk hx hxk
    · have hinv : x⁻¹ ^ k ∈ H := by
        rw [inv_pow]
        exact inv_mem hxk
      exact inv_inv x ▸ inv_mem (hpow_nat hk (one_le_inv'.mpr hx) hinv)
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  rcases le_or_gt 0 n with hn0 | hn0
  · have heq : g ^ (n.natAbs : ℤ) = g ^ n := by rw [Int.natAbs_of_nonneg hn0]
    rw [zpow_natCast] at heq
    exact hpow hpos (heq ▸ hmem)
  · have heq : g ^ (n.natAbs : ℤ) = (g ^ n)⁻¹ := by
      rw [← zpow_neg, show (n.natAbs : ℤ) = -n by omega]
    rw [zpow_natCast] at heq
    exact hpow hpos (heq ▸ inv_mem hmem)

private theorem card_lt_steps_le_orderKrullDim {α : Type*} [LinearOrder α] {ℓ : ℕ}
    (H : Fin (ℓ + 1) → α) (hmono : Monotone H) :
    ((Finset.univ.filter (fun i : Fin ℓ ↦ H i.castSucc < H i.succ)).card : WithBot ℕ∞) ≤
      Order.krullDim α := by
  classical
  let S_lt := Finset.univ.filter (fun i : Fin ℓ ↦ H i.castSucc < H i.succ)
  have hinj : Set.InjOn (fun i : Fin ℓ ↦ H i.castSucc) S_lt := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h₁ : H i₁.castSucc < H i₁.succ := (Finset.mem_filter.mp hi₁).2
    have h₂ : H i₂.castSucc < H i₂.succ := (Finset.mem_filter.mp hi₂).2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (h₁.trans_le (hmono (show i₁.succ ≤ i₂.castSucc from hlt))).ne
    · rfl
    · exact absurd heq.symm (h₂.trans_le (hmono (show i₂.succ ≤ i₁.castSucc from hgt))).ne
  have hnotMem : H (Fin.last ℓ) ∉ S_lt.image (fun i : Fin ℓ ↦ H i.castSucc) := by
    rw [Finset.mem_image]
    rintro ⟨i, hi, heq⟩
    have hlt : H i.castSucc < H i.succ := (Finset.mem_filter.mp hi).2
    exact (hlt.trans_le (hmono (Fin.le_last i.succ))).ne heq
  let T : Finset α := insert (H (Fin.last ℓ)) (S_lt.image (fun i : Fin ℓ ↦ H i.castSucc))
  have hcard : T.card = S_lt.card + 1 := by
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injOn hinj]
  let e := T.orderEmbOfFin hcard
  exact le_iSup (fun s : LTSeries α ↦ (s.length : WithBot ℕ∞))
    ⟨S_lt.card, e, fun _ ↦ e.strictMono Fin.castSucc_lt_succ⟩

private theorem algebraicIndependent_of_zpow_prod_notMem_range {K L ι : Type*} [Field K] [Field L]
    [Algebra K L] [Fintype ι] (W : ValuationSubring L) (γ : ι → (W.ValueGroup)ˣ) (u : ι → Lˣ)
    (hu : ∀ i : ι,
      Units.mk0 (W.valuation (u i : L)) (W.valuation.ne_zero_iff.mpr (u i).ne_zero) = γ i)
    (hnot_range : ∀ a : ι → ℤ, a ≠ 0 →
      (∏ i : ι, γ i ^ a i) ∉ Set.range (comapValueGroupUnitsHom W (algebraMap K L))) :
    AlgebraicIndependent K (fun i : ι ↦ (u i : L)) := by
  let V := W.comap (algebraMap K L)
  let j : (V.ValueGroup)ˣ →* (W.ValueGroup)ˣ := comapValueGroupUnitsHom W (algebraMap K L)
  let x : ι → L := fun i ↦ (u i : L)
  let mon : (ι →₀ ℕ) → L := fun m ↦ ∏ i : ι, x i ^ m i
  have hmon_ne : ∀ m : ι →₀ ℕ, mon m ≠ 0 := fun m ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (m i) (u i).ne_zero
  have hmon_val : ∀ m : ι →₀ ℕ,
      Units.mk0 (W.valuation (mon m)) (W.valuation.ne_zero_iff.mpr (hmon_ne m)) =
        ∏ i : ι, γ i ^ m i := by
    intro m
    ext
    rw [Units.val_mk0, map_prod W.valuation, ← Units.coeHom_apply,
      map_prod (Units.coeHom W.ValueGroup)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hui : W.valuation (x i) = (γ i : W.ValueGroup) := congrArg Units.val (hu i)
    rw [Units.coeHom_apply, map_pow, Units.val_pow_eq_pow_val, hui]
  have hli : LinearIndependent K mon := by
    refine Valuation.linearIndependent_of_map_smul_ne W.valuation ?_ ?_
    · intro m a ha
      rw [Algebra.smul_def, map_mul]
      exact mul_ne_zero
        (W.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr ha))
        (W.valuation.ne_zero_iff.mpr (hmon_ne m))
    · intro m₁ m₂ hm a b ha hb heq
      have hva : V.valuation a ≠ 0 := V.valuation.ne_zero_iff.mpr ha
      have hvb : V.valuation b ≠ 0 := V.valuation.ne_zero_iff.mpr hb
      let δa : (V.ValueGroup)ˣ := Units.mk0 (V.valuation a) hva
      let δb : (V.ValueGroup)ˣ := Units.mk0 (V.valuation b) hvb
      have hja : ((j δa : (W.ValueGroup)ˣ) : W.ValueGroup) = W.valuation (algebraMap K L a) :=
        coe_comapValueGroupUnitsHom_mk0 W (algebraMap K L) hva
      have hjb : ((j δb : (W.ValueGroup)ˣ) : W.ValueGroup) = W.valuation (algebraMap K L b) :=
        coe_comapValueGroupUnitsHom_mk0 W (algebraMap K L) hvb
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, ← hja, ← hjb,
        ← Units.val_mk0 (W.valuation.ne_zero_iff.mpr (hmon_ne m₁)),
        ← Units.val_mk0 (W.valuation.ne_zero_iff.mpr (hmon_ne m₂)),
        hmon_val m₁, hmon_val m₂, ← Units.val_mul, ← Units.val_mul, Units.val_inj] at heq
      let d : ι → ℤ := fun i ↦ (m₁ i : ℤ) - (m₂ i : ℤ)
      have hd0 : d ≠ 0 := by
        intro hd
        apply hm
        ext i
        have hdi : (m₁ i : ℤ) - (m₂ i : ℤ) = 0 := congrFun hd i
        omega
      refine hnot_range d hd0 ⟨δb * δa⁻¹, ?_⟩
      rw [map_mul, map_inv]
      have hprod_eq : (∏ i : ι, γ i ^ d i) * (∏ i : ι, γ i ^ m₂ i) = ∏ i : ι, γ i ^ m₁ i := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← zpow_natCast (γ i) (m₂ i), ← zpow_natCast (γ i) (m₁ i), ← zpow_add]
        congr 1
        dsimp [d]
        omega
      apply mul_right_cancel (b := ∏ i : ι, γ i ^ m₂ i)
      rw [hprod_eq]
      calc
        j δb * (j δa)⁻¹ * ∏ i : ι, γ i ^ m₂ i
            = (j δa)⁻¹ * (j δb * ∏ i : ι, γ i ^ m₂ i) := by
              rw [mul_comm (j δb) (j δa)⁻¹, mul_assoc]
        _ = (j δa)⁻¹ * (j δa * ∏ i : ι, γ i ^ m₁ i) := by rw [heq]
        _ = ∏ i : ι, γ i ^ m₁ i := inv_mul_cancel_left _ _
  rw [algebraicIndependent_iff]
  intro p hp
  have haeval : MvPolynomial.aeval x p = ∑ m ∈ p.support, p.coeff m • mon m := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
    congr 1
    exact Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
  rw [haeval] at hp
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  change p.coeff m = 0
  by_cases hm : m ∈ p.support
  · exact linearIndependent_iff'.mp hli p.support p.coeff hp m hm
  · exact MvPolynomial.notMem_support_iff.mp hm

/-- **Relative valuation-rank transcendence inequality**: for any field extension `L / K` and any
valuation subring `W : ValuationSubring L`,
`ringKrullDim W ≤ ringKrullDim (W.comap (algebraMap K L)) + (Algebra.trdeg K L).toENat`. -/
theorem ringKrullDim_le_comap_add_trdeg {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : ValuationSubring L) :
    ringKrullDim W ≤
      ringKrullDim (W.comap (algebraMap K L)) +
        (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞) := by
  classical
  let V := W.comap (algebraMap K L)
  by_cases hfin : FinTrdeg K L
  · rw [W.ringKrullDim_eq_orderKrullDim_convexSubgroup]
    refine iSup_le fun s ↦ ?_
    let ℓ := s.length
    let j : (V.ValueGroup)ˣ →* (W.ValueGroup)ˣ := comapValueGroupUnitsHom W (algebraMap K L)
    have hj_strict : StrictMono j := comapValueGroupUnitsHom_strictMono W (algebraMap K L)
    let jo : (V.ValueGroup)ˣ →*o (W.ValueGroup)ˣ := OrderMonoidHom.mk j hj_strict.monotone
    let H' : Fin (ℓ + 1) → TauCeti.ConvexSubgroup (V.ValueGroup)ˣ :=
      fun k ↦ TauCeti.ConvexSubgroup.comap jo (s k)
    have hH'_mono : Monotone H' := fun _ _ hle _ hx ↦
      TauCeti.ConvexSubgroup.mem_comap.mpr
        (s.monotone hle (TauCeti.ConvexSubgroup.mem_comap.mp hx))
    let S_lt := Finset.univ.filter (fun i : Fin ℓ ↦ H' i.castSucc < H' i.succ)
    let S_eq := Finset.univ.filter (fun i : Fin ℓ ↦ ¬ H' i.castSucc < H' i.succ)
    have hcard_sum : S_lt.card + S_eq.card = ℓ := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin ℓ))) (fun i : Fin ℓ ↦ H' i.castSucc < H' i.succ)
      simpa [S_lt, S_eq] using h
    have hS_eq_prop : ∀ i : S_eq, H' i.1.castSucc = H' i.1.succ := fun i ↦
      le_antisymm (hH'_mono Fin.castSucc_lt_succ.le)
        (le_of_not_gt (Finset.mem_filter.mp i.2).2)
    have hS_lt_bound : (S_lt.card : WithBot ℕ∞) ≤ ringKrullDim V := by
      rw [V.ringKrullDim_eq_orderKrullDim_convexSubgroup]
      exact card_lt_steps_le_orderKrullDim H' hH'_mono
    -- Choose `γ i ∈ s i.succ \ s i.castSucc` and a field unit `u i : Lˣ` with value `γ i`.
    have hex_γ : ∀ i : S_eq, ∃ γ : (W.ValueGroup)ˣ, γ ∈ s i.1.succ ∧ γ ∉ s i.1.castSucc := by
      intro i
      have hlt : s i.1.castSucc < s i.1.succ := s.step i.1
      by_contra! hsub
      exact hlt.not_ge hsub
    choose γ hγ_mem hγ_notMem using hex_γ
    choose u hu using fun i : S_eq ↦ exists_units_val_eq W (γ i)
    have hnot_range : ∀ a : S_eq → ℤ, a ≠ 0 → (∏ i : S_eq, γ i ^ a i) ∉ Set.range j := by
      intro a ha ⟨δ, hδ⟩
      have hex_ne : ∃ i : S_eq, a i ≠ 0 := Function.ne_iff.mp ha
      let supp : Finset S_eq := Finset.univ.filter (fun i : S_eq ↦ a i ≠ 0)
      have hsupp_ne : supp.Nonempty :=
        let ⟨i₀, hi₀⟩ := hex_ne
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      let imax : S_eq := supp.max' hsupp_ne
      have himax_supp : imax ∈ supp := Finset.max'_mem supp hsupp_ne
      have haimax : a imax ≠ 0 := (Finset.mem_filter.mp himax_supp).2
      have hprod_supp : (∏ i : S_eq, γ i ^ a i) = ∏ i ∈ supp, γ i ^ a i := by
        symm
        refine Finset.prod_subset (Finset.subset_univ supp) fun i _ hi ↦ ?_
        have hai0 : a i = 0 := not_not.mp fun hne ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [hai0, zpow_zero]
      rw [hprod_supp, ← Finset.mul_prod_erase supp (fun i ↦ γ i ^ a i) himax_supp] at hδ
      set pLow : (W.ValueGroup)ˣ := ∏ i ∈ supp.erase imax, γ i ^ a i
      have hpLow_mem : pLow ∈ s imax.1.castSucc := by
        rw [← TauCeti.ConvexSubgroup.mem_toSubgroup]
        refine Subgroup.prod_mem _ fun i hi ↦ ?_
        have hi_lt : i < imax := lt_of_le_of_ne
          (Finset.le_max' supp i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
        have hstep_le : i.1.succ ≤ imax.1.castSucc :=
          show (i.1 : Fin ℓ) < imax.1 from hi_lt
        exact Subgroup.zpow_mem _ (s.monotone hstep_le (hγ_mem i)) (a i)
      have hjδ_succ : j δ ∈ s imax.1.succ := by
        rw [hδ]
        exact MulMemClass.mul_mem (zpow_mem (hγ_mem imax) (a imax))
          (s.monotone Fin.castSucc_lt_succ.le hpLow_mem)
      have hjδ_cast : j δ ∈ s imax.1.castSucc := by
        have hmem_succ : δ ∈ H' imax.1.succ :=
          TauCeti.ConvexSubgroup.mem_comap (f := jo).mpr hjδ_succ
        rw [← hS_eq_prop imax] at hmem_succ
        exact TauCeti.ConvexSubgroup.mem_comap (f := jo).mp hmem_succ
      have hzpow_mem : γ imax ^ a imax ∈ s imax.1.castSucc := by
        have heq : γ imax ^ a imax = j δ * pLow⁻¹ := eq_mul_inv_of_mul_eq hδ.symm
        rw [heq]
        exact MulMemClass.mul_mem hjδ_cast (inv_mem hpLow_mem)
      exact hγ_notMem imax (mem_convexSubgroup_of_zpow_mem haimax hzpow_mem)
    have halg : AlgebraicIndependent K (fun i : S_eq ↦ (u i : L)) :=
      algebraicIndependent_of_zpow_prod_notMem_range W γ u hu hnot_range
    have hS_eq_trdeg : (S_eq.card : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg K L) := by
      have hcard_le := OrderHomClass.mono Cardinal.toENat halg.lift_cardinalMk_le_trdeg
      simpa [Cardinal.toENat_lift] using hcard_le
    calc
      (s.length : WithBot ℕ∞)
          = ((S_lt.card + S_eq.card : ℕ) : WithBot ℕ∞) := by rw [hcard_sum]
      _ = (S_lt.card : WithBot ℕ∞) + ((S_eq.card : ℕ∞) : WithBot ℕ∞) := by norm_cast
      _ ≤ ringKrullDim V + (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞) :=
        add_le_add hS_lt_bound (WithBot.coe_le_coe.mpr hS_eq_trdeg)
  · have haleph : Cardinal.aleph0 ≤ Algebra.trdeg K L :=
      not_lt.mp (finTrdeg_iff_trdeg.not.mp hfin)
    have htop : Cardinal.toENat (Algebra.trdeg K L) = ⊤ :=
      Cardinal.toENat_eq_top.mpr haleph
    have hV_ne_bot : ringKrullDim V ≠ ⊥ := Order.krullDim_ne_bot_iff.mpr inferInstance
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hV_ne_bot
    rw [htop, ← hd, ← WithBot.coe_add, add_top, WithBot.coe_top]
    exact _root_.le_top

end RelativeTranscendenceBound

end ValuationSubring

namespace Ring

section TranscendenceBounds

/-- For any commutative `k`-algebra `T` over a field `k` mapped compatibly into a field `M`,
`Ring.valuativeDimIn T M ≤ (Algebra.trdeg k M).toENat`. -/
theorem valuativeDimIn_le_trdeg (k T M : Type*) [Field k] [CommRing T] [Algebra k T]
    [Field M] [Algebra k M] [Algebra T M] [IsScalarTower k T M] :
    valuativeDimIn T M ≤ (Cardinal.toENat (Algebra.trdeg k M) : WithBot ℕ∞) := by
  rw [valuativeDimIn_le_iff]
  intro W hWT
  have hWk : W.comap (algebraMap k M) = ⊤ := by
    ext c
    simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true,
      IsScalarTower.algebraMap_apply k T M]
    exact hWT ⟨algebraMap k T c, rfl⟩
  have hbound := W.ringKrullDim_le_comap_add_trdeg (K := k)
  rw [hWk, ringKrullDim_eq_zero_of_field, zero_add] at hbound
  exact hbound

/-- For any integral domain `T` over a field `k` with fraction field `M` (`[IsFractionRing T M]`),
`Ring.valuativeDim T ≤ (Algebra.trdeg k M).toENat`. -/
theorem valuativeDim_le_trdeg (k T M : Type*) [Field k] [CommRing T] [IsDomain T] [Algebra k T]
    [Field M] [Algebra k M] [Algebra T M] [IsScalarTower k T M] [IsFractionRing T M] :
    valuativeDim T ≤ (Cardinal.toENat (Algebra.trdeg k M) : WithBot ℕ∞) := by
  rw [← valuativeDimIn_eq_valuativeDim (D := T) (K := M)]
  exact valuativeDimIn_le_trdeg k T M

/-- Every integral domain `T` over a field `k` with fraction field `M` (`[IsFractionRing T M]`,
without finite-generation or Noetherian assumptions) satisfies
`ringKrullDim T ≤ (Algebra.trdeg k M).toENat`. -/
theorem ringKrullDim_le_trdeg (k T M : Type*) [Field k] [CommRing T] [IsDomain T] [Algebra k T]
    [Field M] [Algebra k M] [Algebra T M] [IsScalarTower k T M] [IsFractionRing T M] :
    ringKrullDim T ≤ (Cardinal.toENat (Algebra.trdeg k M) : WithBot ℕ∞) :=
  (ringKrullDim_le_valuativeDim T).trans (valuativeDim_le_trdeg k T M)

/-- Finite transcendence degree specialization: if `T` is an integral domain over a field `k` with
fraction field `M` satisfying `Algebra.trdeg k M = n`, then `ringKrullDim T ≤ n`. -/
theorem ringKrullDim_le_trdeg_of_eq_natCast {k T M : Type*} [Field k] [CommRing T] [IsDomain T]
    [Algebra k T] [Field M] [Algebra k M] [Algebra T M] [IsScalarTower k T M]
    [IsFractionRing T M] {n : ℕ} (h : Algebra.trdeg k M = n) :
    ringKrullDim T ≤ n := by
  simpa [h] using ringKrullDim_le_trdeg k T M

end TranscendenceBounds

end Ring

/-! ### 4. Arnold's polynomial valuative dimension formula and concrete benchmarks -/

namespace Polynomial

private theorem exists_mul_C_eq_map_of_isFractionRing {R K : Type*} [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (f : K[X]) :
    ∃ (s : R⁰) (f' : R[X]), f'.map (algebraMap R K) = C (algebraMap R K s) * f := by
  classical
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ (f.support.image f.coeff)
  have hmem : ∀ i ∈ f.support, ∃ r : R, algebraMap R K r = s • f.coeff i := fun i hi ↦
    hs (f.coeff i) (Finset.mem_image_of_mem f.coeff hi)
  choose r hr using hmem
  let f' : R[X] := ∑ i ∈ f.support, monomial i (if hi : i ∈ f.support then r i hi else 0)
  have hcoeff : ∀ n : ℕ, f'.coeff n = if hn : n ∈ f.support then r n hn else 0 := by
    intro n
    change (lcoeff R n) (∑ i ∈ f.support, monomial i (if hi : i ∈ f.support then r i hi else 0)) = _
    rw [map_sum]
    simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hn : n ∈ f.support
    · simp [hn]
    · simp [hn]
  refine ⟨s, f', ?_⟩
  ext n
  rw [coeff_map, coeff_C_mul, hcoeff]
  by_cases hn : n ∈ f.support
  · rw [dite_eq_left hn, hr n hn, Submonoid.smul_def, Algebra.smul_def]
  · rw [dite_eq_right hn, map_zero, notMem_support_iff.mp hn, mul_zero]

/-- **Arnold's polynomial valuative dimension formula**: for every integral domain `D`,
`Ring.valuativeDim D[X] = Ring.valuativeDim D + 1`. -/
@[simp]
theorem valuativeDim_eq (D : Type*) [CommRing D] [IsDomain D] :
    Ring.valuativeDim D[X] = Ring.valuativeDim D + 1 := by
  let K := FractionRing D
  let M := FractionRing K[X]
  let φDX : D[X] →+* M := (algebraMap K[X] M).comp (mapRingHom (algebraMap D K))
  let _ : Algebra D[X] M := φDX.toAlgebra
  have hφDX_inj : Function.Injective (algebraMap D[X] M) :=
    (IsFractionRing.injective K[X] M).comp
      (Polynomial.map_injective _ (IsFractionRing.injective D K))
  have _ : FaithfulSMul D[X] M := (faithfulSMul_iff_algebraMap_injective D[X] M).mpr hφDX_inj
  have _ : IsFractionRing D[X] M := by
    refine IsFractionRing.of_field D[X] M fun z ↦ ?_
    obtain ⟨⟨f, g⟩, hz⟩ := IsLocalization.surj K[X]⁰ z
    obtain ⟨sf, f', hf'⟩ := exists_mul_C_eq_map_of_isFractionRing (R := D) (K := K) f
    obtain ⟨sg, g', hg'⟩ := exists_mul_C_eq_map_of_isFractionRing (R := D) (K := K) g.1
    refine ⟨C (sg : D) * f', C (sf : D) * g', ?_⟩
    have hg0 : g.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp g.2
    have hsf0 : algebraMap D K sf ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp sf.2)
    have hsg0 : algebraMap D K sg ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp sg.2)
    have hnum : algebraMap D[X] M (C (sg : D) * f') =
        algebraMap K[X] M (C (algebraMap D K sf) * C (algebraMap D K sg)) *
          algebraMap K[X] M f := by
      change algebraMap K[X] M ((C (sg : D) * f').map (algebraMap D K)) = _
      rw [Polynomial.map_mul, map_C, hf', ← mul_assoc,
        mul_comm (C (algebraMap D K sg)) (C (algebraMap D K sf)), map_mul]
    have hden : algebraMap D[X] M (C (sf : D) * g') =
        algebraMap K[X] M (C (algebraMap D K sf) * C (algebraMap D K sg)) *
          algebraMap K[X] M g.1 := by
      change algebraMap K[X] M ((C (sf : D) * g').map (algebraMap D K)) = _
      rw [Polynomial.map_mul, map_C, hg', ← mul_assoc, map_mul]
    have hc_ne : algebraMap K[X] M (C (algebraMap D K sf) * C (algebraMap D K sg)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] M)).mpr
        (mul_ne_zero (C_ne_zero.mpr hsf0) (C_ne_zero.mpr hsg0))
    have hgM_ne : algebraMap K[X] M g.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] M)).mpr hg0
    rw [hnum, hden, mul_div_mul_left _ _ hc_ne, eq_div_iff hgM_ne]
    exact hz
  have _ : Algebra.IsAlgebraic K[X] M := ⟨fun z ↦ by
    obtain ⟨⟨f, g⟩, hz⟩ := IsLocalization.surj K[X]⁰ z
    refine ⟨C g.1 * X - C f, fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp g.2 ?_, ?_⟩
    · have h1 := congrArg (fun q : (K[X])[X] ↦ q.coeff 1) h0
      rw [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero,
        sub_zero, coeff_zero] at h1
      exact h1
    · rw [map_sub, map_mul, aeval_C, aeval_X, aeval_C, mul_comm, hz, sub_self]⟩
  have htrdeg : Algebra.trdeg K M = 1 := by
    have hadd := trdeg_add_eq K K[X] (A := M)
    rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero_iff.mpr inferInstance, add_zero] at hadd
    exact hadd.symm
  rw [← Ring.valuativeDimIn_eq_valuativeDim (D := D[X]) (K := M), Ring.valuativeDim_def]
  refine le_antisymm ?_ ?_
  · rw [Ring.valuativeDimIn_le_iff]
    intro W hW
    have hWK : (algebraMap D K).range ≤ (W.comap (algebraMap K M)).toSubring := by
      rintro _ ⟨d, rfl⟩
      rw [ValuationSubring.mem_toSubring, ValuationSubring.mem_comap,
        IsScalarTower.algebraMap_apply K K[X] M]
      have heq : algebraMap K[X] M (algebraMap K K[X] (algebraMap D K d)) =
          algebraMap D[X] M (C d) := by
        change algebraMap K[X] M (C (algebraMap D K d)) =
          algebraMap K[X] M ((C d).map (algebraMap D K))
        rw [map_C]
      rw [heq]
      exact hW ⟨C d, rfl⟩
    have hbound := W.ringKrullDim_le_comap_add_trdeg (K := K)
    rw [htrdeg, map_one] at hbound
    exact hbound.trans (add_le_add (Ring.le_valuativeDimIn _ hWK) le_rfl)
  · suffices ∀ V : ValuationSubring K, (algebraMap D K).range ≤ V.toSubring →
        ringKrullDim V + 1 ≤ Ring.valuativeDimIn D[X] M by
      have hsup : ⨆ V : {V : ValuationSubring K // (algebraMap D K).range ≤ V.toSubring},
          (ringKrullDim V.1 + 1) ≤ Ring.valuativeDimIn D[X] M :=
        iSup_le fun V ↦ this V.1 V.2
      refine le_trans ?_ hsup
      rw [Ring.valuativeDimIn_def]
      by_cases htop : (⨆ V : {V : ValuationSubring K // (algebraMap D K).range ≤ V.toSubring},
          ringKrullDim V.1) = ⊤
      · rw [htop, ← WithBot.coe_top, ← WithBot.coe_one, ← WithBot.coe_add, top_add,
          WithBot.coe_top, top_le_iff, ENat.WithBot.eq_top_iff_forall_ge]
        rw [ENat.WithBot.eq_top_iff_forall_ge] at htop
        intro n
        obtain ⟨V, hV⟩ := lt_iSup_iff.mp (lt_of_lt_of_le (WithBot.coe_lt_coe.mpr
          (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))) (htop (n + 1)))
        have hnV : (n : WithBot ℕ∞) ≤ ringKrullDim V.1 + 1 := by
          have hne_bot : ringKrullDim V.1 ≠ ⊥ := Order.krullDim_ne_bot_iff.mpr inferInstance
          obtain ⟨dV, hdV⟩ := WithBot.ne_bot_iff_exists.mp hne_bot
          rw [← hdV] at hV ⊢
          rw [← WithBot.coe_one, ← WithBot.coe_add]
          exact le_of_lt (lt_of_lt_of_le hV (WithBot.coe_le_coe.mpr le_self_add))
        exact hnV.trans
          (le_iSup (fun W : {V : ValuationSubring K // _} ↦ ringKrullDim W.1 + 1) V)
      · obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (Ring.valuativeDimIn_ne_bot D K)
        rw [Ring.valuativeDimIn_def] at hd
        have hd_ne_top : d ≠ ⊤ := fun h ↦ htop (hd ▸ h ▸ rfl)
        lift d to ℕ using hd_ne_top
        have hex : ∃ V : {V : ValuationSubring K // (algebraMap D K).range ≤ V.toSubring},
            ringKrullDim V.1 = d := by
          cases d with
          | zero =>
            exact ⟨⟨⊤, show (algebraMap D K).range ≤ (⊤ : Subring K) from le_top⟩, by simp⟩
          | succ m =>
            have hlt : (m : WithBot ℕ∞) <
                ⨆ V : {V : ValuationSubring K // (algebraMap D K).range ≤ V.toSubring},
                  ringKrullDim V.1 := by
              rw [← hd]
              exact_mod_cast Nat.lt_succ_self m
            obtain ⟨V, hV⟩ := lt_iSup_iff.mp hlt
            refine ⟨V, le_antisymm ?_ ?_⟩
            · have := le_iSup (fun W : {V : ValuationSubring K // _} ↦ ringKrullDim W.1) V
              rwa [← hd] at this
            · have hne_bot : ringKrullDim V.1 ≠ ⊥ := Order.krullDim_ne_bot_iff.mpr inferInstance
              lift ringKrullDim V.1 to ℕ∞ using hne_bot with c hc
              have hle_c : c ≤ (m + 1 : ℕ) := by
                have := le_iSup (fun W : {V : ValuationSubring K // _} ↦ ringKrullDim W.1) V
                rw [← hd, ← hc] at this
                exact WithBot.coe_le_coe.mp this
              lift c to ℕ using (lt_of_le_of_lt hle_c (ENat.natCast_lt_top _)).ne
              norm_cast at hV ⊢
        obtain ⟨V, hV⟩ := hex
        have hV' : ((d : ℕ∞) : WithBot ℕ∞) = ringKrullDim V.1 := hV.symm
        rw [← hd, hV']
        exact le_iSup (fun W : {V : ValuationSubring K // _} ↦ ringKrullDim W.1 + 1) V
    intro V hVD
    let φVX : V[X] →+* M := (algebraMap K[X] M).comp (mapRingHom V.subtype)
    let _ : Algebra V[X] M := φVX.toAlgebra
    have hφVX_inj : Function.Injective (algebraMap V[X] M) :=
      (IsFractionRing.injective K[X] M).comp (Polynomial.map_injective _ V.subtype_injective)
    have _ : FaithfulSMul V[X] M := (faithfulSMul_iff_algebraMap_injective V[X] M).mpr hφVX_inj
    have hsub : (algebraMap D[X] M).range ≤ (algebraMap V[X] M).range := by
      rintro _ ⟨p, rfl⟩
      let liftD : D →+* V := (algebraMap D K).codRestrict V.toSubring fun d ↦ hVD ⟨d, rfl⟩
      refine ⟨p.map liftD, ?_⟩
      change algebraMap K[X] M ((p.map liftD).map V.subtype) =
        algebraMap K[X] M (p.map (algebraMap D K))
      rw [Polynomial.map_map]
      rfl
    have hV_le : Ring.valuativeDimIn V[X] M ≤ Ring.valuativeDimIn D[X] M := by
      rw [Ring.valuativeDimIn_le_iff]
      intro W hW
      exact Ring.le_valuativeDimIn W (hsub.trans hW)
    calc
      ringKrullDim V + 1 = ringKrullDim V[X] := (ValuationRing.ringKrullDim_polynomial V).symm
      _ ≤ Ring.valuativeDimIn V[X] M := Ring.ringKrullDim_le_valuativeDimIn V[X] M
      _ ≤ Ring.valuativeDimIn D[X] M := hV_le

end Polynomial

namespace MvPolynomial

private theorem valuativeDim_fin (D : Type*) [CommRing D] [IsDomain D] :
    ∀ n : ℕ, Ring.valuativeDim (MvPolynomial (Fin n) D) = Ring.valuativeDim D + n
  | 0 => by
    rw [(MvPolynomial.isEmptyAlgEquiv D (Fin 0)).toRingEquiv.valuativeDim_eq,
      Nat.cast_zero, add_zero]
  | n + 1 => by
    rw [(MvPolynomial.finSuccEquiv D n).toRingEquiv.valuativeDim_eq,
      Polynomial.valuativeDim_eq, valuativeDim_fin D n, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Over any integral domain `D` and finite index type `σ`, the valuative dimension of the
multivariate polynomial ring `MvPolynomial σ D` equals `Ring.valuativeDim D + Nat.card σ`. -/
theorem valuativeDim_of_finite (D σ : Type*) [CommRing D] [IsDomain D] [Finite σ] :
    Ring.valuativeDim (MvPolynomial σ D) = Ring.valuativeDim D + (Nat.card σ : WithBot ℕ∞) := by
  cases nonempty_fintype σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  rw [Nat.card_eq_fintype_card, (MvPolynomial.renameEquiv D e).toRingEquiv.valuativeDim_eq,
    valuativeDim_fin D (Fintype.card σ)]

end MvPolynomial

namespace Ring

/-- The valuative dimension of `ℤ` equals `1`. -/
@[simp]
theorem valuativeDim_int : valuativeDim ℤ = 1 := by
  have hdimZ : ringKrullDim ℤ = 1 := IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField
  refine le_antisymm ?_ ?_
  · rw [← valuativeDimIn_eq_valuativeDim (D := ℤ) (K := ℚ), valuativeDimIn_le_iff]
    intro W _
    have hstrict : StrictMono (PrimeSpectrum.comap (Int.castRingHom W)) := by
      intro P₁ P₂ hlt
      refine (Ideal.comap_mono hlt.le).lt_of_ne fun heq ↦ hlt.ne (PrimeSpectrum.ext ?_)
      ext w
      let q : ℚ := (w : ℚ)
      let a : ℤ := q.num
      let b : ℤ := q.den
      have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
      obtain ⟨u, v, huv⟩ := hcop
      have haw : (a : W) = w * (b : W) := by
        apply Subtype.ext
        change (a : ℚ) = q * (b : ℚ)
        exact (Rat.mul_den_eq_num q).symm
      have hb_unit : IsUnit (b : W) := by
        refine isUnit_iff_exists_inv.mpr ⟨(u : W) * w + (v : W), ?_⟩
        calc
          (b : W) * ((u : W) * w + (v : W))
              = (u : W) * (w * (b : W)) + (v : W) * (b : W) := by ring
          _ = (u : W) * (a : W) + (v : W) * (b : W) := by rw [← haw]
          _ = ((u * a + v * b : ℤ) : W) := by push_cast; ring
          _ = 1 := by rw [huv, Int.cast_one]
      have hmem : ∀ I : Ideal W, w ∈ I ↔ a ∈ I.comap (Int.castRingHom W) := by
        intro I
        rw [Ideal.mem_comap, eq_intCast, haw]
        exact ⟨fun hw ↦ I.mul_mem_right (b : W) hw, fun hwb ↦ by
          obtain ⟨binv, hbinv⟩ := isUnit_iff_exists_inv.mp hb_unit
          have := I.mul_mem_right binv hwb
          rwa [mul_assoc, hbinv, mul_one] at this⟩
      rw [hmem P₁.asIdeal, hmem P₂.asIdeal, heq]
    exact (Order.krullDim_le_of_strictMono _ hstrict).trans_eq hdimZ
  · rw [← hdimZ]
    exact ringKrullDim_le_valuativeDim ℤ

/-- Over any field `k` and integer `n : ℕ`, the multivariate polynomial ring
`MvPolynomial (Fin n) k` has valuative dimension `n`. -/
@[simp]
theorem valuativeDim_mvPolynomial_of_field (k : Type*) [Field k] (n : ℕ) :
    valuativeDim (MvPolynomial (Fin n) k) = n := by
  simp [MvPolynomial.valuativeDim_of_finite]

end Ring

namespace ValuationRing

/-- On Seidenberg's non-Noetherian one-dimensional local domain `seidenbergSubring k`,
the valuative dimension is at least `2` (`2 ≤ Ring.valuativeDim (seidenbergSubring k)`). -/
theorem two_le_valuativeDim_seidenbergSubring (k : Type*) [Field k] :
    2 ≤ Ring.valuativeDim (seidenbergSubring k) := by
  have hpoly : (3 : WithBot ℕ∞) ≤ Ring.valuativeDim (seidenbergSubring k) + 1 := by
    calc
      (3 : WithBot ℕ∞) = ringKrullDim (seidenbergSubring k)[X] :=
        (ringKrullDim_polynomial_seidenbergSubring k).symm
      _ ≤ Ring.valuativeDim (seidenbergSubring k)[X] :=
        Ring.ringKrullDim_le_valuativeDim (seidenbergSubring k)[X]
      _ = Ring.valuativeDim (seidenbergSubring k) + 1 :=
        Polynomial.valuativeDim_eq (seidenbergSubring k)
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (Ring.valuativeDim_ne_bot (seidenbergSubring k))
  rw [← hd, ← WithBot.coe_one, ← WithBot.coe_add] at hpoly
  have hd3 : (3 : ℕ∞) ≤ d + 1 := WithBot.coe_le_coe.mp hpoly
  rw [← hd]
  refine WithBot.coe_le_coe.mpr ?_
  by_cases htop : d = ⊤
  · rw [htop]
    exact le_top
  · lift d to ℕ using htop
    norm_cast at hd3 ⊢
    omega

/-- Seidenberg's domain `seidenbergSubring k` strictly separates Krull dimension from valuative
dimension (`ringKrullDim (seidenbergSubring k) < Ring.valuativeDim (seidenbergSubring k)`). -/
theorem ringKrullDim_lt_valuativeDim_seidenbergSubring (k : Type*) [Field k] :
    ringKrullDim (seidenbergSubring k) < Ring.valuativeDim (seidenbergSubring k) := by
  rw [ringKrullDim_seidenbergSubring k]
  exact lt_of_lt_of_le (by decide : (1 : WithBot ℕ∞) < 2)
    (two_le_valuativeDim_seidenbergSubring k)

end ValuationRing
