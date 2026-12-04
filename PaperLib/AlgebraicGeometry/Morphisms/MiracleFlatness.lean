/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Normal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay

import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Global Miracle Flatness, Closed-Point Quasi-Finiteness, and Proper Finite Flat Morphisms

This module develops global scheme-theoretic miracle flatness in arbitrary dimension, closed-point
and rational-point fiber criteria for local quasi-finiteness, and the combined dominance,
surjectivity, finiteness, and flatness theorem for proper morphisms of equal dimension with finite
fibers (Stacks Project 00R4; Hartshorne III, Exercise 9.3(a)).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.flat_of_isCohenMacaulay_of_locallyQuasiFinite`:
  global scheme-theoretic miracle flatness in arbitrary dimension for a dominant locally
  quasi-finite morphism locally of finite type from a Cohen–Macaulay integral scheme to a
  regular integral scheme.
* `AlgebraicGeometry.Scheme.Hom.flat_of_isCohenMacaulay_of_locallyQuasiFinite_of_stalks`:
  stalkwise variant taking `[IsLocallyNoetherian Y]` and
  `[∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]`.
* `AlgebraicGeometry.locallyQuasiFinite_of_finite_preimage_singleton`:
  a morphism locally of finite type with finite topological fibers is locally quasi-finite.
* `AlgebraicGeometry.locallyQuasiFinite_of_finite_preimage_closedPoints`:
  a morphism locally of finite type into a Jacobson scheme whose fibers over closed points are
  finite is locally quasi-finite.
* `AlgebraicGeometry.locallyQuasiFinite_of_finite_preimage_closedPoints_over_field`:
  specialization over a field `K`, assuming `Y` is locally of finite type over `Spec K`.
* `AlgebraicGeometry.locallyQuasiFinite_of_finite_preimage_ratPoints`:
  over an algebraically closed field `K`, a morphism `f : X ⟶ Y` locally of finite type into a
  locally finite-type `K`-scheme whose fibers over all `K`-rational points of `Y` are finite is
  locally quasi-finite.
* `AlgebraicGeometry.Scheme.Hom.isDominant_and_surjective_of_isProper_of_locallyQuasiFinite`:
  a proper locally quasi-finite morphism between integral schemes of equal finite topological
  Krull dimension is dominant and surjective.
* `AlgebraicGeometry.Scheme.Hom.isFinite_and_flat_of_isProper_of_finite_fibers`:
  a proper morphism between integral schemes of equal finite Krull dimension, with Cohen–Macaulay
  source, regular target, and finite fibers, is finite, flat, and surjective.
* `AlgebraicGeometry.Scheme.Hom.isFinite_and_flat_of_isProper_of_finite_closed_fibers`:
  closed-point fiber version over a Jacobson target.
* `AlgebraicGeometry.Scheme.Hom.isFinite_and_flat_of_isProper_of_finite_closed_fibers_over_field`:
  closed-point fiber version over a field `K`.
* `AlgebraicGeometry.Scheme.Hom.isFinite_and_flat_of_isProper_of_finite_rat_fibers`:
  `K`-rational-point fiber version over an algebraically closed field `K`.
* `AlgebraicGeometry.miracleFlatness_quadratic_witness`:
  positive non-vacuity witness on `Spec ℚ[X] ⟶ Spec ℚ[X]` (`X ↦ X ^ 2`).
* `AlgebraicGeometry.not_isFinite_projectiveLine_toSpec` and
  `AlgebraicGeometry.not_isFinite_specLocalizationAwayX`:
  sharpness counterexamples showing that dropping finite fibers (`ℙ¹_ℚ ⟶ Spec ℚ`) or
  properness (`Spec ℚ[X, X⁻¹] ⟶ Spec ℚ[X]`) destroys finiteness.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### 1. Global Scheme-Theoretic Miracle Flatness -/

section MiracleFlatness

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Global scheme-theoretic miracle flatness (arbitrary dimension, Stacks 00R4).**
Let `f : X ⟶ Y` be a dominant, locally quasi-finite morphism locally of finite type from an
integral Cohen–Macaulay scheme `X` to a regular scheme `Y`. Then `f` is flat. -/
theorem Scheme.Hom.flat_of_isCohenMacaulay_of_locallyQuasiFinite
    [IsIntegral X] [X.IsCohenMacaulay] [TauCeti.AlgebraicGeometry.IsRegular Y]
    [IsDominant f] [LocallyOfFiniteType f] [LocallyQuasiFinite f] :
    Flat f := by
  refine Flat.of_stalkMap f fun x ↦ ?_
  have hdim : ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) :=
    f.ringKrullDim_stalk_eq_of_locallyQuasiFinite x
  exact f.flat_stalkMap_of_isCohenMacaulay_of_quasiFiniteAt
    (f.quasiFiniteAt x) (Scheme.IsCohenMacaulay.isCohenMacaulay_stalk x) hdim

/-- Stalkwise variant of global miracle flatness when `Y` is locally Noetherian with regular
local rings (equivalent to `TauCeti.AlgebraicGeometry.IsRegular Y`). -/
theorem Scheme.Hom.flat_of_isCohenMacaulay_of_locallyQuasiFinite_of_stalks
    [IsIntegral X] [IsLocallyNoetherian Y] [X.IsCohenMacaulay]
    [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
    [IsDominant f] [LocallyOfFiniteType f] [LocallyQuasiFinite f] :
    Flat f := by
  have : TauCeti.AlgebraicGeometry.IsRegular Y := ⟨fun _ ↦ inferInstance⟩
  exact f.flat_of_isCohenMacaulay_of_locallyQuasiFinite

end MiracleFlatness

/-! ### 2. Finite Fibers and Closed-Point Criteria for Local Quasi-Finiteness -/

section QuasiFiniteCriteria

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A morphism locally of finite type with finite topological fibers is locally quasi-finite. -/
theorem locallyQuasiFinite_of_finite_preimage_singleton
    [LocallyOfFiniteType f] (hf : ∀ y : Y, (f ⁻¹' {y}).Finite) :
    LocallyQuasiFinite f :=
  LocallyQuasiFinite.of_finite_preimage_singleton f hf

/-- **Closed-point fiber criterion for local quasi-finiteness.**
Let `f : X ⟶ Y` be a morphism locally of finite type into a Jacobson scheme `Y`. If the
topological fiber `f ⁻¹' {y}` is finite for every closed point `y` of `Y`, then `f` is locally
quasi-finite. -/
theorem locallyQuasiFinite_of_finite_preimage_closedPoints
    [JacobsonSpace Y] [LocallyOfFiniteType f]
    (hf : ∀ y : Y, IsClosed ({y} : Set Y) → (f ⁻¹' {y}).Finite) :
    LocallyQuasiFinite f := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  have hnonempty : ((f.quasiFiniteLocus : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro huniv
    exact hne (TopologicalSpace.Opens.ext huniv)
  obtain ⟨x, hx_not_qf, hx_cl⟩ :=
    nonempty_inter_closedPoints hnonempty f.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  have hfx_cl : IsClosed ({f x} : Set Y) :=
    f.closedPoints_subset_preimage_closedPoints hx_cl
  have hfin : (f ⁻¹' {f x}).Finite := hf (f x) hfx_cl
  have hfin_fiber : Finite (f.fiber (f x)) := (f.fiberHomeo (f x)).finite_iff.mpr hfin
  have hqf : f.QuasiFiniteAt x :=
    Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  exact hx_not_qf hqf

/-- **Closed-point fiber criterion over a field.**
If `Y` is locally of finite type over `Spec K` for a field `K`, `f : X ⟶ Y` is locally of finite
type, and every closed point of `Y` has finite fiber under `f`, then `f` is locally quasi-finite. -/
theorem locallyQuasiFinite_of_finite_preimage_closedPoints_over_field
    {K : Type u} [Field K] (π : Y ⟶ Spec (.of K)) [LocallyOfFiniteType π]
    [LocallyOfFiniteType f]
    (hf : ∀ y : Y, IsClosed ({y} : Set Y) → (f ⁻¹' {y}).Finite) :
    LocallyQuasiFinite f := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace π
  exact locallyQuasiFinite_of_finite_preimage_closedPoints f hf

/-- **`K`-rational-point fiber criterion over an algebraically closed field.**
Let `K` be an algebraically closed field, `π : Y ⟶ Spec K` locally of finite type, and
`f : X ⟶ Y` locally of finite type. If every `K`-rational point `y : Spec K ⟶ Y` (with
`y ≫ π = 𝟙 (Spec K)`) has finite fiber `f ⁻¹' {y (IsLocalRing.closedPoint K)}`, then `f` is
locally quasi-finite. -/
theorem locallyQuasiFinite_of_finite_preimage_ratPoints
    {K : Type u} [Field K] [IsAlgClosed K] (π : Y ⟶ Spec (.of K)) [LocallyOfFiniteType π]
    [LocallyOfFiniteType f]
    (hf : ∀ (y : Spec (.of K) ⟶ Y), y ≫ π = 𝟙 _ →
      (f ⁻¹' {y (IsLocalRing.closedPoint K)}).Finite) :
    LocallyQuasiFinite f := by
  refine locallyQuasiFinite_of_finite_preimage_closedPoints_over_field f π fun y hy ↦ ?_
  have hpt := hf (pointOfClosedPoint π y hy) (pointOfClosedPoint_comp π y hy)
  have happ : pointOfClosedPoint π y hy (IsLocalRing.closedPoint K) = y :=
    pointOfClosedPoint_apply π y hy (IsLocalRing.closedPoint K)
  rwa [happ] at hpt

end QuasiFiniteCriteria

/-! ### 3. Dominance, Surjectivity, Finiteness, and Flatness of Proper Morphisms -/

section ProperFiniteFlat

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Dominance and surjectivity of proper locally quasi-finite morphisms of equal finite
dimension.** Let `f : X ⟶ Y` be a proper, locally quasi-finite morphism between integral schemes
such that `topologicalKrullDim X = topologicalKrullDim Y` and `topologicalKrullDim Y ≠ ⊤`. Then
`f` is dominant and surjective. -/
theorem Scheme.Hom.isDominant_and_surjective_of_isProper_of_locallyQuasiFinite
    [IsIntegral X] [IsIntegral Y] [IsProper f] [LocallyQuasiFinite f]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y)
    (hfin : topologicalKrullDim Y ≠ ⊤) :
    IsDominant f ∧ Surjective f := by
  have hdom : IsDominant f := by
    by_contra hnd
    have hne : f (genericPoint X) ≠ genericPoint Y := fun h ↦
      hnd (isDominant_iff_genericPoint_eq.mpr h)
    have hlt_gen : f (genericPoint X) < genericPoint Y :=
      lt_of_le_not_ge (le_iff_specializes.mpr (genericPoint_specializes (f (genericPoint X))))
        fun hge ↦ hne (Specializes.antisymm (le_iff_specializes.mp hge)
          (genericPoint_specializes (f (genericPoint X)))).eq
    -- Every strict chain `p` in `X` (for the specialization order) maps via `f.strictMono` to a
    -- strict chain in `Y` whose last element `f p.last ≤ f (genericPoint X) < genericPoint Y`,
    -- so appending `genericPoint Y` gives a strict chain in `Y` of length `p.length + 1`.
    have hle_succ : ∀ x : X, Order.coheight x + 1 ≤ Order.coheight (f x) := by
      intro x
      have hchain : ∀ p : LTSeries X, p.head = x →
          (p.length : ℕ∞) + 1 ≤ Order.coheight (f x) := by
        intro p hp
        let q : LTSeries Y := p.map f f.strictMono
        have hqlast : q.last < genericPoint Y :=
          lt_of_le_of_lt
            (le_iff_specializes.mpr ((genericPoint_specializes p.last).map f.continuous)) hlt_gen
        let q' : LTSeries Y := q.snoc (genericPoint Y) hqlast
        have hq'head : q'.head = f x := by
          simp [q', q, hp]
        have hq'len : (q'.length : ℕ∞) ≤ Order.coheight (f x) :=
          hq'head ▸ Order.length_le_coheight_head (p := q')
        simpa [q', q] using hq'len
      -- Reduce `Order.coheight x + 1 ≤ Order.coheight (f x)` to bounding `Order.coheight x`.
      cases hcf : Order.coheight (f x) with
      | top => exact le_top
      | coe k =>
        have hfx_pos : 0 < k := by
          have hlt_fx : f x < genericPoint Y :=
            lt_of_le_of_lt
              (le_iff_specializes.mpr ((genericPoint_specializes x).map f.continuous)) hlt_gen
          have h1 : (1 : ℕ∞) ≤ Order.coheight (f x) :=
            Order.one_le_iff_pos.mpr (Order.coheight_pos.mpr (not_isMax_iff.mpr ⟨_, hlt_fx⟩))
          rw [hcf] at h1
          exact_mod_cast h1
        have hcx_le : Order.coheight x ≤ ((k - 1 : ℕ) : ℕ∞) := by
          refine Order.coheight_le_iff'.mpr fun p hp ↦ ?_
          have hpk : (p.length : ℕ∞) + 1 ≤ (k : ℕ∞) := hcf ▸ hchain p hp
          have hnat : p.length + 1 ≤ k := by exact_mod_cast hpk
          exact_mod_cast Nat.le_sub_one_of_lt hnat
        calc Order.coheight x + 1
            ≤ ((k - 1 : ℕ) : ℕ∞) + 1 := add_le_add hcx_le le_rfl
          _ = (k : ℕ∞) := by exact_mod_cast Nat.sub_add_cancel hfx_pos
    -- Since `topologicalKrullDim Y ≠ ⊤` and `Y` is nonempty, `topologicalKrullDim Y = (n : ℕ)`.
    have hY_ne_bot : topologicalKrullDim Y ≠ ⊥ := by
      have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim Y :=
        (WithBot.coe_le_coe.mpr zero_le).trans
          (TauCeti.coheight_le_topologicalKrullDim (genericPoint Y))
      exact ne_bot_of_le_ne_bot (by simp) h0
    have hdim_Y_eq : ∃ n : ℕ, topologicalKrullDim Y = (n : WithBot ℕ∞) := by
      cases hY : topologicalKrullDim Y with
      | bot => exact absurd hY hY_ne_bot
      | coe d =>
        cases d with
        | top => exact absurd hY hfin
        | coe n => exact ⟨n, rfl⟩
    obtain ⟨n, hn⟩ := hdim_Y_eq
    have hX_le : ∀ x : X, Order.coheight x + 1 ≤ (n : ℕ∞) := fun x ↦ by
      have hfx_le : (Order.coheight (f x) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
        hn ▸ TauCeti.coheight_le_topologicalKrullDim (f x)
      exact (hle_succ x).trans (WithBot.coe_le_coe.mp hfx_le)
    have hX_lt : ∀ x : X, Order.coheight x < (n : ℕ∞) := fun x ↦ by
      have hx := hX_le x
      cases hcx : Order.coheight x with
      | top => simp [hcx] at hx
      | coe m =>
        rw [hcx] at hx
        exact_mod_cast Nat.lt_of_succ_le (by exact_mod_cast hx)
    have hX_le_pred : topologicalKrullDim X ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
      rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
      refine iSup_le fun x ↦ ?_
      have hx := hX_lt x
      cases hcx : Order.coheight x with
      | top => simp [hcx] at hx
      | coe m =>
        have hmn : m < n := by exact_mod_cast (hcx ▸ hx)
        have hmle : m ≤ n - 1 := Nat.le_sub_one_of_lt hmn
        exact WithBot.coe_le_coe.mpr (by exact_mod_cast hmle)
    have hn_pos : 0 < n := by
      have h0 := hX_lt (genericPoint X)
      exact Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at h0
    have hlt_dim : topologicalKrullDim X < topologicalKrullDim Y := by
      refine hX_le_pred.trans_lt ?_
      rw [hn]
      have hpred_lt : n - 1 < n := Nat.sub_lt hn_pos Nat.one_pos
      exact WithBot.coe_lt_coe.mpr (by exact_mod_cast hpred_lt)
    exact hlt_dim.ne hdim
  have hsurj : Surjective f := by
    rw [surjective_iff, ← Set.range_eq_univ, ← f.isClosedMap.isClosed_range.closure_eq]
    exact hdom.denseRange.closure_eq
  exact ⟨hdom, hsurj⟩

/-- **Hartshorne III, Exercise 9.3(a): proper + equal finite dimension + finite fibers ⇒ finite,
flat, and surjective.**
Let `f : X ⟶ Y` be a proper morphism between integral schemes of equal finite topological Krull
dimension, with `X` Cohen–Macaulay and `Y` regular. If every topological fiber `f ⁻¹' {y}` is
finite, then `f` is finite, flat, and surjective. -/
theorem Scheme.Hom.isFinite_and_flat_of_isProper_of_finite_fibers
    [IsIntegral X] [IsIntegral Y] [X.IsCohenMacaulay] [TauCeti.AlgebraicGeometry.IsRegular Y]
    [IsProper f]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y)
    (hfin : topologicalKrullDim Y ≠ ⊤)
    (hf : ∀ y : Y, (f ⁻¹' {y}).Finite) :
    IsFinite f ∧ Flat f ∧ Surjective f := by
  have : LocallyQuasiFinite f := locallyQuasiFinite_of_finite_preimage_singleton f hf
  obtain ⟨hdom, hsurj⟩ := f.isDominant_and_surjective_of_isProper_of_locallyQuasiFinite hdim hfin
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite f,
    f.flat_of_isCohenMacaulay_of_locallyQuasiFinite, hsurj⟩

/-- Closed-point fiber variant of `isFinite_and_flat_of_isProper_of_finite_fibers` for a Jacobson
target `Y`. -/
theorem Scheme.Hom.isFinite_and_flat_of_isProper_of_finite_closed_fibers
    [IsIntegral X] [IsIntegral Y] [X.IsCohenMacaulay] [TauCeti.AlgebraicGeometry.IsRegular Y]
    [JacobsonSpace Y] [IsProper f]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y)
    (hfin : topologicalKrullDim Y ≠ ⊤)
    (hf : ∀ y : Y, IsClosed ({y} : Set Y) → (f ⁻¹' {y}).Finite) :
    IsFinite f ∧ Flat f ∧ Surjective f := by
  have : LocallyQuasiFinite f := locallyQuasiFinite_of_finite_preimage_closedPoints f hf
  obtain ⟨hdom, hsurj⟩ := f.isDominant_and_surjective_of_isProper_of_locallyQuasiFinite hdim hfin
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite f,
    f.flat_of_isCohenMacaulay_of_locallyQuasiFinite, hsurj⟩

/-- Closed-point fiber variant over a field `K`, assuming `π : Y ⟶ Spec K` is locally of finite
type. -/
theorem Scheme.Hom.isFinite_and_flat_of_isProper_of_finite_closed_fibers_over_field
    {K : Type u} [Field K] (π : Y ⟶ Spec (.of K)) [LocallyOfFiniteType π]
    [IsIntegral X] [IsIntegral Y] [X.IsCohenMacaulay] [TauCeti.AlgebraicGeometry.IsRegular Y]
    [IsProper f]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y)
    (hfin : topologicalKrullDim Y ≠ ⊤)
    (hf : ∀ y : Y, IsClosed ({y} : Set Y) → (f ⁻¹' {y}).Finite) :
    IsFinite f ∧ Flat f ∧ Surjective f := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace π
  exact f.isFinite_and_flat_of_isProper_of_finite_closed_fibers hdim hfin hf

/-- `K`-rational-point fiber variant over an algebraically closed field `K`, assuming
`π : Y ⟶ Spec K` is locally of finite type. -/
theorem Scheme.Hom.isFinite_and_flat_of_isProper_of_finite_rat_fibers
    {K : Type u} [Field K] [IsAlgClosed K] (π : Y ⟶ Spec (.of K)) [LocallyOfFiniteType π]
    [IsIntegral X] [IsIntegral Y] [X.IsCohenMacaulay] [TauCeti.AlgebraicGeometry.IsRegular Y]
    [IsProper f]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y)
    (hfin : topologicalKrullDim Y ≠ ⊤)
    (hf : ∀ (y : Spec (.of K) ⟶ Y), y ≫ π = 𝟙 _ →
      (f ⁻¹' {y (IsLocalRing.closedPoint K)}).Finite) :
    IsFinite f ∧ Flat f ∧ Surjective f := by
  have : LocallyQuasiFinite f := locallyQuasiFinite_of_finite_preimage_ratPoints f π hf
  obtain ⟨hdom, hsurj⟩ := f.isDominant_and_surjective_of_isProper_of_locallyQuasiFinite hdim hfin
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite f,
    f.flat_of_isCohenMacaulay_of_locallyQuasiFinite, hsurj⟩

end ProperFiniteFlat

/-! ### 4. Non-Vacuity Positive Witness and Hypothesis-Sharpness Counterexamples -/

section Witnesses

/-- **Positive non-vacuity witness for global miracle flatness and proper finite flat morphisms.**
The squaring map `Spec ℚ[X] ⟶ Spec ℚ[X]` induced by `X ↦ X ^ 2` satisfies all hypotheses of
`Scheme.Hom.isFinite_and_flat_of_isProper_of_finite_fibers` in positive Krull dimension `1`, and
is finite, flat, and surjective. -/
theorem miracleFlatness_quadratic_witness :
    let φ : CommRingCat.of (Polynomial ℚ) ⟶ CommRingCat.of (Polynomial ℚ) :=
      CommRingCat.ofHom (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ)).toRingHom
    let f : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of (Polynomial ℚ)) := Spec.map φ
    IsIntegral (Spec (.of (Polynomial ℚ))) ∧
      (Spec (.of (Polynomial ℚ))).IsCohenMacaulay ∧
      TauCeti.AlgebraicGeometry.IsRegular (Spec (.of (Polynomial ℚ))) ∧
      topologicalKrullDim (Spec (.of (Polynomial ℚ))) = 1 ∧
      IsProper f ∧ IsFinite f ∧ Flat f ∧ Surjective f := by
  dsimp only
  set φ : CommRingCat.of (Polynomial ℚ) ⟶ CommRingCat.of (Polynomial ℚ) :=
    CommRingCat.ofHom (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ)).toRingHom
  set f : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of (Polynomial ℚ)) := Spec.map φ
  have hreg : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of (Polynomial ℚ))) := inferInstance
  have hcm : (Spec (.of (Polynomial ℚ))).IsCohenMacaulay := inferInstance
  have hint : IsIntegral (Spec (.of (Polynomial ℚ))) := inferInstance
  have hdim : topologicalKrullDim (Spec (.of (Polynomial ℚ))) = 1 := by
    change topologicalKrullDim (PrimeSpectrum (Polynomial ℚ)) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  have hfin_hom : φ.hom.Finite := by
    rw [RingHom.Finite]
    let alg := φ.hom.toAlgebra
    refine @Module.Finite.of_fg_top _ _ _ _ alg.toModule ?_
    refine ⟨{1, Polynomial.X}, ?_⟩
    rw [eq_top_iff]
    intro p _
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      exact @Submodule.add_mem _ _ _ _ alg.toModule _ _ _ (hp trivial) (hq trivial)
    | monomial n a =>
      have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      rcases Nat.mod_two_eq_zero_or_one n with hrem | hrem
      · have hexp : n / 2 * 2 = n := by omega
        have hmon : Polynomial.monomial n a =
            @HSMul.hSMul (Polynomial ℚ) (Polynomial ℚ) (Polynomial ℚ)
              (@instHSMul _ _ alg.toSMul)
              (Polynomial.monomial (n / 2) a) (1 : Polynomial ℚ) := by
          change Polynomial.monomial n a =
            (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ)) (Polynomial.monomial (n / 2) a) * 1
          rw [mul_one, Polynomial.aeval_monomial, Polynomial.algebraMap_eq,
            ← pow_mul, mul_comm 2, hexp, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hmon]
        exact @Submodule.smul_mem _ _ _ _ alg.toModule _ _ _
          (@Submodule.subset_span _ _ _ _ alg.toModule _ _ (by simp))
      · have hexp : 2 * (n / 2) + 1 = n := by omega
        have hmon : Polynomial.monomial n a =
            @HSMul.hSMul (Polynomial ℚ) (Polynomial ℚ) (Polynomial ℚ)
              (@instHSMul _ _ alg.toSMul)
              (Polynomial.monomial (n / 2) a) (Polynomial.X : Polynomial ℚ) := by
          change Polynomial.monomial n a =
            (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ)) (Polynomial.monomial (n / 2) a) *
              Polynomial.X
          rw [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, ← pow_mul,
            mul_assoc, ← pow_succ, hexp, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hmon]
        exact @Submodule.smul_mem _ _ _ _ alg.toModule _ _ _
          (@Submodule.subset_span _ _ _ _ alg.toModule _ _ (by simp))
  have hfin : IsFinite f := (IsFinite.SpecMap_iff φ).mpr hfin_hom
  have hprop : IsProper f := inferInstance
  have hfib : ∀ y : Spec (.of (Polynomial ℚ)), (f ⁻¹' {y}).Finite :=
    f.finite_preimage_singleton
  have hne_top : topologicalKrullDim (Spec (.of (Polynomial ℚ))) ≠ ⊤ := by
    rw [hdim]
    exact fun h ↦ by cases h
  obtain ⟨hfin', hflat, hsurj⟩ :=
    f.isFinite_and_flat_of_isProper_of_finite_fibers rfl hne_top hfib
  exact ⟨hint, hcm, hreg, hdim, hprop, hfin', hflat, hsurj⟩

/-- **Sharpness witness 1 (dropping finite fibers).**
The structural morphism `ℙ¹_ℚ ⟶ Spec ℚ` is proper between regular integral schemes, yet its unique
fiber is infinite and the morphism is not finite. -/
theorem not_isFinite_projectiveLine_toSpec :
    let f : TauCeti.AlgebraicGeometry.projectiveLine ℚ ⟶ Spec (.of ℚ) :=
      TauCeti.AlgebraicGeometry.projectiveLine ℚ ↘ Spec (.of ℚ)
    IsProper f ∧ ¬ IsFinite f := by
  dsimp only
  set f : TauCeti.AlgebraicGeometry.projectiveLine ℚ ⟶ Spec (.of ℚ) :=
    TauCeti.AlgebraicGeometry.projectiveLine ℚ ↘ Spec (.of ℚ)
  have hprop : IsProper f := inferInstance
  refine ⟨hprop, fun hfin ↦ ?_⟩
  have hqf : LocallyQuasiFinite f := inferInstance
  have hle : topologicalKrullDim (TauCeti.AlgebraicGeometry.projectiveLine ℚ) ≤
      topologicalKrullDim (Spec (.of ℚ)) := f.topologicalKrullDim_le
  have hdim_spec : topologicalKrullDim (Spec (.of ℚ)) = 0 := by
    change topologicalKrullDim (PrimeSpectrum ℚ) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  have hdim_line : (1 : WithBot ℕ∞) ≤
      topologicalKrullDim (TauCeti.AlgebraicGeometry.projectiveLine ℚ) := by
    have hchart : topologicalKrullDim (Spec (.of (Polynomial ℚ))) ≤
        topologicalKrullDim (TauCeti.AlgebraicGeometry.projectiveLine ℚ) :=
      (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℚ 0)
        |>.isOpenEmbedding.isInducing.topologicalKrullDim_le
    have hpoly : topologicalKrullDim (Spec (.of (Polynomial ℚ))) = 1 := by
      change topologicalKrullDim (PrimeSpectrum (Polynomial ℚ)) = 1
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
        Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    exact hpoly ▸ hchart
  have h10 : (1 : WithBot ℕ∞) ≤ 0 := hdim_line.trans (hle.trans hdim_spec.le)
  exact absurd h10 (by decide)

/-- **Sharpness witness 2 (dropping properness).**
The open immersion `Spec ℚ[X, X⁻¹] ⟶ Spec ℚ[X]` between regular integral schemes of equal
dimension `1` is dominant, flat, and locally quasi-finite with finite fibers, yet fails properness
and fails finiteness. -/
theorem not_isFinite_specLocalizationAwayX :
    let φ : CommRingCat.of (Polynomial ℚ) ⟶
        CommRingCat.of (Localization.Away (Polynomial.X : Polynomial ℚ)) :=
      CommRingCat.ofHom (algebraMap (Polynomial ℚ)
        (Localization.Away (Polynomial.X : Polynomial ℚ)))
    let f : Spec (.of (Localization.Away (Polynomial.X : Polynomial ℚ))) ⟶
        Spec (.of (Polynomial ℚ)) := Spec.map φ
    LocallyQuasiFinite f ∧ ¬ IsProper f ∧ ¬ IsFinite f := by
  dsimp only
  set φ : CommRingCat.of (Polynomial ℚ) ⟶
      CommRingCat.of (Localization.Away (Polynomial.X : Polynomial ℚ)) :=
    CommRingCat.ofHom (algebraMap (Polynomial ℚ)
      (Localization.Away (Polynomial.X : Polynomial ℚ)))
  set f : Spec (.of (Localization.Away (Polynomial.X : Polynomial ℚ))) ⟶
      Spec (.of (Polynomial ℚ)) := Spec.map φ
  have hqf : LocallyQuasiFinite f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)]
    exact RingHom.quasiFinite_algebraMap.mpr
      (Algebra.QuasiFinite.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial ℚ)))
  have hnot_fin : ¬ IsFinite f := by
    intro hfin
    have hdom : IsDominant f := by
      have hinj : Function.Injective φ.hom :=
        IsLocalization.injective _ (Submonoid.powers_le.mpr
          (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
      exact ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom).mpr fun x hx ↦ by
        have hx0 : x = 0 := hinj (hx.trans (map_zero φ.hom).symm)
        exact hx0 ▸ zero_mem _⟩
    have hsurj : Function.Surjective f := by
      rw [← Set.range_eq_univ, ← f.isClosedMap.isClosed_range.closure_eq]
      exact hdom.denseRange.closure_eq
    let p₀ : PrimeSpectrum (Polynomial ℚ) :=
      ⟨Ideal.span {Polynomial.X}, Ideal.span_singleton_prime Polynomial.X_ne_zero |>.mpr
        Polynomial.prime_X⟩
    obtain ⟨q, hq⟩ := hsurj p₀
    have hX_mem : (Polynomial.X : Polynomial ℚ) ∈ q.asIdeal.comap φ.hom := by
      have : q.asIdeal.comap φ.hom = p₀.asIdeal := congrArg PrimeSpectrum.asIdeal hq
      rw [this]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hunit : IsUnit (φ.hom Polynomial.X) :=
      IsLocalization.map_units (Localization.Away (Polynomial.X : Polynomial ℚ))
        ⟨Polynomial.X, Submonoid.mem_powers _⟩
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hX_mem hunit)
  have hnot_prop : ¬ IsProper f := fun hprop ↦
    hnot_fin (IsFinite.of_isProper_of_locallyQuasiFinite f)
  exact ⟨hqf, hnot_prop, hnot_fin⟩

end Witnesses

end AlgebraicGeometry
