module

public import TauCeti.Geometry.Hodge.InternalHom.Basic
public import TauCeti.Geometry.Hodge.Substructure
public import TauCeti.Geometry.Hodge.Tate.Twist

import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Morphisms of Bidegree $(r, r)$ and $(p, p)$-Hodge Classes

This module develops cast-free bidegree-$(r, r)$ morphisms between pure Hodge structures of
arbitrary weights and real, integral, and rational $(p, p)$-Hodge classes:
1. **Cast-free bidegree-$(r, r)$ morphisms**: `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism`,
   algebraic/categorical closure, `IsMorphism`/`tateTwist` bridges, and `HodgeStructure.TypedHom`.
2. **Internal-Hom, projections, and Weil intertwining**: `conjF` and `piece` shifts, projection
   and Weil intertwining, and `HodgeStructureOn.internalHom` characterizations.
3. **Strictness, subobjects, and typed equivalences**: kernel/image substructures, strictness for
   `F`/`conjF`/`piece`, typed invertibility, `pieceLinearEquiv`, and `hodgeNumber_eq`.
4. **$(p, p)$-Hodge classes**: `realHodgeClasses`, `integralHodgeClasses`, and
   `rationalHodgeClasses`, the single-step $F^p$ criterion in weight $2p$, $\mathbb{Z}(0)$ and
   $\mathbb{Z}(-p)$ representability, polarization positivity, pushforwards, and Tate witnesses.

## Main declarations

* `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism`, `TauCeti.Hodge.HodgeStructure.TypedHom`,
  `TauCeti.Hodge.HodgeStructureOn.isTypedMorphism_zero_iff`,
  `TauCeti.Hodge.HodgeStructureOn.isTypedMorphism_tateTwist_id`.
* `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.map_proj`,
  `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.commutes_weilOperator`,
  `TauCeti.Hodge.HodgeStructureOn.isTypedMorphism_iff_mem_internalHom_piece`,
  `TauCeti.Hodge.HodgeStructureOn.isTypedMorphism_iff_mem_internalHom_F`.
* `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.isSubstructure_ker`,
  `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.isSubstructure_range`,
  `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.range_inf_F`,
  `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.range_inf_conjF`,
  `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.range_inf_piece`,
  `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.symm`,
  `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.pieceLinearEquiv`,
  `TauCeti.Hodge.HodgeStructureOn.IsTypedMorphism.hodgeNumber_eq`.
* `TauCeti.Hodge.HodgeStructureOn.realHodgeClasses`, `TauCeti.Hodge.integralHodgeClasses`,
  `TauCeti.Hodge.rationalHodgeClasses`, `TauCeti.Hodge.typedHomTateZeroEquivIntegralHodgeClasses`,
  `TauCeti.Hodge.homTateNegEquivIntegralHodgeClasses`,
  `TauCeti.Hodge.Polarization.Qint_nonneg_of_mem_integralHodgeClasses`,
  `TauCeti.Hodge.Polarization.Qint_pos_of_mem_integralHodgeClasses`.
-/

public section

namespace TauCeti.Hodge

open IsBaseChange
open scoped ComplexOrder

universe u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂

/-! ### 1–3. Cast-free bidegree-`(r, r)` morphisms, internal Hom, and strictness -/

namespace HodgeStructureOn

section TypedMorphismTheory

variable {W₁ : Type v₁} {W₂ : Type v₂} {W₃ : Type v₃}
variable [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
variable [AddCommGroup W₃] [Module ℂ W₃]
variable {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂} {ω₃ : Conjugation W₃} {n₁ n₂ n₃ : ℤ}

/-- A **typed morphism of pure Hodge structures of bidegree `(r, r)`**: a complex-linear map
shifting weight by `2 * r`, intertwining conjugations, and mapping `F^p` into `F^{p + r}`. -/
structure IsTypedMorphism (r : ℤ) (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (g : W₁ →ₗ[ℂ] W₂) : Prop where
  /-- The target weight shifts the source weight by `2 * r`. -/
  weight_eq : n₂ = n₁ + 2 * r
  /-- The map intertwines the two conjugations. -/
  commutes_conj : ∀ x, g (ω₁.toEquiv x) = ω₂.toEquiv (g x)
  /-- Every step `F^p` of the source Hodge filtration maps into `F^{p + r}` of the target. -/
  map_F_le : ∀ p, (hs₁.F p).map g ≤ hs₂.F (p + r)

-- Kept off `@[simp]` so `IsTypedMorphism` stays atomic for `@[simp] isTypedMorphism_zero_iff`.
/-- Logical characterization of `IsTypedMorphism` by weight shift, conjugation, and filtration. -/
@[grind =] theorem isTypedMorphism_iff (r : ℤ) (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (g : W₁ →ₗ[ℂ] W₂) :
    IsTypedMorphism r hs₁ hs₂ g ↔
      n₂ = n₁ + 2 * r ∧ (∀ x, g (ω₁.toEquiv x) = ω₂.toEquiv (g x)) ∧
        ∀ p, (hs₁.F p).map g ≤ hs₂.F (p + r) :=
  ⟨fun h ↦ ⟨h.weight_eq, h.commutes_conj, h.map_F_le⟩, fun ⟨hw, hc, hF⟩ ↦ ⟨hw, hc, hF⟩⟩

/-- Elementwise filtration characterization of `IsTypedMorphism r hs₁ hs₂ g`. -/
theorem isTypedMorphism_iff_map_mem_F {r : ℤ} {hs₁ : HodgeStructureOn W₁ ω₁ n₁}
    {hs₂ : HodgeStructureOn W₂ ω₂ n₂} {g : W₁ →ₗ[ℂ] W₂} :
    IsTypedMorphism r hs₁ hs₂ g ↔
      n₂ = n₁ + 2 * r ∧ (∀ x, g (ω₁.toEquiv x) = ω₂.toEquiv (g x)) ∧
        ∀ p, ∀ x ∈ hs₁.F p, g x ∈ hs₂.F (p + r) := by
  rw [isTypedMorphism_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun _ ↦ Submodule.map_le_iff_le_comap

namespace IsTypedMorphism

variable {r : ℤ} {hs₁ : HodgeStructureOn W₁ ω₁ n₁} {hs₂ : HodgeStructureOn W₂ ω₂ n₂}
variable {g : W₁ →ₗ[ℂ] W₂}

/-- Elementwise form of filtration shift under a bidegree-`(r, r)` morphism. -/
theorem map_mem_F (h : IsTypedMorphism r hs₁ hs₂ g) {p : ℤ} {x : W₁} (hx : x ∈ hs₁.F p) :
    g x ∈ hs₂.F (p + r) := h.map_F_le p ⟨x, hx, rfl⟩

/-- The identity map on a pure Hodge structure is a typed morphism of bidegree `(0, 0)`. -/
theorem id (hs : HodgeStructureOn W₁ ω₁ n₁) : IsTypedMorphism 0 hs hs LinearMap.id :=
  ⟨by ring, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Cast-free composition of typed morphisms adds bidegrees across arbitrary weights. -/
theorem comp {r₁ r₂ : ℤ} {hs₃ : HodgeStructureOn W₃ ω₃ n₃} {g' : W₂ →ₗ[ℂ] W₃}
    (h' : IsTypedMorphism r₂ hs₂ hs₃ g') (h : IsTypedMorphism r₁ hs₁ hs₂ g) :
    IsTypedMorphism (r₁ + r₂) hs₁ hs₃ (g' ∘ₗ g) where
  weight_eq := by have := h.weight_eq; have := h'.weight_eq; omega
  commutes_conj x := by
    rw [LinearMap.comp_apply, h.commutes_conj, h'.commutes_conj, LinearMap.comp_apply]
  map_F_le _ := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [LinearMap.comp_apply, add_assoc] using h'.map_mem_F (h.map_mem_F hx)

/-- The zero linear map is a typed morphism of bidegree `(r, r)` when `n₂ = n₁ + 2 * r`. -/
theorem zero (hn : n₂ = n₁ + 2 * r) : IsTypedMorphism r hs₁ hs₂ 0 :=
  ⟨hn, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Typed morphisms of bidegree `(r, r)` are closed under addition. -/
theorem add {g' : W₁ →ₗ[ℂ] W₂} (h : IsTypedMorphism r hs₁ hs₂ g)
    (h' : IsTypedMorphism r hs₁ hs₂ g') : IsTypedMorphism r hs₁ hs₂ (g + g') :=
  ⟨h.weight_eq, fun x ↦ by simp [h.commutes_conj, h'.commutes_conj], fun _ ↦ by
    rintro _ ⟨x, hx, rfl⟩; exact Submodule.add_mem _ (h.map_mem_F hx) (h'.map_mem_F hx)⟩

/-- Typed morphisms of bidegree `(r, r)` are closed under negation. -/
theorem neg (h : IsTypedMorphism r hs₁ hs₂ g) : IsTypedMorphism r hs₁ hs₂ (-g) :=
  ⟨h.weight_eq, fun x ↦ by simp [h.commutes_conj], fun _ ↦ by
    rintro _ ⟨x, hx, rfl⟩; exact Submodule.neg_mem _ (h.map_mem_F hx)⟩

/-- Typed morphisms of bidegree `(r, r)` are closed under subtraction. -/
theorem sub {g' : W₁ →ₗ[ℂ] W₂} (h : IsTypedMorphism r hs₁ hs₂ g)
    (h' : IsTypedMorphism r hs₁ hs₂ g') : IsTypedMorphism r hs₁ hs₂ (g - g') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Typed morphisms of bidegree `(r, r)` are closed under real scalar multiplication. -/
theorem smul_real (c : ℝ) (h : IsTypedMorphism r hs₁ hs₂ g) : IsTypedMorphism r hs₁ hs₂ (c • g) :=
  ⟨h.weight_eq, fun x ↦ by
    simp only [LinearMap.smul_apply, ← Complex.coe_smul, ω₂.toEquiv.map_smulₛₗ,
      Complex.conj_ofReal, h.commutes_conj], fun _ ↦ by
    rintro _ ⟨x, hx, rfl⟩; rw [LinearMap.smul_apply, ← Complex.coe_smul]
    exact Submodule.smul_mem _ _ (h.map_mem_F hx)⟩

/-- A typed morphism of bidegree `(r, r)` shifts the conjugate Hodge filtration by `r`. -/
theorem map_conjF_le (h : IsTypedMorphism r hs₁ hs₂ g) (q : ℤ) :
    (hs₁.conjF q).map g ≤ hs₂.conjF (q + r) := by
  rintro _ ⟨x, hx, rfl⟩; rw [hs₂.mem_conjF_iff, ← h.commutes_conj]
  exact h.map_mem_F ((hs₁.mem_conjF_iff q x).mp hx)

/-- Elementwise form of conjugate filtration shift under a bidegree-`(r, r)` morphism. -/
theorem map_mem_conjF (h : IsTypedMorphism r hs₁ hs₂ g) {q : ℤ} {x : W₁} (hx : x ∈ hs₁.conjF q) :
    g x ∈ hs₂.conjF (q + r) := h.map_conjF_le q ⟨x, hx, rfl⟩

/-- A typed morphism of bidegree `(r, r)` maps `hs₁.piece p` into `hs₂.piece (p + r)`. -/
theorem map_piece_le (h : IsTypedMorphism r hs₁ hs₂ g) (p : ℤ) :
    (hs₁.piece p).map g ≤ hs₂.piece (p + r) := by
  rintro _ ⟨x, hx, rfl⟩
  have hidx : n₂ - (p + r) = n₁ - p + r := by have := h.weight_eq; omega
  rw [hs₂.mem_piece_iff, hidx]
  exact ⟨h.map_mem_F (hs₁.piece_le_F p hx), h.map_mem_conjF (hs₁.piece_le_conjF p hx)⟩

/-- Elementwise form of Hodge component preservation under a bidegree-`(r, r)` morphism. -/
theorem map_mem_piece (h : IsTypedMorphism r hs₁ hs₂ g) {p : ℤ} {x : W₁} (hx : x ∈ hs₁.piece p) :
    g x ∈ hs₂.piece (p + r) := h.map_piece_le p ⟨x, hx, rfl⟩

/-- Linear-map intertwining of Hodge projections: `hs₂.proj (p + r) ∘ₗ g = g ∘ₗ hs₁.proj p`. -/
theorem proj_comp (h : IsTypedMorphism r hs₁ hs₂ g) (p : ℤ) :
    hs₂.proj (p + r) ∘ₗ g = g ∘ₗ hs₁.proj p := by
  refine hs₁.addHom_ext_of_piece fun q x hx ↦ ?_
  have hgx : g x ∈ hs₂.piece (q + r) := h.map_mem_piece hx
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rcases eq_or_ne q p with rfl | hqp
  · rw [hs₁.proj_apply_of_mem hx, hs₂.proj_apply_of_mem hgx]
  · rw [hs₁.proj_apply_eq_zero_of_mem_of_ne hx hqp,
      hs₂.proj_apply_eq_zero_of_mem_of_ne hgx (by omega), map_zero]

/-- Pointwise intertwining of Hodge projections: `g (hs₁.proj p x) = hs₂.proj (p + r) (g x)`. -/
theorem map_proj (h : IsTypedMorphism r hs₁ hs₂ g) (p : ℤ) (x : W₁) :
    g (hs₁.proj p x) = hs₂.proj (p + r) (g x) := (DFunLike.congr_fun (h.proj_comp p) x).symm

/-- Shifted pointwise projection intertwining: `hs₂.proj p (g x) = g (hs₁.proj (p - r) x)`. -/
theorem proj_apply_sub (h : IsTypedMorphism r hs₁ hs₂ g) (p : ℤ) (x : W₁) :
    hs₂.proj p (g x) = g (hs₁.proj (p - r) x) := by
  simpa only [sub_add_cancel] using (h.map_proj (p - r) x).symm

/-- **Weil operator intertwining**: every bidegree-`(r, r)` morphism commutes with the Weil
operators of its source and target. -/
theorem commutes_weilOperator (h : IsTypedMorphism r hs₁ hs₂ g) (x : W₁) :
    g (hs₁.weilOperator x) = hs₂.weilOperator (g x) := by
  refine hs₁.piece_induction_on
    (motive := fun w ↦ g (hs₁.weilOperator w) = hs₂.weilOperator (g w)) x
    (fun p y hy ↦ ?_) fun y z hy hz ↦ by simp only [map_add, hy, hz]
  have hexp : 2 * (p + r) - n₂ = 2 * p - n₁ := by have := h.weight_eq; omega
  rw [hs₁.weilOperator_apply_of_mem hy, map_smul,
    hs₂.weilOperator_apply_of_mem (h.map_mem_piece hy), hexp]

/-- **The kernel of a bidegree-`(r, r)` morphism is a sub-Hodge structure of the source.** -/
theorem isSubstructure_ker (h : IsTypedMorphism r hs₁ hs₂ g) :
    hs₁.IsSubstructure (LinearMap.ker g) := by
  refine isSubstructure_of_proj_mem (fun x hx ↦ ?_) (fun p x hx ↦ ?_) <;>
    rw [LinearMap.mem_ker] at hx ⊢
  · rw [h.commutes_conj, hx, map_zero]
  · rw [h.map_proj, hx, map_zero]

/-- **The image of a bidegree-`(r, r)` morphism is a sub-Hodge structure of the target.** -/
theorem isSubstructure_range (h : IsTypedMorphism r hs₁ hs₂ g) :
    hs₂.IsSubstructure (LinearMap.range g) := by
  refine isSubstructure_of_proj_mem ?_ ?_
  · rintro _ ⟨x, rfl⟩; exact ⟨ω₁.toEquiv x, h.commutes_conj x⟩
  · rintro p _ ⟨x, rfl⟩; rw [h.proj_apply_sub]; exact ⟨hs₁.proj (p - r) x, rfl⟩

/-- **Componentwise strictness**: `range g ⊓ hs₂.piece p = (hs₁.piece (p - r)).map g`. -/
theorem range_inf_piece (h : IsTypedMorphism r hs₁ hs₂ g) (p : ℤ) :
    LinearMap.range g ⊓ hs₂.piece p = (hs₁.piece (p - r)).map g := by
  refine le_antisymm ?_ (le_inf (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)
    (by simpa only [sub_add_cancel] using h.map_piece_le (p - r)))
  rintro y ⟨⟨x, rfl⟩, hy⟩; rw [← hs₂.proj_apply_of_mem hy, h.proj_apply_sub]
  exact Submodule.mem_map_of_mem (hs₁.proj_mem (p - r) x)

/-- **Filtration strictness**: `range g ⊓ hs₂.F p = (hs₁.F (p - r)).map g`. -/
theorem range_inf_F (h : IsTypedMorphism r hs₁ hs₂ g) (p : ℤ) :
    LinearMap.range g ⊓ hs₂.F p = (hs₁.F (p - r)).map g := by
  refine le_antisymm ?_ (le_inf (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)
    (by simpa only [sub_add_cancel] using h.map_F_le (p - r)))
  rintro y ⟨⟨x, rfl⟩, hy⟩; refine hs₂.mem_of_proj_mem fun q ↦ ?_
  rcases lt_or_ge q p with hq | hq
  · rw [hs₂.proj_eq_zero_of_mem_F_of_lt hy hq]; exact Submodule.zero_mem _
  · rw [h.proj_apply_sub]; exact Submodule.mem_map_of_mem
      ((hs₁.F_antitone (by omega : p - r ≤ q - r)) (hs₁.piece_le_F _ (hs₁.proj_mem _ x)))

/-- **Conjugate filtration strictness**: `range g ⊓ hs₂.conjF q = (hs₁.conjF (q - r)).map g`. -/
theorem range_inf_conjF (h : IsTypedMorphism r hs₁ hs₂ g) (q : ℤ) :
    LinearMap.range g ⊓ hs₂.conjF q = (hs₁.conjF (q - r)).map g := by
  have hmap : ((hs₁.F (q - r)).map g).map ω₂.toEquiv.toLinearMap =
      ((hs₁.F (q - r)).map ω₁.toEquiv.toLinearMap).map g := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨ω₁.toEquiv x, ⟨x, hx, rfl⟩, h.commutes_conj x⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨g x, ⟨x, hx, rfl⟩, (h.commutes_conj x).symm⟩
  calc
    LinearMap.range g ⊓ hs₂.conjF q
        = (LinearMap.range g).map ω₂.toEquiv.toLinearMap ⊓
            (hs₂.F q).map ω₂.toEquiv.toLinearMap := by
          rw [h.isSubstructure_range.map_conj, hs₂.conjF_def]
    _ = (LinearMap.range g ⊓ hs₂.F q).map ω₂.toEquiv.toLinearMap :=
          (Submodule.map_inf _ ω₂.toEquiv.injective).symm
    _ = ((hs₁.F (q - r)).map g).map ω₂.toEquiv.toLinearMap := by rw [h.range_inf_F q]
    _ = (hs₁.conjF (q - r)).map g := by rw [hmap, ← hs₁.conjF_def]

/-- **Automatic typed invertibility**: if `e : W₁ ≃ₗ[ℂ] W₂` has bidegree `(r, r)`, then `e.symm`
has bidegree `(-r, -r)`. -/
theorem symm {e : W₁ ≃ₗ[ℂ] W₂} (h : IsTypedMorphism r hs₁ hs₂ e.toLinearMap) :
    IsTypedMorphism (-r) hs₂ hs₁ e.symm.toLinearMap where
  weight_eq := by have := h.weight_eq; omega
  commutes_conj y := by
    simp only [LinearEquiv.coe_coe]; apply e.injective
    rw [e.apply_symm_apply, ← LinearEquiv.coe_coe e, h.commutes_conj, LinearEquiv.coe_coe,
      e.apply_symm_apply]
  map_F_le p := by
    rintro _ ⟨y, hy, rfl⟩; simp only [LinearEquiv.coe_coe]
    have hmem : y ∈ LinearMap.range e.toLinearMap ⊓ hs₂.F p := ⟨⟨e.symm y, by simp⟩, hy⟩
    rw [h.range_inf_F p] at hmem; obtain ⟨x, hx, hxy⟩ := hmem
    have heq : e.symm y = x := e.injective (by simpa using hxy.symm)
    rwa [heq, ← sub_eq_add_neg]

/-- The complex-linear equivalence `hs₁.piece p ≃ₗ[ℂ] hs₂.piece (p + r)` induced by a typed
equivalence of bidegree `(r, r)`. -/
noncomputable def pieceLinearEquiv {e : W₁ ≃ₗ[ℂ] W₂}
    (h : IsTypedMorphism r hs₁ hs₂ e.toLinearMap) (p : ℤ) :
    hs₁.piece p ≃ₗ[ℂ] hs₂.piece (p + r) where
  toFun x := ⟨e x, h.map_mem_piece x.2⟩
  invFun y := ⟨e.symm y,
    by simpa only [LinearEquiv.coe_coe, add_neg_cancel_right] using h.symm.map_mem_piece y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add e (x : W₁) (y : W₁))
  map_smul' c x := Subtype.ext (map_smul e c (x : W₁))

@[simp, grind =] theorem coe_pieceLinearEquiv_apply {e : W₁ ≃ₗ[ℂ] W₂}
    (h : IsTypedMorphism r hs₁ hs₂ e.toLinearMap) (p : ℤ) (x : hs₁.piece p) :
    (h.pieceLinearEquiv p x : W₂) = e x := (rfl)

@[simp, grind =] theorem coe_pieceLinearEquiv_symm_apply {e : W₁ ≃ₗ[ℂ] W₂}
    (h : IsTypedMorphism r hs₁ hs₂ e.toLinearMap) (p : ℤ) (y : hs₂.piece (p + r)) :
    ((h.pieceLinearEquiv p).symm y : W₁) = e.symm y := (rfl)

/-- A linear equivalence of bidegree `(r, r)` shifts Hodge numbers:
`hs₁.hodgeNumber p = hs₂.hodgeNumber (p + r)`. -/
theorem hodgeNumber_eq {e : W₁ ≃ₗ[ℂ] W₂} (h : IsTypedMorphism r hs₁ hs₂ e.toLinearMap) (p : ℤ) :
    hs₁.hodgeNumber p = hs₂.hodgeNumber (p + r) := by
  rw [hs₁.hodgeNumber_def, hs₂.hodgeNumber_def]; exact (h.pieceLinearEquiv p).finrank_eq

end IsTypedMorphism

/-- On equal weights, bidegree-`(0, 0)` typed morphisms coincide with `IsMorphism`. -/
@[simp, grind =] theorem isTypedMorphism_zero_iff {n : ℤ} {hs₁ : HodgeStructureOn W₁ ω₁ n}
    {hs₂ : HodgeStructureOn W₂ ω₂ n} {g : W₁ →ₗ[ℂ] W₂} :
    IsTypedMorphism 0 hs₁ hs₂ g ↔ IsMorphism hs₁ hs₂ g :=
  ⟨fun h ↦ ⟨h.commutes_conj, fun p ↦ by simpa only [add_zero] using h.map_F_le p⟩,
    fun h ↦ ⟨by ring, h.commutes_conj, fun p ↦ by simpa only [add_zero] using h.map_F_le p⟩⟩

/-- Every equal-weight pure Hodge morphism is a typed morphism of bidegree `(0, 0)`. -/
theorem IsMorphism.isTypedMorphism {n : ℤ} {hs₁ : HodgeStructureOn W₁ ω₁ n}
    {hs₂ : HodgeStructureOn W₂ ω₂ n} {g : W₁ →ₗ[ℂ] W₂} (h : IsMorphism hs₁ hs₂ g) :
    IsTypedMorphism 0 hs₁ hs₂ g := isTypedMorphism_zero_iff.mpr h

/-- The identity map has bidegree `(-m, -m)` from `hs` to `hs.tateTwist m`. -/
@[simp] theorem isTypedMorphism_tateTwist_id (hs : HodgeStructureOn W₁ ω₁ n₁) (m : ℤ) :
    IsTypedMorphism (-m) hs (hs.tateTwist m) LinearMap.id :=
  ⟨by ring, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- The identity map has bidegree `(m, m)` from `hs.tateTwist m` to `hs`. -/
@[simp] theorem isTypedMorphism_of_tateTwist_id (hs : HodgeStructureOn W₁ ω₁ n₁) (m : ℤ) :
    IsTypedMorphism m (hs.tateTwist m) hs LinearMap.id :=
  ⟨by ring, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Twisting the target by `m` shifts the bidegree of a typed morphism by `-m`. -/
theorem isTypedMorphism_tateTwist_right_iff (r m : ℤ) (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (g : W₁ →ₗ[ℂ] W₂) :
    IsTypedMorphism (r - m) hs₁ (hs₂.tateTwist m) g ↔ IsTypedMorphism r hs₁ hs₂ g := by
  rw [isTypedMorphism_iff, isTypedMorphism_iff]
  refine ⟨fun ⟨hw, hc, hF⟩ ↦ ⟨by omega, hc, fun p ↦ ?_⟩,
    fun ⟨hw, hc, hF⟩ ↦ ⟨by omega, hc, fun p ↦ ?_⟩⟩
  · simpa only [tateTwist_F, sub_add_cancel, add_assoc] using hF p
  · rw [tateTwist_F, show p + (r - m) + m = p + r by ring]; exact hF p

/-- Twisting the source by `m` shifts the bidegree of a typed morphism by `m`. -/
theorem isTypedMorphism_tateTwist_left_iff (r m : ℤ) (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (g : W₁ →ₗ[ℂ] W₂) :
    IsTypedMorphism (r + m) (hs₁.tateTwist m) hs₂ g ↔ IsTypedMorphism r hs₁ hs₂ g := by
  rw [isTypedMorphism_iff, isTypedMorphism_iff]
  refine ⟨fun ⟨hw, hc, hF⟩ ↦ ⟨by omega, hc, fun p ↦ ?_⟩,
    fun ⟨hw, hc, hF⟩ ↦ ⟨by omega, hc, fun p ↦ ?_⟩⟩
  · have hp := hF (p - m)
    rwa [tateTwist_F, sub_add_cancel, show p - m + (r + m) = p + r by ring] at hp
  · rw [tateTwist_F, show p + (r + m) = p + m + r by ring]; exact hF (p + m)

/-- Characterization of `IsTypedMorphism r hs₁ hs₂ g` via weight shift and target Tate twist. -/
theorem isTypedMorphism_iff_weight_eq_and_tateTwist (r : ℤ) (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) (g : W₁ →ₗ[ℂ] W₂) :
    IsTypedMorphism r hs₁ hs₂ g ↔
      n₂ = n₁ + 2 * r ∧ IsTypedMorphism 0 hs₁ (hs₂.tateTwist r) g := by
  have hiff := isTypedMorphism_tateTwist_right_iff r r hs₁ hs₂ g; rw [sub_self] at hiff
  exact ⟨fun h ↦ ⟨h.weight_eq, hiff.mpr h⟩, fun ⟨_, h⟩ ↦ hiff.mp h⟩

/-- **Internal-Hom filtration characterization**: `g` has bidegree `(r, r)` iff `n₂ = n₁ + 2 * r`,
`g` is conjugation-fixed in `hs₁.internalHom hs₂`, and `g ∈ (hs₁.internalHom hs₂).F r`. -/
theorem isTypedMorphism_iff_mem_internalHom_F {r : ℤ} {hs₁ : HodgeStructureOn W₁ ω₁ n₁}
    {hs₂ : HodgeStructureOn W₂ ω₂ n₂} {g : W₁ →ₗ[ℂ] W₂} :
    IsTypedMorphism r hs₁ hs₂ g ↔
      n₂ = n₁ + 2 * r ∧ (ω₁.internalHom ω₂).toEquiv g = g ∧
        g ∈ (hs₁.internalHom hs₂).F r := by
  rw [isTypedMorphism_iff_map_mem_F, Conjugation.internalHom_toEquiv_eq_self_iff,
    hs₁.mem_internalHom_F_iff hs₂]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun q ↦ ?_
  rw [add_comm r q]

/-- **Internal-Hom component characterization**: `g` has bidegree `(r, r)` iff `n₂ = n₁ + 2 * r`,
`g` is conjugation-fixed in `hs₁.internalHom hs₂`, and `g ∈ (hs₁.internalHom hs₂).piece r`. -/
theorem isTypedMorphism_iff_mem_internalHom_piece {r : ℤ} {hs₁ : HodgeStructureOn W₁ ω₁ n₁}
    {hs₂ : HodgeStructureOn W₂ ω₂ n₂} {g : W₁ →ₗ[ℂ] W₂} :
    IsTypedMorphism r hs₁ hs₂ g ↔
      n₂ = n₁ + 2 * r ∧ (ω₁.internalHom ω₂).toEquiv g = g ∧
        g ∈ (hs₁.internalHom hs₂).piece r := by
  rw [isTypedMorphism_iff_mem_internalHom_F]
  refine and_congr_right fun hw ↦ and_congr_right fun hconj ↦ ?_
  have hidx : n₂ - n₁ - r = r := by omega
  rw [(hs₁.internalHom hs₂).mem_piece_iff_of_conj_eq r hconj, hidx, and_self]

end TypedMorphismTheory

end HodgeStructureOn

/-! ### Bundled integral typed morphisms -/

namespace HodgeStructure

variable {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
variable {W₁ : Type v₁} {W₂ : Type v₂} {W₃ : Type v₃}
variable [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
variable [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
variable [AddCommGroup W₃] [Module ℂ W₃]
variable {ι₁ : V₁ →ₗ[ℤ] W₁} {ι₂ : V₂ →ₗ[ℤ] W₂} {ι₃ : V₃ →ₗ[ℤ] W₃}
variable {h₁ : IsBaseChange ℂ ι₁} {h₂ : IsBaseChange ℂ ι₂} {h₃ : IsBaseChange ℂ ι₃}
variable {n₁ n₂ n₃ : ℤ}

/-- A **bundled integral typed morphism** of bidegree `(r, r)` between integral pure Hodge
structures of weights `n₁` and `n₂`. -/
structure TypedHom (r : ℤ) (hs₁ : HodgeStructure h₁ n₁) (hs₂ : HodgeStructure h₂ n₂) where
  /-- The underlying integral linear map between the lattices. -/
  toIntLinearMap : V₁ →ₗ[ℤ] V₂
  /-- The target weight shifts the source weight by `2 * r`. -/
  weight_eq : n₂ = n₁ + 2 * r
  /-- The complexified map is a typed morphism of bidegree `(r, r)`. -/
  isTypedMorphism :
    HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ (integralMapToComplex h₁ ι₂ toIntLinearMap)

namespace TypedHom

variable {r : ℤ} {hs₁ : HodgeStructure h₁ n₁} {hs₂ : HodgeStructure h₂ n₂}
variable {hs₃ : HodgeStructure h₃ n₃}

/-- Constructor for `TypedHom` from weight compatibility and elementwise filtration shift. -/
noncomputable def ofMapMemF (φ : V₁ →ₗ[ℤ] V₂) (hn : n₂ = n₁ + 2 * r)
    (hF : ∀ p, ∀ x ∈ hs₁.F p, integralMapToComplex h₁ ι₂ φ x ∈ hs₂.F (p + r)) :
    TypedHom r hs₁ hs₂ :=
  ⟨φ, hn, ⟨hn, fun x ↦ by
    simpa only [latticeConjugation_toEquiv_apply] using
      integralMapToComplex_commutes_conj h₁ h₂ φ x,
    fun _ ↦ by rintro _ ⟨x, hx, rfl⟩; exact hF _ x hx⟩⟩

@[simp, grind =] theorem ofMapMemF_toIntLinearMap (φ : V₁ →ₗ[ℤ] V₂) (hn : n₂ = n₁ + 2 * r)
    (hF : ∀ p, ∀ x ∈ hs₁.F p, integralMapToComplex h₁ ι₂ φ x ∈ hs₂.F (p + r)) :
    (ofMapMemF (hs₁ := hs₁) (hs₂ := hs₂) φ hn hF).toIntLinearMap = φ := (rfl)

/-- The complex-linear map induced by a bundled integral typed morphism. -/
noncomputable def toLinearMap (f : TypedHom r hs₁ hs₂) : W₁ →ₗ[ℂ] W₂ :=
  integralMapToComplex h₁ ι₂ f.toIntLinearMap

theorem toLinearMap_def (f : TypedHom r hs₁ hs₂) :
    f.toLinearMap = integralMapToComplex h₁ ι₂ f.toIntLinearMap := (rfl)

/-- Coercion of an integral typed morphism to its complex action. -/
noncomputable instance instCoeFun : CoeFun (TypedHom r hs₁ hs₂) fun _ ↦ W₁ → W₂ :=
  ⟨fun f ↦ f.toLinearMap⟩

@[simp, grind =] theorem apply_ι (f : TypedHom r hs₁ hs₂) (x : V₁) :
    f (ι₁ x) = ι₂ (f.toIntLinearMap x) := integralMapToComplex_apply_ι h₁ ι₂ f.toIntLinearMap x

@[ext] theorem ext {f g : TypedHom r hs₁ hs₂} (h : ∀ x, f.toIntLinearMap x = g.toIntLinearMap x) :
    f = g := by
  cases f with | mk f _ _ => cases g with | mk g _ _ =>
    have hfg : f = g := LinearMap.ext h; subst hfg; rfl

@[simp] theorem commutes_conj (f : TypedHom r hs₁ hs₂) (x : W₁) :
    f (latticeConj h₁ x) = latticeConj h₂ (f x) :=
  integralMapToComplex_commutes_conj h₁ h₂ f.toIntLinearMap x

@[simp] theorem commutes_weilOperator (f : TypedHom r hs₁ hs₂) (x : W₁) :
    f (hs₁.weilOperator x) = hs₂.weilOperator (f x) := f.isTypedMorphism.commutes_weilOperator x

/-- The identity bundled integral typed morphism of bidegree `(0, 0)`. -/
noncomputable def id (hs : HodgeStructure h₁ n₁) : TypedHom 0 hs hs :=
  ⟨LinearMap.id, by ring, by rw [integralMapToComplex_id]; exact .id hs⟩

@[simp, grind =] theorem id_toIntLinearMap : (id hs₁).toIntLinearMap = LinearMap.id := (rfl)

@[simp, grind =] theorem id_apply (x : W₁) : id hs₁ x = x := by
  change integralMapToComplex h₁ ι₁ LinearMap.id x = x; simp

/-- Cast-free composition of bundled integral typed morphisms. -/
noncomputable def comp {r₁ r₂ : ℤ} (g : TypedHom r₂ hs₂ hs₃) (f : TypedHom r₁ hs₁ hs₂) :
    TypedHom (r₁ + r₂) hs₁ hs₃ :=
  ⟨g.toIntLinearMap ∘ₗ f.toIntLinearMap, (g.isTypedMorphism.comp f.isTypedMorphism).weight_eq,
    by rw [integralMapToComplex_comp h₁ h₂ ι₃]; exact g.isTypedMorphism.comp f.isTypedMorphism⟩

@[simp, grind =] theorem comp_toIntLinearMap {r₁ r₂ : ℤ} (g : TypedHom r₂ hs₂ hs₃)
    (f : TypedHom r₁ hs₁ hs₂) : (g.comp f).toIntLinearMap = g.toIntLinearMap ∘ₗ f.toIntLinearMap :=
  (rfl)

@[simp, grind =] theorem comp_apply {r₁ r₂ : ℤ} (g : TypedHom r₂ hs₂ hs₃)
    (f : TypedHom r₁ hs₁ hs₂) (x : W₁) : g.comp f x = g (f x) := by
  change integralMapToComplex h₁ ι₃ (g.toIntLinearMap ∘ₗ f.toIntLinearMap) x = _
  rw [integralMapToComplex_comp h₁ h₂ ι₃]; rfl

/-- Zero bundled integral typed morphism when `n₂ = n₁ + 2 * r`. -/
noncomputable def zeroOfWeightEq (hn : n₂ = n₁ + 2 * r) : TypedHom r hs₁ hs₂ :=
  ⟨0, hn, by rw [integralMapToComplex_zero]; exact .zero hn⟩

@[simp, grind =] theorem zeroOfWeightEq_toIntLinearMap (hn : n₂ = n₁ + 2 * r) :
    (zeroOfWeightEq (hs₁ := hs₁) (hs₂ := hs₂) hn).toIntLinearMap = 0 := (rfl)

@[simp, grind =] theorem zeroOfWeightEq_apply (hn : n₂ = n₁ + 2 * r) (x : W₁) :
    zeroOfWeightEq (hs₁ := hs₁) (hs₂ := hs₂) hn x = 0 := by
  change integralMapToComplex h₁ ι₂ 0 x = 0; simp

/-- Pointwise addition of bundled integral typed morphisms. -/
noncomputable instance instAdd : Add (TypedHom r hs₁ hs₂) :=
  ⟨fun f g ↦ ⟨f.toIntLinearMap + g.toIntLinearMap, f.weight_eq,
    by rw [integralMapToComplex_add]; exact f.isTypedMorphism.add g.isTypedMorphism⟩⟩

/-- Pointwise negation of bundled integral typed morphisms. -/
noncomputable instance instNeg : Neg (TypedHom r hs₁ hs₂) :=
  ⟨fun f ↦ ⟨-f.toIntLinearMap, f.weight_eq,
    by rw [integralMapToComplex_neg]; exact f.isTypedMorphism.neg⟩⟩

/-- Pointwise subtraction of bundled integral typed morphisms. -/
noncomputable instance instSub : Sub (TypedHom r hs₁ hs₂) :=
  ⟨fun f g ↦ ⟨f.toIntLinearMap - g.toIntLinearMap, f.weight_eq,
    by rw [integralMapToComplex_sub]; exact f.isTypedMorphism.sub g.isTypedMorphism⟩⟩

/-- Natural-number scalar multiplication on bundled integral typed morphisms. -/
noncomputable instance instSMulNat : SMul ℕ (TypedHom r hs₁ hs₂) :=
  ⟨fun k f ↦ ⟨k • f.toIntLinearMap, f.weight_eq, by
    rw [integralMapToComplex_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    exact f.isTypedMorphism.smul_real k⟩⟩

/-- Integer scalar multiplication on bundled integral typed morphisms. -/
noncomputable instance instSMulInt : SMul ℤ (TypedHom r hs₁ hs₂) :=
  ⟨fun k f ↦ ⟨k • f.toIntLinearMap, f.weight_eq, by
    rw [integralMapToComplex_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    exact f.isTypedMorphism.smul_real k⟩⟩

@[simp, grind =] theorem add_toIntLinearMap (f g : TypedHom r hs₁ hs₂) :
    (f + g).toIntLinearMap = f.toIntLinearMap + g.toIntLinearMap := (rfl)

@[simp, grind =] theorem neg_toIntLinearMap (f : TypedHom r hs₁ hs₂) :
    (-f).toIntLinearMap = -f.toIntLinearMap := (rfl)

@[simp, grind =] theorem sub_toIntLinearMap (f g : TypedHom r hs₁ hs₂) :
    (f - g).toIntLinearMap = f.toIntLinearMap - g.toIntLinearMap := (rfl)

@[simp, grind =] theorem add_apply (f g : TypedHom r hs₁ hs₂) (x : W₁) : (f + g) x = f x + g x := by
  change integralMapToComplex h₁ ι₂ (f.toIntLinearMap + g.toIntLinearMap) x = _
  rw [integralMapToComplex_add, LinearMap.add_apply]; rfl

@[simp, grind =] theorem neg_apply (f : TypedHom r hs₁ hs₂) (x : W₁) : (-f) x = -f x := by
  change integralMapToComplex h₁ ι₂ (-f.toIntLinearMap) x = _
  rw [integralMapToComplex_neg, LinearMap.neg_apply]; rfl

@[simp, grind =] theorem sub_apply (f g : TypedHom r hs₁ hs₂) (x : W₁) : (f - g) x = f x - g x := by
  change integralMapToComplex h₁ ι₂ (f.toIntLinearMap - g.toIntLinearMap) x = _
  rw [integralMapToComplex_sub, LinearMap.sub_apply]; rfl

/-- Additive commutative group structure on `TypedHom r hs₁ hs₂` whenever `n₂ = n₁ + 2 * r`. -/
@[reducible] noncomputable def addCommGroupOfWeightEq (hn : n₂ = n₁ + 2 * r) :
    AddCommGroup (TypedHom r hs₁ hs₂) :=
  let _ : Zero (TypedHom r hs₁ hs₂) := ⟨zeroOfWeightEq hn⟩
  Function.Injective.addCommGroup (fun f : TypedHom r hs₁ hs₂ ↦ f.toIntLinearMap)
    (fun _ _ h ↦ ext (LinearMap.congr_fun h)) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Zero instance on `TypedHom r hs₁ hs₂'` when the target weight is `n₁ + 2 * r`. -/
noncomputable instance instZero {hs₂' : HodgeStructure h₂ (n₁ + 2 * r)} :
    Zero (TypedHom r hs₁ hs₂') := ⟨zeroOfWeightEq rfl⟩

/-- Canonical `AddCommGroup` instance on `TypedHom r hs₁ hs₂'` when target weight is
`n₁ + 2 * r`. -/
noncomputable instance instAddCommGroup {hs₂' : HodgeStructure h₂ (n₁ + 2 * r)} :
    AddCommGroup (TypedHom r hs₁ hs₂') := addCommGroupOfWeightEq rfl

@[simp, grind =] theorem zero_toIntLinearMap {hs₂' : HodgeStructure h₂ (n₁ + 2 * r)} :
    (0 : TypedHom r hs₁ hs₂').toIntLinearMap = 0 := (rfl)

@[simp, grind =] theorem zero_apply {hs₂' : HodgeStructure h₂ (n₁ + 2 * r)} (x : W₁) :
    (0 : TypedHom r hs₁ hs₂') x = 0 := zeroOfWeightEq_apply rfl x

end TypedHom

end HodgeStructure

/-! ### 4. Real, integral, and rational `(p, p)`-Hodge classes -/

namespace HodgeStructureOn

section RealHodgeClasses

variable {W : Type v₁} {W₂ : Type v₂}
variable [AddCommGroup W] [Module ℂ W] [AddCommGroup W₂] [Module ℂ W₂]
variable {ω : Conjugation W} {ω₂ : Conjugation W₂} {n n₂ : ℤ}

/-- **Real `(p, p)`-Hodge classes**: conjugation-invariant vectors in `hs.piece p`. -/
noncomputable def realHodgeClasses (hs : HodgeStructureOn W ω n) (p : ℤ) : Submodule ℝ W :=
  realPoints ω.toEquiv.toLinearMap ⊓ (hs.piece p).restrictScalars ℝ

theorem realHodgeClasses_def (hs : HodgeStructureOn W ω n) (p : ℤ) :
    hs.realHodgeClasses p = realPoints ω.toEquiv.toLinearMap ⊓ (hs.piece p).restrictScalars ℝ :=
  (rfl)

@[simp, grind =] theorem mem_realHodgeClasses_iff (hs : HodgeStructureOn W ω n) (p : ℤ) (x : W) :
    x ∈ hs.realHodgeClasses p ↔ ω.toEquiv x = x ∧ x ∈ hs.piece p := by
  rw [realHodgeClasses_def, Submodule.mem_inf, mem_realPoints, LinearEquiv.coe_coe,
    Submodule.restrictScalars_mem]

/-- **Single-step holomorphic criterion for real `(p, p)`-Hodge classes** when `n = 2 * p`. -/
theorem mem_realHodgeClasses_iff_mem_F (hs : HodgeStructureOn W ω n) {p : ℤ} (x : W)
    (hn : n = 2 * p) : x ∈ hs.realHodgeClasses p ↔ ω.toEquiv x = x ∧ x ∈ hs.F p := by
  have hidx : n - p = p := by omega
  rw [hs.mem_realHodgeClasses_iff]
  exact and_congr_right fun hx ↦ by rw [hs.mem_piece_iff_of_conj_eq p hx, hidx, and_self]

/-- In weight `n = 2 * p`, the Weil operator fixes every real `(p, p)`-Hodge class. -/
theorem weilOperator_of_mem_realHodgeClasses (hs : HodgeStructureOn W ω n) {p : ℤ} {x : W}
    (hn : n = 2 * p) (hx : x ∈ hs.realHodgeClasses p) : hs.weilOperator x = x := by
  have hexp : 2 * p - n = 0 := by omega
  rw [hs.weilOperator_apply_of_mem ((hs.mem_realHodgeClasses_iff p x).mp hx).2,
    hexp, zpow_zero, one_smul]

/-- Functorial pushforward of real Hodge classes along a bidegree-`(r, r)` morphism. -/
theorem IsTypedMorphism.map_realHodgeClasses_le {r : ℤ} {hs₁ : HodgeStructureOn W ω n}
    {hs₂ : HodgeStructureOn W₂ ω₂ n₂} {g : W →ₗ[ℂ] W₂}
    (h : IsTypedMorphism r hs₁ hs₂ g) (p : ℤ) :
    (hs₁.realHodgeClasses p).map (g.restrictScalars ℝ) ≤ hs₂.realHodgeClasses (p + r) := by
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨hc, hp⟩ := (hs₁.mem_realHodgeClasses_iff p x).mp hx
  exact (hs₂.mem_realHodgeClasses_iff (p + r) (g x)).mpr
    ⟨by rw [← h.commutes_conj, hc], h.map_mem_piece hp⟩

/-- Elementwise pushforward of real `(p, p)`-Hodge classes along a bidegree-`(r, r)` morphism. -/
theorem IsTypedMorphism.map_mem_realHodgeClasses {r : ℤ} {hs₁ : HodgeStructureOn W ω n}
    {hs₂ : HodgeStructureOn W₂ ω₂ n₂} {g : W →ₗ[ℂ] W₂}
    (h : IsTypedMorphism r hs₁ hs₂ g) {p : ℤ} {x : W} (hx : x ∈ hs₁.realHodgeClasses p) :
    g x ∈ hs₂.realHodgeClasses (p + r) := h.map_realHodgeClasses_le p ⟨x, hx, rfl⟩

end RealHodgeClasses

end HodgeStructureOn

section IntegralHodgeClasses

variable {V : Type u₁} {V₂ : Type u₂} {Vℂ : Type v₁} {V₂ℂ : Type v₂}
variable [AddCommGroup V] [AddCommGroup V₂]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ] [AddCommGroup V₂ℂ] [Module ℂ V₂ℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ} {ι₂ℂ : V₂ →ₗ[ℤ] V₂ℂ}

/-- **Integral `(p, p)`-Hodge classes**: lattice elements mapping into `hs.piece p`. -/
noncomputable def integralHodgeClasses (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) : Submodule ℤ V := (hs.piece p).restrictScalars ℤ |>.comap ιℂ

theorem integralHodgeClasses_def (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) :
    integralHodgeClasses hℂ hs p = ((hs.piece p).restrictScalars ℤ).comap ιℂ := (rfl)

@[simp, grind =] theorem mem_integralHodgeClasses_iff (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) (p : ℤ) (v : V) :
    v ∈ integralHodgeClasses hℂ hs p ↔ ιℂ v ∈ hs.piece p := (Iff.rfl)

/-- **Single-step holomorphic criterion for integral `(p, p)`-Hodge classes** when `n = 2 * p`. -/
theorem mem_integralHodgeClasses_iff_mem_F (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ}
    (hs : HodgeStructure hℂ n) {p : ℤ} (v : V) (hn : n = 2 * p) :
    v ∈ integralHodgeClasses hℂ hs p ↔ ιℂ v ∈ hs.F p := by
  have hidx : n - p = p := by omega
  rw [mem_integralHodgeClasses_iff,
    hs.mem_piece_iff_of_conj_eq p (latticeConjugation_toEquiv_ι hℂ v), hidx, and_self]

private theorem integralMapToComplex_tateLatticeMap_apply (φ : ℤ →ₗ[ℤ] V) (z : ℂ) :
    integralMapToComplex isBaseChange_tateLatticeMap ιℂ φ z = z • ιℂ (φ 1) := by
  have hz : z = z • tateLatticeMap 1 := by simp
  conv_lhs => rw [hz]
  rw [map_smul, integralMapToComplex_apply_ι]

/-- **Tate representability via typed morphisms**: in weight `n = 2 * p`, `TypedHom p (tate 0) hs`
is canonically additively equivalent to `integralHodgeClasses hℂ hs p`. -/
noncomputable def typedHomTateZeroEquivIntegralHodgeClasses (hℂ : IsBaseChange ℂ ιℂ)
    {n p : ℤ} (hs : HodgeStructure hℂ n) (hn : n = 2 * p) :
    HodgeStructure.TypedHom p (tate 0) hs ≃+ integralHodgeClasses hℂ hs p where
  toFun f := ⟨f.toIntLinearMap 1, by
    rw [mem_integralHodgeClasses_iff, ← f.apply_ι 1, HodgeStructure.TypedHom.toLinearMap_def]
    have h1 : tateLatticeMap 1 ∈ (tate 0).piece 0 := by simp
    simpa only [zero_add] using f.isTypedMorphism.map_mem_piece h1⟩
  invFun v := HodgeStructure.TypedHom.ofMapMemF (hs₁ := tate 0) (hs₂ := hs)
    (LinearMap.toSpanSingleton ℤ V v.1) (by omega) fun q z hz ↦ by
      rw [integralMapToComplex_tateLatticeMap_apply, LinearMap.toSpanSingleton_apply, one_smul]
      rw [tate_F, neg_zero] at hz; split_ifs at hz with hq
      · exact Submodule.smul_mem _ z
          (hs.F_antitone (by omega : q + p ≤ p) (hs.piece_le_F p v.2))
      · rw [(Submodule.mem_bot ℂ).mp hz, zero_smul]; exact Submodule.zero_mem _
  left_inv f := by
    ext k; simp only [HodgeStructure.TypedHom.ofMapMemF_toIntLinearMap,
      LinearMap.toSpanSingleton_apply, ← map_zsmul, smul_eq_mul, mul_one]
  right_inv v := Subtype.ext (by simp only [HodgeStructure.TypedHom.ofMapMemF_toIntLinearMap,
    LinearMap.toSpanSingleton_apply, one_smul])
  map_add' _ _ := Subtype.ext rfl

@[simp, grind =] theorem coe_typedHomTateZeroEquivIntegralHodgeClasses_apply
    (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ} (hs : HodgeStructure hℂ n) (hn : n = 2 * p)
    (f : HodgeStructure.TypedHom p (tate 0) hs) :
    (typedHomTateZeroEquivIntegralHodgeClasses hℂ hs hn f : V) = f.toIntLinearMap 1 := (rfl)

@[simp, grind =] theorem typedHomTateZeroEquivIntegralHodgeClasses_symm_toIntLinearMap
    (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ} (hs : HodgeStructure hℂ n) (hn : n = 2 * p)
    (v : integralHodgeClasses hℂ hs p) (k : ℤ) :
    ((typedHomTateZeroEquivIntegralHodgeClasses hℂ hs hn).symm v).toIntLinearMap k =
      k • (v : V) := (rfl)

@[simp, grind =] theorem typedHomTateZeroEquivIntegralHodgeClasses_symm_apply
    (hℂ : IsBaseChange ℂ ιℂ) {n p : ℤ} (hs : HodgeStructure hℂ n) (hn : n = 2 * p)
    (v : integralHodgeClasses hℂ hs p) (z : ℂ) :
    (typedHomTateZeroEquivIntegralHodgeClasses hℂ hs hn).symm v z = z • ιℂ v := by
  change integralMapToComplex isBaseChange_tateLatticeMap ιℂ
    (LinearMap.toSpanSingleton ℤ V v.1) z = _
  rw [integralMapToComplex_tateLatticeMap_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- **Tate representability via twisted equal-weight morphisms**: `Hom (tate (-p)) hs` is
canonically additively equivalent to `integralHodgeClasses hℂ hs p`. -/
noncomputable def homTateNegEquivIntegralHodgeClasses (hℂ : IsBaseChange ℂ ιℂ) {p : ℤ}
    (hs : HodgeStructure hℂ (-2 * (-p))) :
    HodgeStructure.Hom (tate (-p)) hs ≃+ integralHodgeClasses hℂ hs p where
  toFun f := ⟨f.toIntLinearMap 1, by
    rw [mem_integralHodgeClasses_iff, ← f.apply_ι 1]
    have h1 : tateLatticeMap 1 ∈ (tate (-p)).piece p := by simp
    exact f.map_mem_piece p h1⟩
  invFun v := ⟨LinearMap.toSpanSingleton ℤ V v.1, fun q z hz ↦ by
    rw [integralMapToComplex_tateLatticeMap_apply, LinearMap.toSpanSingleton_apply, one_smul]
    rw [tate_F, neg_neg] at hz; split_ifs at hz with hq
    · exact Submodule.smul_mem _ z (hs.F_antitone hq (hs.piece_le_F p v.2))
    · rw [(Submodule.mem_bot ℂ).mp hz, zero_smul]; exact Submodule.zero_mem _⟩
  left_inv f := by
    ext k; simp only [LinearMap.toSpanSingleton_apply, ← map_zsmul, smul_eq_mul, mul_one]
  right_inv v := Subtype.ext (by simp only [LinearMap.toSpanSingleton_apply, one_smul])
  map_add' _ _ := Subtype.ext rfl

@[simp, grind =] theorem coe_homTateNegEquivIntegralHodgeClasses_apply (hℂ : IsBaseChange ℂ ιℂ)
    {p : ℤ} (hs : HodgeStructure hℂ (-2 * (-p))) (f : HodgeStructure.Hom (tate (-p)) hs) :
    (homTateNegEquivIntegralHodgeClasses hℂ hs f : V) = f.toIntLinearMap 1 := (rfl)

@[simp, grind =] theorem homTateNegEquivIntegralHodgeClasses_symm_toIntLinearMap
    (hℂ : IsBaseChange ℂ ιℂ) {p : ℤ} (hs : HodgeStructure hℂ (-2 * (-p)))
    (v : integralHodgeClasses hℂ hs p) (k : ℤ) :
    ((homTateNegEquivIntegralHodgeClasses hℂ hs).symm v).toIntLinearMap k = k • (v : V) := (rfl)

@[simp, grind =] theorem homTateNegEquivIntegralHodgeClasses_symm_apply (hℂ : IsBaseChange ℂ ιℂ)
    {p : ℤ} (hs : HodgeStructure hℂ (-2 * (-p))) (v : integralHodgeClasses hℂ hs p) (z : ℂ) :
    (homTateNegEquivIntegralHodgeClasses hℂ hs).symm v z = z • ιℂ v := by
  rw [HodgeStructure.Hom.toLinearMap_def, integralMapToComplex_tateLatticeMap_apply,
    homTateNegEquivIntegralHodgeClasses_symm_toIntLinearMap, one_smul]

/-- Functorial pushforward of `integralHodgeClasses` along an integral typed morphism. -/
theorem map_integralHodgeClasses_le_of_isTypedMorphism {h₁ : IsBaseChange ℂ ιℂ}
    {h₂ : IsBaseChange ℂ ι₂ℂ} {n₁ n₂ r : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} {f : V →ₗ[ℤ] V₂}
    (hf : HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ (integralMapToComplex h₁ ι₂ℂ f)) (p : ℤ) :
    (integralHodgeClasses h₁ hs₁ p).map f ≤ integralHodgeClasses h₂ hs₂ (p + r) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_integralHodgeClasses_iff, ← integralMapToComplex_apply_ι h₁ ι₂ℂ f v]
  exact hf.map_mem_piece hv

/-- Elementwise pushforward of integral `(p, p)`-Hodge classes along a bidegree-`(r, r)` map. -/
theorem map_mem_integralHodgeClasses_of_isTypedMorphism {h₁ : IsBaseChange ℂ ιℂ}
    {h₂ : IsBaseChange ℂ ι₂ℂ} {n₁ n₂ r : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} {f : V →ₗ[ℤ] V₂}
    (hf : HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ (integralMapToComplex h₁ ι₂ℂ f))
    {p : ℤ} {v : V} (hv : v ∈ integralHodgeClasses h₁ hs₁ p) :
    f v ∈ integralHodgeClasses h₂ hs₂ (p + r) :=
  map_integralHodgeClasses_le_of_isTypedMorphism hf p ⟨v, hv, rfl⟩

/-- Functorial pushforward of `integralHodgeClasses` along a bundled `HodgeStructure.TypedHom`. -/
theorem HodgeStructure.TypedHom.map_integralHodgeClasses_le {h₁ : IsBaseChange ℂ ιℂ}
    {h₂ : IsBaseChange ℂ ι₂ℂ} {n₁ n₂ r : ℤ} {hs₁ : HodgeStructure h₁ n₁}
    {hs₂ : HodgeStructure h₂ n₂} (f : HodgeStructure.TypedHom r hs₁ hs₂) (p : ℤ) :
    (integralHodgeClasses h₁ hs₁ p).map f.toIntLinearMap ≤
      integralHodgeClasses h₂ hs₂ (p + r) :=
  map_integralHodgeClasses_le_of_isTypedMorphism f.isTypedMorphism p

namespace Polarization

variable {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n}

/-- **Strict positivity on non-torsion integral `(p, p)`-Hodge classes**: when `n = 2 * p` and
`ιℂ v ≠ 0`, `0 < P.Qint v v`. -/
theorem Qint_pos_of_mem_integralHodgeClasses_of_ne_zero (P : Polarization hℂ hs) {p : ℤ} {v : V}
    (hn : n = 2 * p) (hv : v ∈ integralHodgeClasses hℂ hs p) (h0 : ιℂ v ≠ 0) :
    0 < P.Qint v v := by
  have hpos := P.Q_positive p hv h0
  have hexp : 2 * p - n = 0 := by omega
  rw [hexp, zpow_zero, one_mul, latticeConj_ι, P.Q_ι, Complex.lt_def] at hpos; simpa using hpos.1

/-- **Unconditional nonnegativity on integral `(p, p)`-Hodge classes**: in weight `n = 2 * p`,
`0 ≤ P.Qint v v` holds for all `v ∈ integralHodgeClasses hℂ hs p`. -/
theorem Qint_nonneg_of_mem_integralHodgeClasses (P : Polarization hℂ hs) {p : ℤ} {v : V}
    (hn : n = 2 * p) (hv : v ∈ integralHodgeClasses hℂ hs p) : 0 ≤ P.Qint v v := by
  by_cases h0 : ιℂ v = 0
  · have hcast : (P.Qint v v : ℂ) = 0 := by simp [← P.Q_ι, h0]
    exact le_of_eq (Int.cast_eq_zero.mp hcast).symm
  · exact le_of_lt (P.Qint_pos_of_mem_integralHodgeClasses_of_ne_zero hn hv h0)

/-- **Strict positivity on torsion-free integral `(p, p)`-Hodge classes**: under
`[NoZeroSMulDivisors ℤ V]`, every nonzero `v ∈ integralHodgeClasses hℂ hs p` in weight `n = 2 * p`
satisfies `0 < P.Qint v v`. -/
theorem Qint_pos_of_mem_integralHodgeClasses [NoZeroSMulDivisors ℤ V]
    (P : Polarization hℂ hs) {p : ℤ} {v : V} (hn : n = 2 * p)
    (hv : v ∈ integralHodgeClasses hℂ hs p) (hv0 : v ≠ 0) : 0 < P.Qint v v := by
  have hinj : Function.Injective ιℂ :=
    hℂ.injective_of_tensorProduct_mk_injective (Module.Flat.tensorProduct_mk_injective ℤ V ℂ)
  exact P.Qint_pos_of_mem_integralHodgeClasses_of_ne_zero hn hv fun h0 ↦
    hv0 (hinj (h0.trans (map_zero ιℂ).symm))

end Polarization

end IntegralHodgeClasses

section RationalHodgeClassesDef

attribute [local instance low] moduleRatOfComplex
attribute [local instance] ratComplexScalarTower

variable {Vℤ : Type u₁} {Vℚ : Type w₁} {Vℂ : Type v₁}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- **Rational `(p, p)`-Hodge classes**: elements of `Vℚ` mapping into `hs.piece p` under
`rationalToComplexMap hℚ ιℂ`. -/
noncomputable def rationalHodgeClasses (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (p : ℤ) : Submodule ℚ Vℚ :=
  ((hs.piece p).restrictScalars ℚ).comap (rationalToComplexMap hℚ ιℂ)

theorem rationalHodgeClasses_def (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (p : ℤ) :
    rationalHodgeClasses hℚ hℂ hs p =
      ((hs.piece p).restrictScalars ℚ).comap (rationalToComplexMap hℚ ιℂ) := (rfl)

end RationalHodgeClassesDef

section RationalHodgeClasses

variable {V₁ℤ : Type u₁} {V₂ℤ : Type u₂} {V₁ℚ : Type w₁} {V₂ℚ : Type w₂}
variable {V₁ℂ : Type v₁} {V₂ℂ : Type v₂}
variable [AddCommGroup V₁ℤ] [AddCommGroup V₂ℤ]
variable [AddCommGroup V₁ℚ] [Module ℚ V₁ℚ] [AddCommGroup V₂ℚ] [Module ℚ V₂ℚ]
variable [AddCommGroup V₁ℂ] [Module ℂ V₁ℂ] [AddCommGroup V₂ℂ] [Module ℂ V₂ℂ]
variable {ι₁ℚ : V₁ℤ →ₗ[ℤ] V₁ℚ} {ι₁ℂ : V₁ℤ →ₗ[ℤ] V₁ℂ}
variable {ι₂ℚ : V₂ℤ →ₗ[ℤ] V₂ℚ} {ι₂ℂ : V₂ℤ →ₗ[ℤ] V₂ℂ}

@[simp, grind =] theorem mem_rationalHodgeClasses_iff (hℚ : IsBaseChange ℚ ι₁ℚ)
    (hℂ : IsBaseChange ℂ ι₁ℂ) {n : ℤ} (hs : HodgeStructure hℂ n) (p : ℤ) (v : V₁ℚ) :
    v ∈ rationalHodgeClasses hℚ hℂ hs p ↔ rationalToComplexMap hℚ ι₁ℂ v ∈ hs.piece p := (Iff.rfl)

private theorem latticeConjugation_rationalToComplexMap (hℚ : IsBaseChange ℚ ι₁ℚ)
    (hℂ : IsBaseChange ℂ ι₁ℂ) (v : V₁ℚ) :
    (latticeConjugation hℂ).toEquiv (rationalToComplexMap hℚ ι₁ℂ v) =
      rationalToComplexMap hℚ ι₁ℂ v := by
  rw [latticeConjugation_toEquiv_apply, ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ]
  exact latticeConj_rationalToComplexLinearEquiv_one_tmul hℚ hℂ v

/-- **Single-step holomorphic criterion for rational `(p, p)`-Hodge classes** when `n = 2 * p`. -/
theorem mem_rationalHodgeClasses_iff_mem_F (hℚ : IsBaseChange ℚ ι₁ℚ) (hℂ : IsBaseChange ℂ ι₁ℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) {p : ℤ} (v : V₁ℚ) (hn : n = 2 * p) :
    v ∈ rationalHodgeClasses hℚ hℂ hs p ↔ rationalToComplexMap hℚ ι₁ℂ v ∈ hs.F p := by
  have hidx : n - p = p := by omega
  rw [mem_rationalHodgeClasses_iff,
    hs.mem_piece_iff_of_conj_eq p (latticeConjugation_rationalToComplexMap hℚ hℂ v), hidx,
    and_self]

private theorem rationalToComplexMap_injective (hℚ : IsBaseChange ℚ ι₁ℚ)
    (hℂ : IsBaseChange ℂ ι₁ℂ) : Function.Injective (rationalToComplexMap hℚ ι₁ℂ) := by
  intro x y hxy
  rw [← rationalToComplexLinearEquiv_one_tmul hℚ hℂ,
    ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ] at hxy
  exact Module.Flat.tensorProduct_mk_injective ℚ V₁ℚ ℂ
    ((rationalToComplexLinearEquiv hℚ hℂ).injective hxy)

/-- Functorial pushforward of `rationalHodgeClasses` along a rational typed morphism. -/
theorem map_rationalHodgeClasses_le_of_isTypedMorphism (h₁ℚ : IsBaseChange ℚ ι₁ℚ)
    (h₁ℂ : IsBaseChange ℂ ι₁ℂ) (h₂ℚ : IsBaseChange ℚ ι₂ℚ) (h₂ℂ : IsBaseChange ℂ ι₂ℂ)
    {n₁ n₂ r : ℤ} {hs₁ : HodgeStructure h₁ℂ n₁} {hs₂ : HodgeStructure h₂ℂ n₂}
    {f : V₁ℚ →ₗ[ℚ] V₂ℚ}
    (hf : HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ (rationalMapToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ f))
    (p : ℤ) :
    (rationalHodgeClasses h₁ℚ h₁ℂ hs₁ p).map f ≤
      rationalHodgeClasses h₂ℚ h₂ℂ hs₂ (p + r) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_rationalHodgeClasses_iff, ← rationalMapToComplex_rationalToComplexMap h₁ℚ h₁ℂ h₂ℚ h₂ℂ f v]
  exact hf.map_mem_piece hv

/-- Elementwise pushforward of rational `(p, p)`-Hodge classes along a bidegree-`(r, r)` map. -/
theorem map_mem_rationalHodgeClasses_of_isTypedMorphism (h₁ℚ : IsBaseChange ℚ ι₁ℚ)
    (h₁ℂ : IsBaseChange ℂ ι₁ℂ) (h₂ℚ : IsBaseChange ℚ ι₂ℚ) (h₂ℂ : IsBaseChange ℂ ι₂ℂ)
    {n₁ n₂ r : ℤ} {hs₁ : HodgeStructure h₁ℂ n₁} {hs₂ : HodgeStructure h₂ℂ n₂}
    {f : V₁ℚ →ₗ[ℚ] V₂ℚ}
    (hf : HodgeStructureOn.IsTypedMorphism r hs₁ hs₂ (rationalMapToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ f))
    {p : ℤ} {v : V₁ℚ} (hv : v ∈ rationalHodgeClasses h₁ℚ h₁ℂ hs₁ p) :
    f v ∈ rationalHodgeClasses h₂ℚ h₂ℂ hs₂ (p + r) :=
  map_rationalHodgeClasses_le_of_isTypedMorphism h₁ℚ h₁ℂ h₂ℚ h₂ℂ hf p ⟨v, hv, rfl⟩

/-- Strict positivity of polarizations on nonzero rational `(p, p)`-Hodge classes in weight
`2 * p`. -/
theorem Polarization.bilinForm_pos_of_mem_rationalHodgeClasses (hℚ : IsBaseChange ℚ ι₁ℚ)
    (hℂ : IsBaseChange ℂ ι₁ℂ) {n p : ℤ} {hs : HodgeStructure hℂ n}
    (P : Polarization hℂ hs) {v : V₁ℚ} (hn : n = 2 * p)
    (hv : v ∈ rationalHodgeClasses hℚ hℂ hs p) (hv0 : v ≠ 0) :
    0 < bilinForm hℚ P.Qint v v := by
  have hne : rationalToComplexMap hℚ ι₁ℂ v ≠ 0 := fun h0 ↦
    hv0 (rationalToComplexMap_injective hℚ hℂ (h0.trans (map_zero _).symm))
  have hpos := P.Q_positive p hv hne
  have hexp : 2 * p - n = 0 := by omega
  have hconj : latticeConj hℂ (rationalToComplexMap hℚ ι₁ℂ v) = rationalToComplexMap hℚ ι₁ℂ v := by
    simpa only [latticeConjugation_toEquiv_apply] using
      latticeConjugation_rationalToComplexMap hℚ hℂ v
  have hval : P.Q (rationalToComplexMap hℚ ι₁ℂ v) (rationalToComplexMap hℚ ι₁ℂ v) =
      ((bilinForm hℚ P.Qint v v : ℚ) : ℂ) := by
    rw [P.Q_def, ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ]
    exact bilinForm_rationalToComplexLinearEquiv_one_tmul hℚ hℂ P.Qint v v
  rw [hexp, zpow_zero, one_mul, hconj, hval, Complex.lt_def] at hpos; simpa using hpos.1

/-- Unconditional nonnegativity of polarizations on rational `(p, p)`-Hodge classes in weight
`2 * p`. -/
theorem Polarization.bilinForm_nonneg_of_mem_rationalHodgeClasses (hℚ : IsBaseChange ℚ ι₁ℚ)
    (hℂ : IsBaseChange ℂ ι₁ℂ) {n p : ℤ} {hs : HodgeStructure hℂ n}
    (P : Polarization hℂ hs) {v : V₁ℚ} (hn : n = 2 * p)
    (hv : v ∈ rationalHodgeClasses hℚ hℂ hs p) : 0 ≤ bilinForm hℚ P.Qint v v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · exact le_of_lt (P.bilinForm_pos_of_mem_rationalHodgeClasses hℚ hℂ hn hv hv0)

end RationalHodgeClasses

/-! ### Non-vacuity and non-tautology witnesses on Tate structures -/

section Witnesses

/-- `LinearMap.id` is a bidegree-`(1, 1)` typed morphism from `tate 0` to `tate (-1)`. -/
theorem isTypedMorphism_tate_zero_neg_one_id :
    HodgeStructureOn.IsTypedMorphism 1 (tate 0) (tate (-1)) LinearMap.id := by
  refine ⟨by ring, fun _ ↦ by simp, fun p ↦ ?_⟩
  rw [Submodule.map_id, tate_F, tate_F]
  split_ifs with hp hp1 <;> first | exact le_rfl | exact bot_le | omega

/-- `Complex.I • LinearMap.id` fails `IsTypedMorphism 1 (tate 0) (tate (-1))`. -/
theorem not_isTypedMorphism_tate_zero_neg_one_smul_I :
    ¬ HodgeStructureOn.IsTypedMorphism 1 (tate 0) (tate (-1)) (Complex.I • LinearMap.id) :=
  fun hg ↦ by
    have hc := congrArg Complex.im (hg.commutes_conj 1)
    simp only [latticeConjugation_toEquiv_apply, latticeConj_tateLatticeMap, map_one,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one, Complex.conj_I,
      Complex.neg_im, Complex.I_im] at hc; norm_num at hc

/-- Nonzero positive witness for `IsTypedMorphism` in bidegree `(1, 1)`. -/
theorem exists_ne_zero_isTypedMorphism_tate :
    ∃ g : ℂ →ₗ[ℂ] ℂ, g ≠ 0 ∧ HodgeStructureOn.IsTypedMorphism 1 (tate 0) (tate (-1)) g :=
  ⟨LinearMap.id, fun h ↦ one_ne_zero (DFunLike.congr_fun h 1), isTypedMorphism_tate_zero_neg_one_id⟩

/-- Nonzero negative witness for `IsTypedMorphism` in weight-compatible bidegree `(1, 1)`. -/
theorem exists_ne_zero_not_isTypedMorphism_tate :
    ∃ g : ℂ →ₗ[ℂ] ℂ, g ≠ 0 ∧ ¬ HodgeStructureOn.IsTypedMorphism 1 (tate 0) (tate (-1)) g :=
  ⟨Complex.I • LinearMap.id,
    fun h ↦ Complex.I_ne_zero (by simpa using DFunLike.congr_fun h 1),
    not_isTypedMorphism_tate_zero_neg_one_smul_I⟩

/-- `[Nontrivial]` instance on bundled integral typed morphisms between Tate structures. -/
noncomputable instance instNontrivialTypedHomTate (m r : ℤ) :
    Nontrivial (HodgeStructure.TypedHom r (tate m) (tate (m - r))) := by
  refine ⟨HodgeStructure.TypedHom.zeroOfWeightEq (by ring),
    HodgeStructure.TypedHom.ofMapMemF LinearMap.id (by ring) fun p x hx ↦ ?_, fun h ↦
      zero_ne_one (DFunLike.congr_fun (congrArg HodgeStructure.TypedHom.toIntLinearMap h) 1)⟩
  rw [integralMapToComplex_id, LinearMap.id_apply]
  by_cases hp : p ≤ -m
  · simp [tate_F, show p + r ≤ r - m by omega]
  · simp only [tate_F, hp, ↓reduceIte, Submodule.mem_bot] at hx; simp [hx]

/-- `1 ∈ (tate (-p)).realHodgeClasses p` while `Complex.I ∉ (tate (-p)).realHodgeClasses p`. -/
theorem one_mem_and_I_not_mem_realHodgeClasses_tate (p : ℤ) :
    (1 : ℂ) ∈ (tate (-p)).realHodgeClasses p ∧ Complex.I ∉ (tate (-p)).realHodgeClasses p := by
  refine ⟨by rw [(tate (-p)).mem_realHodgeClasses_iff]; simp [latticeConj_tateLatticeMap],
    fun hI ↦ ?_⟩
  have hc := congrArg Complex.im (((tate (-p)).mem_realHodgeClasses_iff p Complex.I).mp hI).1
  rw [latticeConjugation_toEquiv_apply, latticeConj_tateLatticeMap, Complex.conj_I,
    Complex.neg_im, Complex.I_im] at hc; norm_num at hc

/-- Concrete integral Hodge-class membership, `Q(1, 1) = 1`, and `p + 1` non-membership. -/
theorem one_mem_and_Qint_eq_one_integralHodgeClasses_tate (p : ℤ) :
    (1 : ℤ) ∈ integralHodgeClasses isBaseChange_tateLatticeMap (tate (-p)) p ∧
      (tatePolarization (-p)).Qint 1 1 = 1 ∧
      (1 : ℤ) ∉ integralHodgeClasses isBaseChange_tateLatticeMap (tate (-p)) (p + 1) := by
  have hq : (tatePolarization (-p)).Qint 1 1 = 1 := Int.cast_injective (α := ℂ) (by
    rw [← Polarization.Q_ι, tatePolarization_Q]; simp)
  refine ⟨by simp, hq, ?_⟩
  rw [mem_integralHodgeClasses_iff, tate_piece]; split_ifs with h <;> [omega; simp]

/-- Concrete rational Hodge-class membership at `p` and non-membership at `p + 1` on `ℤ(-p)`. -/
theorem one_mem_and_not_mem_succ_rationalHodgeClasses_tate (p : ℤ) :
    (1 : ℚ) ∈ rationalHodgeClasses (IsBaseChange.linearMap ℤ ℚ)
        isBaseChange_tateLatticeMap (tate (-p)) p ∧
      (1 : ℚ) ∉ rationalHodgeClasses (IsBaseChange.linearMap ℤ ℚ)
        isBaseChange_tateLatticeMap (tate (-p)) (p + 1) := by
  have hmap1 : rationalToComplexMap (IsBaseChange.linearMap ℤ ℚ) tateLatticeMap 1 = 1 := by
    simpa using rationalToComplexMap_apply_ι (IsBaseChange.linearMap ℤ ℚ) tateLatticeMap 1
  refine ⟨by rw [mem_rationalHodgeClasses_iff, hmap1, tate_piece]; simp, ?_⟩
  rw [mem_rationalHodgeClasses_iff, hmap1, tate_piece]; split_ifs with h <;> [omega; simp]

end Witnesses

end TauCeti.Hodge
