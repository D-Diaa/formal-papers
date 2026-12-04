module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian

/-!
# Isotropic Subspaces, Induced Dual Morphisms, and Weighted Averaging

For a bilinear form `B : LinearMap.BilinForm R E` over a commutative ring `R` and an isotropic
submodule `V ≤ E` (reusing `LinearMap.BilinForm.IsIsotropic`), the pairing `(v, e) ↦ B v e`
descends to an `R`-linear morphism `B.isotropicInducedMap hV : V →ₗ[R] Module.Dual R (E ⧸ V)`.
On a split product `V × W`, the mixed coupling blocks define
`B.splitInducedMap : V →ₗ[R] Module.Dual R W` and `B.splitDualMap : W →ₗ[R] Module.Dual R V`.

## Main declarations

- `LinearMap.BilinForm.isIsotropic_zero`, `LinearMap.BilinForm.isIsotropic_add`,
  `LinearMap.BilinForm.isIsotropic_smul`, `LinearMap.BilinForm.isIsotropic_sum`,
  `LinearMap.BilinForm.isIsotropic_restrict_iff`, `LinearMap.BilinForm.isAlt_comp`,
  `LinearMap.BilinForm.isAlt_sum`:
  linear-combination and restriction closure laws for `IsIsotropic` and `IsAlt`.
- `LinearMap.BilinForm.isotropicInducedMap`, `LinearMap.BilinForm.isotropicInducedMap_def`,
  `LinearMap.BilinForm.isotropicInducedMap_apply_mk`,
  `LinearMap.BilinForm.isIsotropic_add_comp_mkQ`,
  `LinearMap.BilinForm.isotropicInducedMap_add_comp_mkQ`,
  `LinearMap.BilinForm.isotropicInducedMap_injective`:
  induced dual morphism `V →ₗ[R] Module.Dual R (E ⧸ V)` for an isotropic submodule `V ≤ E`,
  base-pullback invariance, and ring-level injectivity under nondegeneracy.
- `LinearMap.BilinForm.splitInducedMap`, `LinearMap.BilinForm.splitDualMap`,
  `LinearMap.BilinForm.splitDualMap_apply_eq_neg_splitInducedMap`,
  `LinearMap.BilinForm.isIsotropic_range_inl_add_comp_snd`,
  `LinearMap.BilinForm.splitInducedMap_add_comp_snd`:
  mixed coupling maps on `V × W`, alternating skew-duality, and base-pullback invariance.
- `LinearMap.BilinForm.separatingLeft_of_isIsotropic_range_inl_of_injective`,
  `LinearMap.BilinForm.nondegenerate_of_isIsotropic_range_inl_of_injective`,
  `LinearMap.BilinForm.nondegenerate_of_isIsotropic_range_inl_of_bijective`,
  `LinearMap.BilinForm.nondegenerate_of_bijective_isotropicInducedMap`,
  `LinearMap.BilinForm.nondegenerate_iff_bijective_splitInducedMap_of_finrank_eq`,
  `LinearMap.BilinForm.nondegenerate_iff_bijective_isotropicInducedMap_of_finrank_eq`,
  `LinearMap.BilinForm.nondegenerate_iff_bijective_splitInducedMap_of_isIsotropic_range_inr`:
  ring-level, projective-module, and finite-dimensional nondegeneracy criteria and equivalences.
- `LinearMap.BilinForm.splitInducedMap_weighted_sum`,
  `LinearMap.BilinForm.nondegenerate_weighted_sum_split`,
  `LinearMap.BilinForm.nondegenerate_weighted_sum_split_of_sum_eq_one`,
  `LinearMap.BilinForm.isotropicInducedMap_weighted_sum`,
  `LinearMap.BilinForm.nondegenerate_weighted_sum_isotropic`,
  `LinearMap.BilinForm.nondegenerate_weighted_sum_isotropic_of_sum_eq_one`:
  weighted averaging of alternating forms preserving nondegeneracy.
- `LinearMap.BilinForm.splitInducedMap_cotangent`,
  `LinearMap.BilinForm.bijective_splitInducedMap_cotangent`,
  `LinearMap.BilinForm.nondegenerate_cotangent_add_comp_snd`,
  `LinearMap.BilinForm.unequalRankSymplecticForm`,
  `LinearMap.BilinForm.unequalRankSymplecticForm_counterexample`,
  `LinearMap.BilinForm.exists_nontrivial_weighted_sum_nondegenerate`:
  canonical cotangent coupling, equal-rank sharpness counterexample on `(Fin 1 → ℚ) × (Fin 3 → ℚ)`,
  and positive `[Nontrivial]` weighted-averaging witness on `Fin 2 → ℚ`.
-/

@[expose] public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Submodule PaperLib.LinearMap.BilinForm

/-! ### Part 1: Closure Laws for `IsIsotropic` and `IsAlt` -/

section ClosureSemiring

variable {R E M : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid M] [Module R M]

/-- Every submodule is isotropic for the zero bilinear form. -/
lemma isIsotropic_zero (V : Submodule R E) : IsIsotropic (0 : BilinForm R E) V :=
  isIsotropic_iff_forall.mpr fun _ _ _ _ ↦ rfl

/-- Isotropy of a submodule `V` is closed under addition of bilinear forms. -/
lemma isIsotropic_add {B₁ B₂ : BilinForm R E} {V : Submodule R E}
    (h₁ : IsIsotropic B₁ V) (h₂ : IsIsotropic B₂ V) : IsIsotropic (B₁ + B₂) V :=
  isIsotropic_iff_forall.mpr fun x hx y hy ↦ by
    simp [isIsotropic_iff_forall.mp h₁ x hx y hy, isIsotropic_iff_forall.mp h₂ x hx y hy]

/-- Isotropy of a submodule `V` is closed under scalar multiplication of bilinear forms. -/
lemma isIsotropic_smul {B : BilinForm R E} {V : Submodule R E} (c : R) (h : IsIsotropic B V) :
    IsIsotropic (c • B) V :=
  isIsotropic_iff_forall.mpr fun x hx y hy ↦ by
    simp [isIsotropic_iff_forall.mp h x hx y hy]

/-- Isotropy of a submodule `V` is closed under finite sums of bilinear forms. -/
lemma isIsotropic_sum {ι : Type*} (s : Finset ι) (B : ι → BilinForm R E) {V : Submodule R E}
    (h : ∀ i ∈ s, IsIsotropic (B i) V) : IsIsotropic (∑ i ∈ s, B i) V :=
  isIsotropic_iff_forall.mpr fun x hx y hy ↦ by
    rw [sum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ isIsotropic_iff_forall.mp (h i hi) x hx y hy

/-- A submodule `U ≤ W` is isotropic for `B.restrict W` iff `U.map W.subtype` is isotropic for
`B`. -/
lemma isIsotropic_restrict_iff {B : BilinForm R E} {W : Submodule R E} {U : Submodule R W} :
    IsIsotropic (B.restrict W) U ↔ IsIsotropic B (U.map W.subtype) := by
  simp only [isIsotropic_iff_forall, Submodule.mem_map, Submodule.coe_subtype,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, restrict_apply]
  rfl

/-- Pullback `B.comp f f` along any linear map preserves the alternating property. -/
lemma isAlt_comp {B : BilinForm R E} (hB : B.IsAlt) (f : M →ₗ[R] E) : (B.comp f f).IsAlt :=
  fun x ↦ hB (f x)

/-- Any finite sum of alternating bilinear forms is alternating. -/
lemma isAlt_sum {ι : Type*} (s : Finset ι) (B : ι → BilinForm R E)
    (h : ∀ i ∈ s, (B i).IsAlt) : (∑ i ∈ s, B i).IsAlt := fun x ↦ by
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ h i hi x

end ClosureSemiring

/-! ### Part 2: Quotient-Level Induced Dual Morphism for Isotropic Submodules -/

section QuotientInduced

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- Given a bilinear form `B` on `E` and an isotropic submodule `V ≤ E`, the **induced dual
morphism** `B.isotropicInducedMap hV : V →ₗ[R] Module.Dual R (E ⧸ V)` sends `v : V` to the
descended functional `[e] ↦ B v e`. -/
def isotropicInducedMap (B : BilinForm R E) {V : Submodule R E} (hV : IsIsotropic B V) :
    V →ₗ[R] Module.Dual R (E ⧸ V) where
  toFun v := V.liftQ (B v) fun y hy ↦ by
    rw [LinearMap.mem_ker]
    exact isIsotropic_iff_forall.mp hV v v.2 y hy
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/-- Definitional unfolding of `LinearMap.BilinForm.isotropicInducedMap`. -/
lemma isotropicInducedMap_def (B : BilinForm R E) {V : Submodule R E} (hV : IsIsotropic B V)
    (v : V) :
    B.isotropicInducedMap hV v =
      V.liftQ (B v) fun y hy ↦ by
        rw [LinearMap.mem_ker]
        exact isIsotropic_iff_forall.mp hV v v.2 y hy := rfl

@[simp, grind =]
lemma isotropicInducedMap_apply_mk (B : BilinForm R E) {V : Submodule R E} (hV : IsIsotropic B V)
    (v : V) (e : E) :
    B.isotropicInducedMap hV v (Submodule.Quotient.mk e) = B v e := rfl

/-- `isotropicInducedMap` is additive in the bilinear form. -/
lemma isotropicInducedMap_add {B₁ B₂ : BilinForm R E} {V : Submodule R E}
    (h₁ : IsIsotropic B₁ V) (h₂ : IsIsotropic B₂ V) :
    (B₁ + B₂).isotropicInducedMap (isIsotropic_add h₁ h₂) =
      B₁.isotropicInducedMap h₁ + B₂.isotropicInducedMap h₂ := by
  ext v x; simp

/-- `isotropicInducedMap` is homogeneous in the bilinear form. -/
lemma isotropicInducedMap_smul {B : BilinForm R E} {V : Submodule R E} (c : R)
    (h : IsIsotropic B V) :
    (c • B).isotropicInducedMap (isIsotropic_smul c h) = c • B.isotropicInducedMap h := by
  ext v x; simp

/-- Adding the pullback `α.comp V.mkQ V.mkQ` of any bilinear form `α` on `E ⧸ V` preserves
isotropy of `V`. -/
theorem isIsotropic_add_comp_mkQ {B : BilinForm R E} {V : Submodule R E} (hV : IsIsotropic B V)
    (α : BilinForm R (E ⧸ V)) :
    IsIsotropic (B + α.comp V.mkQ V.mkQ) V :=
  isIsotropic_add hV <| isIsotropic_iff_forall.mpr fun x hx y hy ↦ by
    simp [comp_apply, (Submodule.Quotient.mk_eq_zero V).mpr hx,
      (Submodule.Quotient.mk_eq_zero V).mpr hy]

/-- Adding the pullback `α.comp V.mkQ V.mkQ` of any bilinear form `α` on `E ⧸ V` leaves
`isotropicInducedMap` unchanged. -/
@[grind =]
theorem isotropicInducedMap_add_comp_mkQ {B : BilinForm R E} {V : Submodule R E}
    (hV : IsIsotropic B V) (α : BilinForm R (E ⧸ V)) :
    (B + α.comp V.mkQ V.mkQ).isotropicInducedMap (isIsotropic_add_comp_mkQ hV α) =
      B.isotropicInducedMap hV := by
  ext v x
  simp [comp_apply, (Submodule.Quotient.mk_eq_zero V).mpr v.2]

/-- Over any commutative ring `R`, if `B` is left-separating and `V ≤ E` is isotropic, then
`B.isotropicInducedMap hV` is injective. -/
theorem isotropicInducedMap_injective_of_separatingLeft {B : BilinForm R E} {V : Submodule R E}
    (hsep : B.SeparatingLeft) (hV : IsIsotropic B V) :
    Function.Injective (B.isotropicInducedMap hV) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  exact Subtype.ext <| hsep v fun e ↦ by
    simpa using LinearMap.congr_fun hv (Submodule.Quotient.mk e)

/-- **Unconditional injectivity of `isotropicInducedMap`**: over any commutative ring `R`, if `B`
is nondegenerate and `V ≤ E` is isotropic, then
`B.isotropicInducedMap hV : V →ₗ[R] Module.Dual R (E ⧸ V)` is injective. -/
theorem isotropicInducedMap_injective {B : BilinForm R E} {V : Submodule R E}
    (hnd : B.Nondegenerate) (hV : IsIsotropic B V) :
    Function.Injective (B.isotropicInducedMap hV) :=
  isotropicInducedMap_injective_of_separatingLeft hnd.1 hV

end QuotientInduced

/-! ### Part 3: Split Tangent–Cotangent Coupling Maps and Nondegeneracy Criteria -/

section SplitMaps

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- For a bilinear form `B` on `V × W`, the **split induced dual map**
`B.splitInducedMap : V →ₗ[R] Module.Dual R W` sends `v : V` to `w ↦ B (v, 0) (0, w)`. -/
def splitInducedMap (B : BilinForm R (V × W)) : V →ₗ[R] Module.Dual R W :=
  B.compl₁₂ (LinearMap.inl R V W) (LinearMap.inr R V W)

/-- Definitional unfolding of `LinearMap.BilinForm.splitInducedMap`. -/
lemma splitInducedMap_def (B : BilinForm R (V × W)) :
    B.splitInducedMap = B.compl₁₂ (LinearMap.inl R V W) (LinearMap.inr R V W) := rfl

@[simp, grind =]
lemma splitInducedMap_apply (B : BilinForm R (V × W)) (v : V) (w : W) :
    B.splitInducedMap v w = B (v, 0) (0, w) := rfl

@[simp]
lemma splitInducedMap_zero : (0 : BilinForm R (V × W)).splitInducedMap = 0 := rfl

@[simp]
lemma splitInducedMap_add (B₁ B₂ : BilinForm R (V × W)) :
    (B₁ + B₂).splitInducedMap = B₁.splitInducedMap + B₂.splitInducedMap := rfl

@[simp]
lemma splitInducedMap_smul (c : R) (B : BilinForm R (V × W)) :
    (c • B).splitInducedMap = c • B.splitInducedMap := rfl

@[simp]
lemma splitInducedMap_sum {ι : Type*} (s : Finset ι) (B : ι → BilinForm R (V × W)) :
    (∑ i ∈ s, B i).splitInducedMap = ∑ i ∈ s, (B i).splitInducedMap := by
  ext v w; simp

/-- For a bilinear form `B` on `V × W`, the **split dual map**
`B.splitDualMap : W →ₗ[R] Module.Dual R V` sends `w : W` to `v ↦ B (0, w) (v, 0)`. -/
def splitDualMap (B : BilinForm R (V × W)) : W →ₗ[R] Module.Dual R V :=
  B.compl₁₂ (LinearMap.inr R V W) (LinearMap.inl R V W)

/-- Definitional unfolding of `LinearMap.BilinForm.splitDualMap`. -/
lemma splitDualMap_def (B : BilinForm R (V × W)) :
    B.splitDualMap = B.compl₁₂ (LinearMap.inr R V W) (LinearMap.inl R V W) := rfl

@[simp, grind =]
lemma splitDualMap_apply (B : BilinForm R (V × W)) (w : W) (v : V) :
    B.splitDualMap w v = B (0, w) (v, 0) := rfl

@[simp]
lemma splitDualMap_zero : (0 : BilinForm R (V × W)).splitDualMap = 0 := rfl

@[simp]
lemma splitDualMap_add (B₁ B₂ : BilinForm R (V × W)) :
    (B₁ + B₂).splitDualMap = B₁.splitDualMap + B₂.splitDualMap := rfl

@[simp]
lemma splitDualMap_smul (c : R) (B : BilinForm R (V × W)) :
    (c • B).splitDualMap = c • B.splitDualMap := rfl

@[simp]
lemma splitDualMap_sum {ι : Type*} (s : Finset ι) (B : ι → BilinForm R (V × W)) :
    (∑ i ∈ s, B i).splitDualMap = ∑ i ∈ s, (B i).splitDualMap := by
  ext w v; simp

/-- For an alternating bilinear form `B` on `V × W`, `splitDualMap` is the negative transpose of
`splitInducedMap`: `B.splitDualMap w v = -B.splitInducedMap v w`. -/
lemma splitDualMap_apply_eq_neg_splitInducedMap {B : BilinForm R (V × W)} (hB : B.IsAlt)
    (w : W) (v : V) :
    B.splitDualMap w v = -B.splitInducedMap v w :=
  (hB.neg_eq (v, 0) (0, w)).symm

/-- `V × {0}` is isotropic for `B` iff `B (v₁, 0) (v₂, 0) = 0` for all `v₁, v₂ : V`. -/
lemma isIsotropic_range_inl_iff {B : BilinForm R (V × W)} :
    IsIsotropic B (LinearMap.range (LinearMap.inl R V W)) ↔
      ∀ v₁ v₂ : V, B (v₁, 0) (v₂, 0) = 0 := by
  rw [isIsotropic_iff_forall]; simp

/-- `{0} × W` is isotropic for `B` iff `B (0, w₁) (0, w₂) = 0` for all `w₁, w₂ : W`. -/
lemma isIsotropic_range_inr_iff {B : BilinForm R (V × W)} :
    IsIsotropic B (LinearMap.range (LinearMap.inr R V W)) ↔
      ∀ w₁ w₂ : W, B (0, w₁) (0, w₂) = 0 := by
  rw [isIsotropic_iff_forall]; simp

/-- Adding a base pullback `α.comp (LinearMap.snd R V W) (LinearMap.snd R V W)` preserves isotropy
of `V × {0}`. -/
theorem isIsotropic_range_inl_add_comp_snd {B : BilinForm R (V × W)}
    (hV : IsIsotropic B (LinearMap.range (LinearMap.inl R V W))) (α : BilinForm R W) :
    IsIsotropic (B + α.comp (LinearMap.snd R V W) (LinearMap.snd R V W))
      (LinearMap.range (LinearMap.inl R V W)) :=
  isIsotropic_range_inl_iff.mpr fun v₁ v₂ ↦ by
    simp [comp_apply, isIsotropic_range_inl_iff.mp hV v₁ v₂]

/-- The split induced dual map of any base pullback
`α.comp (LinearMap.snd R V W) (LinearMap.snd R V W)` vanishes identically. -/
@[simp, grind =]
theorem splitInducedMap_comp_snd (α : BilinForm R W) :
    (α.comp (LinearMap.snd R V W) (LinearMap.snd R V W)).splitInducedMap = 0 := by
  ext v w; simp [comp_apply]

/-- The split dual map of any base pullback `α.comp (LinearMap.snd R V W) (LinearMap.snd R V W)`
vanishes identically. -/
@[simp, grind =]
theorem splitDualMap_comp_snd (α : BilinForm R W) :
    (α.comp (LinearMap.snd R V W) (LinearMap.snd R V W)).splitDualMap = 0 := by
  ext w v; simp [comp_apply]

/-- Adding a base pullback `α.comp (LinearMap.snd R V W) (LinearMap.snd R V W)` leaves
`splitInducedMap` unchanged. -/
@[grind =]
theorem splitInducedMap_add_comp_snd (B : BilinForm R (V × W)) (α : BilinForm R W) :
    (B + α.comp (LinearMap.snd R V W) (LinearMap.snd R V W)).splitInducedMap =
      B.splitInducedMap := by
  simp

/-- Adding a base pullback `α.comp (LinearMap.snd R V W) (LinearMap.snd R V W)` leaves
`splitDualMap` unchanged. -/
@[grind =]
theorem splitDualMap_add_comp_snd (B : BilinForm R (V × W)) (α : BilinForm R W) :
    (B + α.comp (LinearMap.snd R V W) (LinearMap.snd R V W)).splitDualMap =
      B.splitDualMap := by
  simp

/-- Over any commutative ring `R`, if `B` on `V × W` is left-separating and `V × {0}` is
isotropic, then `B.splitInducedMap` is injective. -/
theorem splitInducedMap_injective_of_separatingLeft {B : BilinForm R (V × W)}
    (hsep : B.SeparatingLeft) (hV : IsIsotropic B (LinearMap.range (LinearMap.inl R V W))) :
    Function.Injective B.splitInducedMap := by
  have hV' := isIsotropic_range_inl_iff.mp hV
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hpair : ((v, (0 : W)) : V × W) = 0 := hsep (v, 0) fun ⟨v', w'⟩ ↦ by
    have hdecomp : (v', w') = (v', 0) + (0, w') := by ext <;> simp
    rw [hdecomp, map_add, hV' v v', zero_add]
    simpa using LinearMap.congr_fun hv w'
  exact (Prod.ext_iff.mp hpair).1

/-- Over any commutative ring `R`, if `B` on `V × W` is nondegenerate and `V × {0}` is isotropic,
then `B.splitInducedMap` is injective. -/
theorem splitInducedMap_injective {B : BilinForm R (V × W)} (hnd : B.Nondegenerate)
    (hV : IsIsotropic B (LinearMap.range (LinearMap.inl R V W))) :
    Function.Injective B.splitInducedMap :=
  splitInducedMap_injective_of_separatingLeft hnd.1 hV

/-- Over any commutative ring `R`, if `B` on `V × W` is left-separating and `{0} × W` is
isotropic, then `B.splitDualMap` is injective. -/
theorem splitDualMap_injective_of_separatingLeft {B : BilinForm R (V × W)}
    (hsep : B.SeparatingLeft) (hW : IsIsotropic B (LinearMap.range (LinearMap.inr R V W))) :
    Function.Injective B.splitDualMap := by
  have hW' := isIsotropic_range_inr_iff.mp hW
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have hpair : (((0 : V), w) : V × W) = 0 := hsep (0, w) fun ⟨v', w'⟩ ↦ by
    have hdecomp : (v', w') = (v', 0) + (0, w') := by ext <;> simp
    rw [hdecomp, map_add, hW' w w', add_zero]
    simpa using LinearMap.congr_fun hw v'
  exact (Prod.ext_iff.mp hpair).2

/-- Over any commutative ring `R`, if `B` on `V × W` is nondegenerate and `{0} × W` is isotropic,
then `B.splitDualMap` is injective. -/
theorem splitDualMap_injective {B : BilinForm R (V × W)} (hnd : B.Nondegenerate)
    (hW : IsIsotropic B (LinearMap.range (LinearMap.inr R V W))) :
    Function.Injective B.splitDualMap :=
  splitDualMap_injective_of_separatingLeft hnd.1 hW

/-- **Ring-level sufficient condition for left separation on `V × W`**: over any commutative ring
`R`, if `V × {0}` is isotropic and both `B.splitInducedMap` and `B.splitDualMap` are injective,
then `B` is left-separating (without reflexivity and for any restriction on `{0} × W`). -/
theorem separatingLeft_of_isIsotropic_range_inl_of_injective {B : BilinForm R (V × W)}
    (hV : IsIsotropic B (LinearMap.range (LinearMap.inl R V W)))
    (h₁ : Function.Injective B.splitInducedMap) (h₂ : Function.Injective B.splitDualMap) :
    B.SeparatingLeft := by
  have hV' := isIsotropic_range_inl_iff.mp hV
  rintro ⟨v, w⟩ h
  have hw0 : w = 0 := h₂ <| LinearMap.ext fun v' ↦ by
    have hv' : B (v, w) (v', 0) = 0 := h (v', 0)
    have hdecomp : (v, w) = (v, 0) + (0, w) := by ext <;> simp
    rw [hdecomp, map_add, LinearMap.add_apply, hV' v v', zero_add] at hv'
    simpa using hv'
  subst hw0
  exact Prod.ext (h₁ <| LinearMap.ext fun w' ↦ by simpa using h (0, w')) rfl

/-- **Ring-level sufficient condition for nondegeneracy on `V × W`**: over any commutative ring
`R`, if `B` is reflexive (in particular alternating or symmetric), `V × {0}` is isotropic, and
both `B.splitInducedMap` and `B.splitDualMap` are injective, then `B` is nondegenerate. -/
theorem nondegenerate_of_isIsotropic_range_inl_of_injective {B : BilinForm R (V × W)}
    (hB : B.IsRefl) (hV : IsIsotropic B (LinearMap.range (LinearMap.inl R V W)))
    (h₁ : Function.Injective B.splitInducedMap) (h₂ : Function.Injective B.splitDualMap) :
    B.Nondegenerate :=
  have hleft := separatingLeft_of_isIsotropic_range_inl_of_injective hV h₁ h₂
  ⟨hleft, fun y hy ↦ hleft y fun x ↦ hB.eq_zero (hy x)⟩

/-- **Projective-module sufficient condition on `V × W`**: over any commutative ring `R` with
`[Module.Projective R W]` (in particular over any field `K`), if `B` is reflexive (in particular
alternating), `V × {0}` is isotropic, and `B.splitInducedMap` is bijective, then `B` is
nondegenerate (for any restriction on `{0} × W`). -/
theorem nondegenerate_of_isIsotropic_range_inl_of_bijective [Module.Projective R W]
    {B : BilinForm R (V × W)} (hB : B.IsRefl)
    (hV : IsIsotropic B (LinearMap.range (LinearMap.inl R V W)))
    (hbij : Function.Bijective B.splitInducedMap) :
    B.Nondegenerate := by
  have hV' := isIsotropic_range_inl_iff.mp hV
  have hleft : B.SeparatingLeft := by
    rintro ⟨v, w⟩ h
    have hw0 : w = 0 := (Module.forall_dual_apply_eq_zero_iff R w).mp fun ψ ↦ by
      obtain ⟨v', hv'⟩ := hbij.2 ψ
      have hv0 : B (v', 0) (v, w) = 0 := hB.eq_zero (h (v', 0))
      have hdecomp : (v, w) = (v, 0) + (0, w) := by ext <;> simp
      rw [hdecomp, map_add, hV' v' v, zero_add] at hv0
      simpa [← hv'] using hv0
    subst hw0
    exact Prod.ext (hbij.1 <| LinearMap.ext fun w' ↦ by simpa using h (0, w')) rfl
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ hB.eq_zero (hy x)⟩

/-- **Projective-quotient sufficient condition on `E`**: over any commutative ring `R` with
`[Module.Projective R (E ⧸ V)]` (in particular over any field `K`), if `B` is reflexive (in
particular alternating), `V ≤ E` is isotropic, and `B.isotropicInducedMap hV` is bijective, then
`B` is nondegenerate. -/
theorem nondegenerate_of_bijective_isotropicInducedMap {E : Type*} [AddCommGroup E] [Module R E]
    {B : BilinForm R E} {V : Submodule R E} [Module.Projective R (E ⧸ V)]
    (hB : B.IsRefl) (hV : IsIsotropic B V)
    (hbij : Function.Bijective (B.isotropicInducedMap hV)) :
    B.Nondegenerate := by
  have hleft : B.SeparatingLeft := fun e he ↦ by
    have hmk0 : (Submodule.Quotient.mk e : E ⧸ V) = 0 :=
      (Module.forall_dual_apply_eq_zero_iff R (Submodule.Quotient.mk e : E ⧸ V)).mp fun ψ ↦ by
        obtain ⟨v, hv⟩ := hbij.2 ψ
        rw [← hv, isotropicInducedMap_apply_mk]
        exact hB.eq_zero (he v)
    have heV : e ∈ V := (Submodule.Quotient.mk_eq_zero V).mp hmk0
    have hmap0 : B.isotropicInducedMap hV ⟨e, heV⟩ = 0 := by ext y; simpa using he y
    exact congrArg Subtype.val (hbij.1 (hmap0.trans (map_zero _).symm))
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ hB.eq_zero (hy x)⟩

end SplitMaps

section FieldEquivalences

variable {K E V W : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **Equal-rank nondegeneracy equivalence on `V × W`**: over a field `K` with finite-dimensional
`V` and `W` of equal dimension `Module.finrank K V = Module.finrank K W`, a reflexive (in
particular alternating) bilinear form `B` on `V × W` with isotropic `V × {0}` is nondegenerate
if and only if `B.splitInducedMap : V →ₗ[K] Module.Dual K W` is bijective. -/
theorem nondegenerate_iff_bijective_splitInducedMap_of_finrank_eq
    [FiniteDimensional K V] [FiniteDimensional K W] {B : BilinForm K (V × W)}
    (hB : B.IsRefl) (hV : IsIsotropic B (LinearMap.range (LinearMap.inl K V W)))
    (hdim : Module.finrank K V = Module.finrank K W) :
    B.Nondegenerate ↔ Function.Bijective B.splitInducedMap := by
  refine ⟨fun hnd ↦ ?_, nondegenerate_of_isIsotropic_range_inl_of_bijective hB hV⟩
  have hinj := splitInducedMap_injective hnd hV
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdim.trans (Subspace.dual_finrank_eq (K := K) (V := W)).symm)).mp hinj⟩

/-- **Equal-rank quotient nondegeneracy equivalence on `E`**: for a finite-dimensional `K`-vector
space `E` and an isotropic subspace `V ≤ E` satisfying
`Module.finrank K V = Module.finrank K (E ⧸ V)`, a reflexive (in particular alternating) bilinear
form `B` on `E` is nondegenerate if and only if
`B.isotropicInducedMap hV : V →ₗ[K] Module.Dual K (E ⧸ V)` is bijective. -/
theorem nondegenerate_iff_bijective_isotropicInducedMap_of_finrank_eq
    [FiniteDimensional K E] {B : BilinForm K E} {V : Submodule K E}
    (hB : B.IsRefl) (hV : IsIsotropic B V)
    (hdim : Module.finrank K V = Module.finrank K (E ⧸ V)) :
    B.Nondegenerate ↔ Function.Bijective (B.isotropicInducedMap hV) := by
  refine ⟨fun hnd ↦ ?_, nondegenerate_of_bijective_isotropicInducedMap hB hV⟩
  have hinj := isotropicInducedMap_injective hnd hV
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdim.trans (Subspace.dual_finrank_eq (K := K) (V := E ⧸ V)).symm)).mp hinj⟩

/-- **Doubly isotropic nondegeneracy equivalence (without equal-rank assumption)**: over a field
`K` with finite-dimensional `V` and `W`, if `B` is reflexive (in particular alternating) and both
`V × {0}` and `{0} × W` are isotropic, then `B` is nondegenerate if and only if
`B.splitInducedMap : V →ₗ[K] Module.Dual K W` is bijective. -/
theorem nondegenerate_iff_bijective_splitInducedMap_of_isIsotropic_range_inr
    [FiniteDimensional K V] [FiniteDimensional K W] {B : BilinForm K (V × W)}
    (hB : B.IsRefl) (hV : IsIsotropic B (LinearMap.range (LinearMap.inl K V W)))
    (hW : IsIsotropic B (LinearMap.range (LinearMap.inr K V W))) :
    B.Nondegenerate ↔ Function.Bijective B.splitInducedMap := by
  refine ⟨fun hnd ↦ ?_, nondegenerate_of_isIsotropic_range_inl_of_bijective hB hV⟩
  have h1 : Module.finrank K V ≤ Module.finrank K W :=
    (LinearMap.finrank_le_finrank_of_injective (splitInducedMap_injective hnd hV)).trans_eq
      Subspace.dual_finrank_eq
  have h2 : Module.finrank K W ≤ Module.finrank K V :=
    (LinearMap.finrank_le_finrank_of_injective (splitDualMap_injective hnd hW)).trans_eq
      Subspace.dual_finrank_eq
  exact (nondegenerate_iff_bijective_splitInducedMap_of_finrank_eq hB hV
    (le_antisymm h1 h2)).mp hnd

end FieldEquivalences

/-! ### Part 4: Weighted Averaging of Alternating Forms -/

section WeightedAveraging

variable {R E V W ι : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private lemma bijective_smul_of_isUnit {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {c : R} (hc : IsUnit c) {φ : M₁ →ₗ[R] M₂}
    (hφ : Function.Bijective φ) : Function.Bijective (c • φ) := by
  obtain ⟨u, rfl⟩ := hc
  refine ⟨fun x y hxy ↦ hφ.1 ?_, fun y ↦ ?_⟩
  · simpa [LinearMap.smul_apply, Units.smul_def, smul_smul] using
      congrArg (fun z : M₂ ↦ (u⁻¹ : Rˣ) • z) hxy
  · obtain ⟨x, hx⟩ := hφ.2 ((u⁻¹ : Rˣ) • y)
    exact ⟨x, by simp [LinearMap.smul_apply, hx, Units.smul_def, smul_smul]⟩

/-- Any finite `R`-weighted sum of alternating bilinear forms is alternating. -/
theorem isAlt_weighted_sum (s : Finset ι) (w : ι → R) (B : ι → BilinForm R E)
    (hB : ∀ i ∈ s, (B i).IsAlt) : (∑ i ∈ s, w i • B i).IsAlt :=
  isAlt_sum s (fun i ↦ w i • B i) fun i hi ↦ (hB i hi).smul (w i)

/-- Any finite `R`-weighted sum of bilinear forms keeping `L` isotropic keeps `L` isotropic. -/
theorem isIsotropic_weighted_sum (s : Finset ι) (w : ι → R) (B : ι → BilinForm R E)
    {L : Submodule R E} (hL : ∀ i ∈ s, IsIsotropic (B i) L) :
    IsIsotropic (∑ i ∈ s, w i • B i) L :=
  isIsotropic_sum s (fun i ↦ w i • B i) fun i hi ↦ isIsotropic_smul (w i) (hL i hi)

/-- `splitInducedMap` commutes with finite weighted sums of bilinear forms. -/
theorem splitInducedMap_weighted_sum (s : Finset ι) (w : ι → R) (B : ι → BilinForm R (V × W)) :
    (∑ i ∈ s, w i • B i).splitInducedMap = ∑ i ∈ s, w i • (B i).splitInducedMap := by simp

/-- If every `B i` (`i ∈ s`) has the same `splitInducedMap = φ`, then the weighted sum
`∑ i ∈ s, w i • B i` has `splitInducedMap = (∑ i ∈ s, w i) • φ`. -/
theorem splitInducedMap_weighted_sum_of_eq (s : Finset ι) (w : ι → R)
    (B : ι → BilinForm R (V × W)) {φ : V →ₗ[R] Module.Dual R W}
    (hsame : ∀ i ∈ s, (B i).splitInducedMap = φ) :
    (∑ i ∈ s, w i • B i).splitInducedMap = (∑ i ∈ s, w i) • φ := by
  rw [splitInducedMap_weighted_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hsame i hi]

/-- If every `B i` (`i ∈ s`) shares a bijective `splitInducedMap = φ` and `∑ i ∈ s, w i` is a
unit in `R`, then `(∑ i ∈ s, w i • B i).splitInducedMap` is bijective. -/
theorem bijective_splitInducedMap_weighted_sum (s : Finset ι) (w : ι → R)
    (B : ι → BilinForm R (V × W)) {φ : V →ₗ[R] Module.Dual R W}
    (hsame : ∀ i ∈ s, (B i).splitInducedMap = φ) (hφ : Function.Bijective φ)
    (hw : IsUnit (∑ i ∈ s, w i)) :
    Function.Bijective (∑ i ∈ s, w i • B i).splitInducedMap := by
  rw [splitInducedMap_weighted_sum_of_eq s w B hsame]
  exact bijective_smul_of_isUnit hw hφ

/-- **Weighted-averaging nondegeneracy on `V × W`**: over any commutative ring `R` with
`[Module.Projective R W]` (in particular over any field `K`), if a finite family `B i` of
alternating bilinear forms on `V × W` keeps `V × {0}` isotropic and shares a bijective
`splitInducedMap = φ`, and `IsUnit (∑ i ∈ s, w i)`, then `∑ i ∈ s, w i • B i` is nondegenerate. -/
theorem nondegenerate_weighted_sum_split [Module.Projective R W] (s : Finset ι) (w : ι → R)
    (B : ι → BilinForm R (V × W)) {φ : V →ₗ[R] Module.Dual R W}
    (hB : ∀ i ∈ s, (B i).IsAlt)
    (hV : ∀ i ∈ s, IsIsotropic (B i) (LinearMap.range (LinearMap.inl R V W)))
    (hsame : ∀ i ∈ s, (B i).splitInducedMap = φ) (hφ : Function.Bijective φ)
    (hw : IsUnit (∑ i ∈ s, w i)) :
    (∑ i ∈ s, w i • B i).Nondegenerate :=
  nondegenerate_of_isIsotropic_range_inl_of_bijective (isAlt_weighted_sum s w B hB).isRefl
    (isIsotropic_weighted_sum s w B hV)
    (bijective_splitInducedMap_weighted_sum s w B hsame hφ hw)

/-- Affine-combination specialization (`∑ i ∈ s, w i = 1`) of
`nondegenerate_weighted_sum_split`. -/
theorem nondegenerate_weighted_sum_split_of_sum_eq_one [Module.Projective R W] (s : Finset ι)
    (w : ι → R) (B : ι → BilinForm R (V × W)) {φ : V →ₗ[R] Module.Dual R W}
    (hB : ∀ i ∈ s, (B i).IsAlt)
    (hV : ∀ i ∈ s, IsIsotropic (B i) (LinearMap.range (LinearMap.inl R V W)))
    (hsame : ∀ i ∈ s, (B i).splitInducedMap = φ) (hφ : Function.Bijective φ)
    (hw : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i • B i).Nondegenerate :=
  nondegenerate_weighted_sum_split s w B hB hV hsame hφ (hw ▸ isUnit_one)

/-- `isotropicInducedMap` commutes with finite weighted sums of bilinear forms keeping `V`
isotropic. -/
theorem isotropicInducedMap_weighted_sum (s : Finset ι) (w : ι → R) (B : ι → BilinForm R E)
    {V : Submodule R E} (hV : ∀ i, IsIsotropic (B i) V) :
    (∑ i ∈ s, w i • B i).isotropicInducedMap
        (isIsotropic_weighted_sum s w B fun i _ ↦ hV i) =
      ∑ i ∈ s, w i • (B i).isotropicInducedMap (hV i) := by
  ext v x; simp

/-- If every `B i` (`i ∈ s`) keeps `V` isotropic and induces `φ : V →ₗ[R] Module.Dual R (E ⧸ V)`,
then the weighted sum `∑ i ∈ s, w i • B i` induces `(∑ i ∈ s, w i) • φ`. -/
theorem isotropicInducedMap_weighted_sum_of_eq (s : Finset ι) (w : ι → R) (B : ι → BilinForm R E)
    {V : Submodule R E} (hV : ∀ i ∈ s, IsIsotropic (B i) V) {φ : V →ₗ[R] Module.Dual R (E ⧸ V)}
    (hsame : ∀ (i : ι) (hi : i ∈ s), (B i).isotropicInducedMap (hV i hi) = φ) :
    (∑ i ∈ s, w i • B i).isotropicInducedMap (isIsotropic_weighted_sum s w B hV) =
      (∑ i ∈ s, w i) • φ := by
  ext v x
  calc
    (∑ i ∈ s, w i • B i).isotropicInducedMap (isIsotropic_weighted_sum s w B hV) v
        (Submodule.Quotient.mk x)
      = ∑ i ∈ s, w i * B i v x := by simp
    _ = ∑ i ∈ s, w i * φ v (Submodule.Quotient.mk x) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [← hsame i hi, isotropicInducedMap_apply_mk]
    _ = ((∑ i ∈ s, w i) • φ) v (Submodule.Quotient.mk x) := by rw [← Finset.sum_mul]; rfl

/-- If every `B i` (`i ∈ s`) keeps `V` isotropic with common bijective `isotropicInducedMap = φ`
and `IsUnit (∑ i ∈ s, w i)`, then the weighted sum has bijective `isotropicInducedMap`. -/
theorem bijective_isotropicInducedMap_weighted_sum (s : Finset ι) (w : ι → R)
    (B : ι → BilinForm R E) {V : Submodule R E} (hV : ∀ i ∈ s, IsIsotropic (B i) V)
    {φ : V →ₗ[R] Module.Dual R (E ⧸ V)}
    (hsame : ∀ (i : ι) (hi : i ∈ s), (B i).isotropicInducedMap (hV i hi) = φ)
    (hφ : Function.Bijective φ) (hw : IsUnit (∑ i ∈ s, w i)) :
    Function.Bijective
      ((∑ i ∈ s, w i • B i).isotropicInducedMap (isIsotropic_weighted_sum s w B hV)) := by
  rw [isotropicInducedMap_weighted_sum_of_eq s w B hV hsame]
  exact bijective_smul_of_isUnit hw hφ

/-- **Weighted-averaging nondegeneracy on `E` with isotropic `V ≤ E`**: over any commutative ring
`R` with `[Module.Projective R (E ⧸ V)]` (in particular over any field `K`), if a finite family
`B i` of alternating bilinear forms on `E` keeps `V` isotropic with common bijective
`isotropicInducedMap = φ`, and `IsUnit (∑ i ∈ s, w i)`, then `∑ i ∈ s, w i • B i` is
nondegenerate. -/
theorem nondegenerate_weighted_sum_isotropic (s : Finset ι) (w : ι → R) (B : ι → BilinForm R E)
    {V : Submodule R E} [Module.Projective R (E ⧸ V)] (hB : ∀ i ∈ s, (B i).IsAlt)
    (hV : ∀ i ∈ s, IsIsotropic (B i) V) {φ : V →ₗ[R] Module.Dual R (E ⧸ V)}
    (hsame : ∀ (i : ι) (hi : i ∈ s), (B i).isotropicInducedMap (hV i hi) = φ)
    (hφ : Function.Bijective φ) (hw : IsUnit (∑ i ∈ s, w i)) :
    (∑ i ∈ s, w i • B i).Nondegenerate :=
  nondegenerate_of_bijective_isotropicInducedMap (isAlt_weighted_sum s w B hB).isRefl
    (isIsotropic_weighted_sum s w B hV)
    (bijective_isotropicInducedMap_weighted_sum s w B hV hsame hφ hw)

/-- Affine-combination specialization (`∑ i ∈ s, w i = 1`) of
`nondegenerate_weighted_sum_isotropic`. -/
theorem nondegenerate_weighted_sum_isotropic_of_sum_eq_one (s : Finset ι) (w : ι → R)
    (B : ι → BilinForm R E) {V : Submodule R E} [Module.Projective R (E ⧸ V)]
    (hB : ∀ i ∈ s, (B i).IsAlt) (hV : ∀ i ∈ s, IsIsotropic (B i) V)
    {φ : V →ₗ[R] Module.Dual R (E ⧸ V)}
    (hsame : ∀ (i : ι) (hi : i ∈ s), (B i).isotropicInducedMap (hV i hi) = φ)
    (hφ : Function.Bijective φ) (hw : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i • B i).Nondegenerate :=
  nondegenerate_weighted_sum_isotropic s w B hB hV hsame hφ (hw ▸ isUnit_one)

end WeightedAveraging

/-! ### Part 5: Canonical Cotangent Coupling and `[Nontrivial]` Witnesses -/

section CotangentCoupling

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The split induced dual map of `cotangent R V` is `Module.Dual.eval R V`. -/
@[simp, grind =]
theorem splitInducedMap_cotangent :
    (cotangent R V).splitInducedMap = Module.Dual.eval R V := by
  ext v ξ; simp [cotangent_apply]

/-- The split dual map of `cotangent R V` is `-LinearMap.id`. -/
@[simp, grind =]
theorem splitDualMap_cotangent :
    (cotangent R V).splitDualMap = -LinearMap.id := by
  ext ξ v; simp [cotangent_apply]

/-- When `V` is reflexive (in particular finite-dimensional over a field),
`(cotangent R V).splitInducedMap` is bijective. -/
theorem bijective_splitInducedMap_cotangent [Module.IsReflexive R V] :
    Function.Bijective (cotangent R V).splitInducedMap := by
  rw [splitInducedMap_cotangent]
  exact Module.bijective_dual_eval R V

/-- Any twisted cotangent form `cotangent R V + α.comp snd snd` obtained by adding the pullback of
an alternating form `α` on `Module.Dual R V` is nondegenerate whenever `V` is reflexive and
`Module.Dual R V` is projective (in particular for any finite-dimensional vector space over a
field). -/
theorem nondegenerate_cotangent_add_comp_snd [Module.IsReflexive R V]
    [Module.Projective R (Module.Dual R V)] {α : BilinForm R (Module.Dual R V)}
    (hα : α.IsAlt) :
    LinearMap.BilinForm.Nondegenerate
      (cotangent R V +
        α.comp (LinearMap.snd R V (Module.Dual R V)) (LinearMap.snd R V (Module.Dual R V))) := by
  let B : BilinForm R (V × Module.Dual R V) :=
    cotangent R V +
      α.comp (LinearMap.snd R V (Module.Dual R V)) (LinearMap.snd R V (Module.Dual R V))
  have halt : B.IsAlt := isAlt_cotangent.add (isAlt_comp hα _)
  have hV : IsIsotropic B (LinearMap.range (LinearMap.inl R V (Module.Dual R V))) :=
    isIsotropic_range_inl_add_comp_snd
      ((isLagrangian_cotangentZeroSection (R := R) (M := V)).isIsotropic) α
  have hbij : Function.Bijective B.splitInducedMap := by
    rw [show B.splitInducedMap = (cotangent R V).splitInducedMap from
      splitInducedMap_add_comp_snd (cotangent R V) α]
    exact bijective_splitInducedMap_cotangent
  exact nondegenerate_of_isIsotropic_range_inl_of_bijective halt.isRefl hV hbij

end CotangentCoupling

section SharpnessAndWitnesses

/-- **Equal-rank sharpness counterexample**: alternating bilinear form on
`(Fin 1 → ℚ) × (Fin 3 → ℚ)` given by
`((v, w), (v', w')) ↦ v 0 * w' 0 - v' 0 * w 0 + w 1 * w' 2 - w 2 * w' 1`. -/
def unequalRankSymplecticForm : BilinForm ℚ ((Fin 1 → ℚ) × (Fin 3 → ℚ)) :=
  (LinearMap.mul ℚ ℚ).compl₁₂
      ((LinearMap.proj (R := ℚ) (0 : Fin 1)).comp (LinearMap.fst ℚ _ _))
      ((LinearMap.proj (R := ℚ) (0 : Fin 3)).comp (LinearMap.snd ℚ _ _)) -
    (LinearMap.mul ℚ ℚ).compl₁₂
      ((LinearMap.proj (R := ℚ) (0 : Fin 3)).comp (LinearMap.snd ℚ _ _))
      ((LinearMap.proj (R := ℚ) (0 : Fin 1)).comp (LinearMap.fst ℚ _ _)) +
    (LinearMap.mul ℚ ℚ).compl₁₂
      ((LinearMap.proj (R := ℚ) (1 : Fin 3)).comp (LinearMap.snd ℚ _ _))
      ((LinearMap.proj (R := ℚ) (2 : Fin 3)).comp (LinearMap.snd ℚ _ _)) -
    (LinearMap.mul ℚ ℚ).compl₁₂
      ((LinearMap.proj (R := ℚ) (2 : Fin 3)).comp (LinearMap.snd ℚ _ _))
      ((LinearMap.proj (R := ℚ) (1 : Fin 3)).comp (LinearMap.snd ℚ _ _))

/-- Definitional unfolding of `LinearMap.BilinForm.unequalRankSymplecticForm`. -/
lemma unequalRankSymplecticForm_def :
    unequalRankSymplecticForm =
      (LinearMap.mul ℚ ℚ).compl₁₂
          ((LinearMap.proj (R := ℚ) (0 : Fin 1)).comp (LinearMap.fst ℚ _ _))
          ((LinearMap.proj (R := ℚ) (0 : Fin 3)).comp (LinearMap.snd ℚ _ _)) -
        (LinearMap.mul ℚ ℚ).compl₁₂
          ((LinearMap.proj (R := ℚ) (0 : Fin 3)).comp (LinearMap.snd ℚ _ _))
          ((LinearMap.proj (R := ℚ) (0 : Fin 1)).comp (LinearMap.fst ℚ _ _)) +
        (LinearMap.mul ℚ ℚ).compl₁₂
          ((LinearMap.proj (R := ℚ) (1 : Fin 3)).comp (LinearMap.snd ℚ _ _))
          ((LinearMap.proj (R := ℚ) (2 : Fin 3)).comp (LinearMap.snd ℚ _ _)) -
        (LinearMap.mul ℚ ℚ).compl₁₂
          ((LinearMap.proj (R := ℚ) (2 : Fin 3)).comp (LinearMap.snd ℚ _ _))
          ((LinearMap.proj (R := ℚ) (1 : Fin 3)).comp (LinearMap.snd ℚ _ _)) := rfl

@[simp, grind =]
lemma unequalRankSymplecticForm_apply (x y : (Fin 1 → ℚ) × (Fin 3 → ℚ)) :
    unequalRankSymplecticForm x y =
      x.1 0 * y.2 0 - x.2 0 * y.1 0 + x.2 1 * y.2 2 - x.2 2 * y.2 1 := rfl

/-- `unequalRankSymplecticForm` is alternating. -/
theorem isAlt_unequalRankSymplecticForm : unequalRankSymplecticForm.IsAlt := fun x ↦ by
  rw [unequalRankSymplecticForm_apply]; ring

/-- The first factor `(Fin 1 → ℚ) × {0}` is isotropic for `unequalRankSymplecticForm`. -/
theorem isIsotropic_range_inl_unequalRankSymplecticForm :
    IsIsotropic unequalRankSymplecticForm
      (LinearMap.range (LinearMap.inl ℚ (Fin 1 → ℚ) (Fin 3 → ℚ))) :=
  isIsotropic_range_inl_iff.mpr fun _ _ ↦ by simp

/-- `unequalRankSymplecticForm` is nondegenerate. -/
theorem nondegenerate_unequalRankSymplecticForm : unequalRankSymplecticForm.Nondegenerate := by
  have hleft : unequalRankSymplecticForm.SeparatingLeft := by
    rintro ⟨v, w⟩ h
    have hv0 : v 0 = 0 := by simpa using h (0, ![1, 0, 0])
    have hw0 : w 0 = 0 := by simpa using h (![1], 0)
    have hw1 : w 1 = 0 := by simpa using h (0, ![0, 0, 1])
    have hw2 : w 2 = 0 := by simpa using h (0, ![0, 1, 0])
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · fin_cases i; exact hv0
    · fin_cases j <;> assumption
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ isAlt_unequalRankSymplecticForm.isRefl.eq_zero (hy x)⟩

/-- `unequalRankSymplecticForm.splitInducedMap` is injective. -/
theorem injective_splitInducedMap_unequalRankSymplecticForm :
    Function.Injective unequalRankSymplecticForm.splitInducedMap :=
  splitInducedMap_injective nondegenerate_unequalRankSymplecticForm
    isIsotropic_range_inl_unequalRankSymplecticForm

/-- `unequalRankSymplecticForm.splitInducedMap` is not surjective: `w ↦ w 1` is not in its
range. -/
theorem not_surjective_splitInducedMap_unequalRankSymplecticForm :
    ¬ Function.Surjective unequalRankSymplecticForm.splitInducedMap := fun hsurj ↦ by
  obtain ⟨v, hv⟩ := hsurj (LinearMap.proj (R := ℚ) (1 : Fin 3))
  have h1 := LinearMap.congr_fun hv (![0, 1, 0] : Fin 3 → ℚ)
  norm_num at h1

/-- `unequalRankSymplecticForm.splitInducedMap` is not bijective. -/
theorem not_bijective_splitInducedMap_unequalRankSymplecticForm :
    ¬ Function.Bijective unequalRankSymplecticForm.splitInducedMap := fun hbij ↦
  not_surjective_splitInducedMap_unequalRankSymplecticForm hbij.2

/-- Summary sharpness theorem: on `(Fin 1 → ℚ) × (Fin 3 → ℚ)`, `unequalRankSymplecticForm` is
alternating and nondegenerate with isotropic first factor and injective `splitInducedMap`, yet
`splitInducedMap` is neither surjective nor bijective (showing the equal-rank hypothesis in
`nondegenerate_iff_bijective_splitInducedMap_of_finrank_eq` is sharp). -/
theorem unequalRankSymplecticForm_counterexample :
    unequalRankSymplecticForm.IsAlt ∧
      unequalRankSymplecticForm.Nondegenerate ∧
      IsIsotropic unequalRankSymplecticForm
        (LinearMap.range (LinearMap.inl ℚ (Fin 1 → ℚ) (Fin 3 → ℚ))) ∧
      Function.Injective unequalRankSymplecticForm.splitInducedMap ∧
      ¬ Function.Surjective unequalRankSymplecticForm.splitInducedMap ∧
      ¬ Function.Bijective unequalRankSymplecticForm.splitInducedMap :=
  ⟨isAlt_unequalRankSymplecticForm, nondegenerate_unequalRankSymplecticForm,
    isIsotropic_range_inl_unequalRankSymplecticForm,
    injective_splitInducedMap_unequalRankSymplecticForm,
    not_surjective_splitInducedMap_unequalRankSymplecticForm,
    not_bijective_splitInducedMap_unequalRankSymplecticForm⟩

/-- Positive `[Nontrivial]` witness on `Fin 2 → ℚ`: there exist two distinct nondegenerate
alternating forms `B 0 ≠ B 1` on `(Fin 2 → ℚ) × Module.Dual ℚ (Fin 2 → ℚ)` sharing the canonical
bijective `splitInducedMap = Module.Dual.eval ℚ (Fin 2 → ℚ)` with isotropic zero section whose
affine weighted average `(1 / 3) • B 0 + (2 / 3) • B 1` is nondegenerate and alternating. -/
theorem exists_nontrivial_weighted_sum_nondegenerate :
    ∃ (B : Fin 2 → BilinForm ℚ ((Fin 2 → ℚ) × Module.Dual ℚ (Fin 2 → ℚ))) (w : Fin 2 → ℚ),
      B 0 ≠ B 1 ∧
      (∑ i : Fin 2, w i = 1) ∧
      (∀ i, (B i).IsAlt) ∧
      (∀ i, IsIsotropic (B i)
        (LinearMap.range (LinearMap.inl ℚ (Fin 2 → ℚ) (Module.Dual ℚ (Fin 2 → ℚ))))) ∧
      (∀ i, (B i).splitInducedMap = Module.Dual.eval ℚ (Fin 2 → ℚ)) ∧
      (∑ i : Fin 2, w i • B i).IsAlt ∧
      (∑ i : Fin 2, w i • B i).Nondegenerate := by
  let ev₀ : Module.Dual ℚ (Fin 2 → ℚ) →ₗ[ℚ] ℚ := Module.Dual.eval ℚ (Fin 2 → ℚ) ![1, 0]
  let ev₁ : Module.Dual ℚ (Fin 2 → ℚ) →ₗ[ℚ] ℚ := Module.Dual.eval ℚ (Fin 2 → ℚ) ![0, 1]
  let α : BilinForm ℚ (Module.Dual ℚ (Fin 2 → ℚ)) :=
    (LinearMap.mul ℚ ℚ).compl₁₂ ev₀ ev₁ - (LinearMap.mul ℚ ℚ).compl₁₂ ev₁ ev₀
  have hα_alt : α.IsAlt := fun ξ ↦ by change ev₀ ξ * ev₁ ξ - ev₁ ξ * ev₀ ξ = 0; ring
  let B₀ : BilinForm ℚ ((Fin 2 → ℚ) × Module.Dual ℚ (Fin 2 → ℚ)) := cotangent ℚ (Fin 2 → ℚ)
  let B₁ : BilinForm ℚ ((Fin 2 → ℚ) × Module.Dual ℚ (Fin 2 → ℚ)) :=
    B₀ + α.comp (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _)
  let B : Fin 2 → BilinForm ℚ ((Fin 2 → ℚ) × Module.Dual ℚ (Fin 2 → ℚ)) := ![B₀, B₁]
  let w : Fin 2 → ℚ := ![1 / 3, 2 / 3]
  have hne : B 0 ≠ B 1 := fun heq ↦ by
    have hval := LinearMap.congr_fun₂ heq (0, LinearMap.proj (R := ℚ) (0 : Fin 2))
      (0, LinearMap.proj (R := ℚ) (1 : Fin 2))
    simp only [B, B₀, B₁, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.add_apply,
      cotangent_apply, comp_apply, LinearMap.snd_apply, α, ev₀, ev₁, LinearMap.sub_apply,
      LinearMap.compl₁₂_apply, Module.Dual.eval_apply, LinearMap.proj_apply,
      LinearMap.mul_apply'] at hval
    norm_num at hval
  have hw : ∑ i : Fin 2, w i = 1 := by
    simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hB_alt : ∀ i, (B i).IsAlt := fun i ↦ by
    fin_cases i
    · exact isAlt_cotangent
    · exact isAlt_cotangent.add (isAlt_comp hα_alt _)
  have hB_iso : ∀ i, IsIsotropic (B i)
      (LinearMap.range (LinearMap.inl ℚ (Fin 2 → ℚ) (Module.Dual ℚ (Fin 2 → ℚ)))) := fun i ↦ by
    fin_cases i
    · exact (isLagrangian_cotangentZeroSection (R := ℚ) (M := Fin 2 → ℚ)).isIsotropic
    · exact isIsotropic_range_inl_add_comp_snd
        (isLagrangian_cotangentZeroSection (R := ℚ) (M := Fin 2 → ℚ)).isIsotropic α
  have hB_map : ∀ i, (B i).splitInducedMap = Module.Dual.eval ℚ (Fin 2 → ℚ) := fun i ↦ by
    fin_cases i
    · exact splitInducedMap_cotangent
    · change B₁.splitInducedMap = Module.Dual.eval ℚ (Fin 2 → ℚ)
      rw [show B₁ = B₀ + α.comp (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _) from rfl,
        splitInducedMap_add_comp_snd]
      exact splitInducedMap_cotangent
  refine ⟨B, w, hne, hw, hB_alt, hB_iso, hB_map,
    isAlt_weighted_sum Finset.univ w B fun i _ ↦ hB_alt i,
    nondegenerate_weighted_sum_split_of_sum_eq_one Finset.univ w B
      (fun i _ ↦ hB_alt i) (fun i _ ↦ hB_iso i) (fun i _ ↦ hB_map i)
      (Module.bijective_dual_eval ℚ (Fin 2 → ℚ)) hw⟩

end SharpnessAndWitnesses

end LinearMap.BilinForm
