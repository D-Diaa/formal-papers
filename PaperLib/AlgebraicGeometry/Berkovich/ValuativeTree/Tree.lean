module

public import PaperLib.AlgebraicGeometry.Berkovich.ValuativeTree.Equivalence
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic
public import TauCeti.RingTheory.Valuation.ToAdditive

/-!
# Valuation Spectrum Bridge, Valuative Trees, and Evaluation-Valuation Stars

This module constructs the canonical bridge between additive ring valuations and Huber's valuation
spectrum `TauCeti.ValuationSpectrum` (`Spv A`), defines the valuative tree inside
`Spv (Polynomial K)` as the fiber of the affine-line projection over a base valuation, proves the
value-group embedding characterization, and builds concrete branching witnesses via trivial and
evaluation valuations:

1. **Valuation spectrum bridge (`TauCeti.ValuationSpectrum`)**:
   `ofAddValuation`, `addValuation`, `surjective_ofAddValuation`, support compatibility
   `supp_ofAddValuation` / `suppFun_ofAddValuation`, and pullback naturality `comap_ofAddValuation`.
2. **Affine-line projection and valuative tree (`TauCeti.ValuationSpectrum`)**:
   `affineLineProj`, `continuous_affineLineProj`, `valuativeTree`, the value-group embedding
   characterization `ofAddValuation_mem_valuativeTree_iff_exists_valueGroupHom`, and the unique
   canonical embedding `valuativeTreeValueGroupHom` /
   `existsUnique_valueGroupHom_of_mem_valuativeTree`.
3. **Trivial valuations, evaluation branches, and `TrivialValuativeStar` (`AddValuation`)**:
   `trivial`, `evalTrivial`, non-vacuity and separation witnesses (`isEquiv_evalTrivial_int_rat`,
   `not_isEquiv_evalTrivial_of_ne`, `exists_ne_mem_valuativeTree_trivial`), and the branching
   `IsValuativeTreeOrder` witness `TrivialValuativeStar` together with its injective map
   `toValuativeTree` into `valuativeTree (trivial K Λ)`.

## Main declarations

- `TauCeti.ValuationSpectrum.ofAddValuation`, `TauCeti.ValuationSpectrum.addValuation`,
  `TauCeti.ValuationSpectrum.surjective_ofAddValuation`,
  `TauCeti.ValuationSpectrum.comap_ofAddValuation`: bridge between `AddValuation` and `Spv A`.
- `TauCeti.ValuationSpectrum.affineLineProj`, `TauCeti.ValuationSpectrum.valuativeTree`,
  `TauCeti.ValuationSpectrum.valuativeTreeValueGroupHom`,
  `TauCeti.ValuationSpectrum.existsUnique_valueGroupHom_of_mem_valuativeTree`: affine-line
  projection, valuative tree fiber, and unique value-group embedding.
- `AddValuation.trivial`, `AddValuation.evalTrivial`, `AddValuation.TrivialValuativeStar`,
  `AddValuation.TrivialValuativeStar.toValuativeTree_injective`: trivial/evaluation valuations and
  branching valuative star embedding into `valuativeTree (trivial K Λ)`.
-/

public section

namespace TauCeti.ValuationSpectrum
section BridgeAndTree
universe u
variable {A B K : Type*} [CommRing A] [CommRing B] [CommRing K]
  {Λ Λ₀ Λ₁ Λ₂ : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  [AddCommGroup Λ₀] [LinearOrder Λ₀] [IsOrderedAddMonoid Λ₀]
  [AddCommGroup Λ₁] [LinearOrder Λ₁] [IsOrderedAddMonoid Λ₁]
  [AddCommGroup Λ₂] [LinearOrder Λ₂] [IsOrderedAddMonoid Λ₂]

/-- Map `μ : AddValuation A (WithTop Λ)` to a point of `TauCeti.ValuationSpectrum A` (`Spv A`). -/
def ofAddValuation (μ : AddValuation A (WithTop Λ)) : ValuationSpectrum A :=
  ofValuation μ.toValuation

/-- Definitional unfolding of `ofAddValuation μ`. -/
theorem ofAddValuation_def (μ : AddValuation A (WithTop Λ)) :
    ofAddValuation μ = ofValuation μ.toValuation := (rfl)

/-- Valuation preorder comparison for `ofAddValuation μ` reverses the additive order `μ b ≤ μ a`. -/
@[simp]
theorem vle_ofAddValuation_iff (μ : AddValuation A (WithTop Λ)) (a b : A) :
    (ofAddValuation μ).toValuativeRel.vle a b ↔ μ b ≤ μ a := by
  rw [ofAddValuation_def, vle_ofValuation]; rfl

/-- Two additive valuations `μ` and `ν` on `A` give the same point in `Spv A` iff `μ.IsEquiv ν`. -/
@[simp]
theorem ofAddValuation_eq_ofAddValuation_iff (μ : AddValuation A (WithTop Λ₁))
    (ν : AddValuation A (WithTop Λ₂)) : ofAddValuation μ = ofAddValuation ν ↔ μ.IsEquiv ν := by
  refine ⟨fun h a b ↦ ?_, fun h ↦ ext' fun a b ↦ ?_⟩
  · change μ b ≤ μ a ↔ ν b ≤ ν a
    simpa only [vle_ofAddValuation_iff] using
      iff_of_eq (congrArg (fun x : ValuationSpectrum A ↦ x.toValuativeRel.vle a b) h)
  · rw [vle_ofAddValuation_iff, vle_ofAddValuation_iff]; exact h a b

/-- Canonical additive valuation attached to `x : TauCeti.ValuationSpectrum A`. -/
noncomputable def addValuation (x : ValuationSpectrum A) :
    AddValuation A
      (WithTop (Additive (MonoidWithZeroHom.valueGroup x.valuation.toMonoidWithZeroHom))) :=
  x.valuation.addValValueGroup

/-- Definitional unfolding of `x.addValuation`. -/
theorem addValuation_def (x : ValuationSpectrum A) :
    x.addValuation = x.valuation.addValValueGroup := (rfl)

/-- Mapping `x.addValuation` back to `Spv A` via `ofAddValuation` recovers `x`. -/
@[simp]
theorem ofAddValuation_addValuation (x : ValuationSpectrum A) :
    ofAddValuation x.addValuation = x := by
  refine ext' fun a b ↦ ?_
  rw [vle_ofAddValuation_iff, addValuation_def, Valuation.addValValueGroup_apply,
    Valuation.addValValueGroup_apply]
  exact (WithZero.negLog_le_negLog
    (M := Additive (MonoidWithZeroHom.valueGroup x.valuation.toMonoidWithZeroHom))).trans
    ((Valuation.restrict_le_iff x.valuation).trans (x.valuation_le_iff a b))

/-- Every `x : TauCeti.ValuationSpectrum R` arises as `ofAddValuation μ` in the same universe. -/
theorem surjective_ofAddValuation {R : Type u} [CommRing R] (x : ValuationSpectrum R) :
    ∃ (Γ : Type u) (_ : AddCommGroup Γ) (_ : LinearOrder Γ) (_ : IsOrderedAddMonoid Γ)
      (μ : AddValuation R (WithTop Γ)), ofAddValuation μ = x :=
  ⟨Additive (MonoidWithZeroHom.valueGroup x.valuation.toMonoidWithZeroHom),
    inferInstance, inferInstance, inferInstance, x.addValuation, ofAddValuation_addValuation x⟩

/-- The support ideal of `ofAddValuation μ` in `Spv A` equals `μ.supp`. -/
@[simp]
theorem supp_ofAddValuation (μ : AddValuation A (WithTop Λ)) :
    (ofAddValuation μ).supp = μ.supp := by rw [ofAddValuation_def, supp_ofValuation]; rfl

/-- The support prime spectrum point of `ofAddValuation μ` is `⟨μ.supp, _⟩`. -/
@[simp]
theorem suppFun_ofAddValuation (μ : AddValuation A (WithTop Λ)) :
    suppFun (ofAddValuation μ) = ⟨μ.supp, inferInstance⟩ :=
  PrimeSpectrum.ext ((suppFun_asIdeal _).trans (supp_ofAddValuation μ))

/-- Pullback `comap φ` on `Spv` commutes with `ofAddValuation`. -/
@[simp]
theorem comap_ofAddValuation (φ : A →+* B) (μ : AddValuation B (WithTop Λ)) :
    comap φ (ofAddValuation μ) = ofAddValuation (μ.comap φ) := by
  rw [ofAddValuation_def, comap_ofValuation]; rfl

/-- The affine-line projection `Spv (Polynomial K) → Spv K` induced by `Polynomial.C`. -/
noncomputable def affineLineProj : ValuationSpectrum (Polynomial K) → ValuationSpectrum K :=
  comap Polynomial.C

/-- Definitional unfolding of `affineLineProj` as `comap Polynomial.C`. -/
theorem affineLineProj_def :
    (affineLineProj : ValuationSpectrum (Polynomial K) → ValuationSpectrum K) =
      comap Polynomial.C := (rfl)

/-- The affine-line projection `Spv (Polynomial K) → Spv K` is continuous. -/
theorem continuous_affineLineProj :
    Continuous (affineLineProj : ValuationSpectrum (Polynomial K) → ValuationSpectrum K) :=
  continuous_comap Polynomial.C

/-- Evaluating `affineLineProj` at `ofAddValuation μ` gives `ofAddValuation (μ.comap C)`. -/
@[simp]
theorem affineLineProj_ofAddValuation (μ : AddValuation (Polynomial K) (WithTop Λ)) :
    affineLineProj (ofAddValuation μ) = ofAddValuation (μ.comap Polynomial.C) :=
  comap_ofAddValuation Polynomial.C μ

/-- The valuative tree over `(K, v)` inside `Spv (Polynomial K)`, as the fiber over `[v]`. -/
noncomputable def valuativeTree (v : AddValuation K (WithTop Λ₀)) :
    Set (ValuationSpectrum (Polynomial K)) := affineLineProj ⁻¹' {ofAddValuation v}

/-- Definitional unfolding of `valuativeTree v`. -/
theorem valuativeTree_def (v : AddValuation K (WithTop Λ₀)) :
    valuativeTree v = affineLineProj ⁻¹' {ofAddValuation v} := (rfl)

/-- Membership in `valuativeTree v` holds iff `affineLineProj x = ofAddValuation v`. -/
@[simp, grind =]
theorem mem_valuativeTree_iff (v : AddValuation K (WithTop Λ₀))
    (x : ValuationSpectrum (Polynomial K)) :
    x ∈ valuativeTree v ↔ affineLineProj x = ofAddValuation v := Set.mem_preimage

/-- `ofAddValuation μ ∈ valuativeTree v` iff `(μ.comap Polynomial.C).IsEquiv v`. -/
theorem ofAddValuation_mem_valuativeTree_iff (v : AddValuation K (WithTop Λ₀))
    (μ : AddValuation (Polynomial K) (WithTop Λ)) :
    ofAddValuation μ ∈ valuativeTree v ↔ (μ.comap Polynomial.C).IsEquiv v := by
  rw [mem_valuativeTree_iff, affineLineProj_ofAddValuation, ofAddValuation_eq_ofAddValuation_iff]

/-- `ofAddValuation μ ∈ valuativeTree v` iff there exists an injective
`ι : v.valueGroup →+o μ.valueGroup` intertwining `v.toValueGroup` and `μ.toValueGroup ∘ C`. -/
theorem ofAddValuation_mem_valuativeTree_iff_exists_valueGroupHom
    (v : AddValuation K (WithTop Λ₀)) (μ : AddValuation (Polynomial K) (WithTop Λ)) :
    ofAddValuation μ ∈ valuativeTree v ↔
      ∃ ι : v.valueGroup →+o μ.valueGroup, Function.Injective ι ∧
        ∀ c : K, WithTop.map ι (v.toValueGroup c) = μ.toValueGroup (Polynomial.C c) := by
  rw [ofAddValuation_mem_valuativeTree_iff, AddValuation.isEquiv_comap_iff_exists_valueGroupHom]

section Member
variable {v : AddValuation K (WithTop Λ₀)} {μ : AddValuation (Polynomial K) (WithTop Λ)}

/-- Canonical ordered embedding `v.valueGroup →+o μ.valueGroup` for `[μ] ∈ valuativeTree v`. -/
noncomputable def valuativeTreeValueGroupHom (h : ofAddValuation μ ∈ valuativeTree v) :
    v.valueGroup →+o μ.valueGroup :=
  (AddValuation.comapValueGroupHom Polynomial.C μ).comp
    (((ofAddValuation_mem_valuativeTree_iff v μ).mp h).symm.valueGroupOrderIso :
      v.valueGroup →+o (μ.comap Polynomial.C).valueGroup)

/-- Definitional unfolding of `valuativeTreeValueGroupHom h`. -/
theorem valuativeTreeValueGroupHom_def (h : ofAddValuation μ ∈ valuativeTree v) :
    valuativeTreeValueGroupHom h =
      (AddValuation.comapValueGroupHom Polynomial.C μ).comp
        (((ofAddValuation_mem_valuativeTree_iff v μ).mp h).symm.valueGroupOrderIso :
          v.valueGroup →+o (μ.comap Polynomial.C).valueGroup) := (rfl)

/-- `valuativeTreeValueGroupHom h` is injective. -/
theorem valuativeTreeValueGroupHom_injective (h : ofAddValuation μ ∈ valuativeTree v) :
    Function.Injective (valuativeTreeValueGroupHom h) :=
  (AddValuation.comapValueGroupHom_injective Polynomial.C μ).comp
    ((ofAddValuation_mem_valuativeTree_iff v μ).mp h).symm.valueGroupOrderIso.injective

/-- `valuativeTreeValueGroupHom h` intertwines `v.toValueGroup` with `μ.toValueGroup ∘ C`. -/
@[simp]
theorem map_valuativeTreeValueGroupHom_toValueGroup (h : ofAddValuation μ ∈ valuativeTree v)
    (c : K) :
    WithTop.map (valuativeTreeValueGroupHom h) (v.toValueGroup c) =
      μ.toValueGroup (Polynomial.C c) := by
  have hfn : ⇑(valuativeTreeValueGroupHom h) =
      ⇑(AddValuation.comapValueGroupHom Polynomial.C μ) ∘
        ⇑((ofAddValuation_mem_valuativeTree_iff v μ).mp h).symm.valueGroupOrderIso := rfl
  rw [hfn, ← WithTop.map_map, AddValuation.IsEquiv.map_valueGroupOrderIso_toValueGroup,
    AddValuation.map_comapValueGroupHom_toValueGroup]

/-- Any ordered homomorphism `v.valueGroup →+o μ.valueGroup` intertwining `v.toValueGroup` and
`μ.toValueGroup ∘ C` equals `valuativeTreeValueGroupHom h`. -/
theorem valuativeTreeValueGroupHom_eq_of_map_toValueGroup (h : ofAddValuation μ ∈ valuativeTree v)
    {ι : v.valueGroup →+o μ.valueGroup}
    (hι : ∀ c : K, WithTop.map ι (v.toValueGroup c) = μ.toValueGroup (Polynomial.C c)) :
    ι = valuativeTreeValueGroupHom h :=
  AddValuation.orderAddMonoidHom_unique_of_map_toValueGroup Polynomial.C v μ hι
    (map_valuativeTreeValueGroupHom_toValueGroup h)

/-- Uniqueness of `ι : v.valueGroup →+o μ.valueGroup` intertwining `toValueGroup` on `K`. -/
theorem existsUnique_valueGroupHom_of_mem_valuativeTree (h : ofAddValuation μ ∈ valuativeTree v) :
    ∃! ι : v.valueGroup →+o μ.valueGroup,
      ∀ c : K, WithTop.map ι (v.toValueGroup c) = μ.toValueGroup (Polynomial.C c) :=
  ⟨valuativeTreeValueGroupHom h, map_valuativeTreeValueGroupHom_toValueGroup h,
    fun _ hι ↦ valuativeTreeValueGroupHom_eq_of_map_toValueGroup h hι⟩

/-- The set-theoretic range of `valuativeTreeValueGroupHom h` consists of elements in
`(μ.comap Polynomial.C).valueGroup`. -/
theorem range_valuativeTreeValueGroupHom (h : ofAddValuation μ ∈ valuativeTree v) :
    Set.range (valuativeTreeValueGroupHom h) =
      {x : μ.valueGroup | (x : Λ) ∈ (μ.comap Polynomial.C).valueGroup} := by
  let φ := ((ofAddValuation_mem_valuativeTree_iff v μ).mp h).symm.valueGroupOrderIso
  have hfn : ⇑(valuativeTreeValueGroupHom h) =
      ⇑(AddValuation.comapValueGroupHom Polynomial.C μ) ∘ ⇑φ := rfl
  rw [hfn, Set.range_comp _ φ, EquivLike.range_eq_univ, Set.image_univ,
    AddValuation.range_comapValueGroupHom]

/-- The subgroup image of `valuativeTreeValueGroupHom h` in `Λ` is `(μ.comap C).valueGroup`. -/
@[simp]
theorem map_subtype_range_valuativeTreeValueGroupHom
    (h : ofAddValuation μ ∈ valuativeTree v) :
    ((valuativeTreeValueGroupHom h : v.valueGroup →+ μ.valueGroup)).range.map μ.valueGroup.subtype =
      (μ.comap Polynomial.C).valueGroup := by
  ext γ; simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddSubgroup.coe_subtype]
  change (∃ x : μ.valueGroup, (∃ y : v.valueGroup, valuativeTreeValueGroupHom h y = x) ∧
    (x : Λ) = γ) ↔ γ ∈ (μ.comap Polynomial.C).valueGroup
  have hrange := Set.ext_iff.mp (range_valuativeTreeValueGroupHom h)
  refine ⟨fun ⟨x, hx, hγ⟩ ↦ hγ ▸ (hrange x).mp hx, fun hγ ↦ ?_⟩
  have hxμ : γ ∈ μ.valueGroup := AddValuation.valueGroup_comap_le Polynomial.C μ hγ
  exact ⟨⟨γ, hxμ⟩, (hrange ⟨γ, hxμ⟩).mpr hγ, rfl⟩
end Member
end BridgeAndTree
end TauCeti.ValuationSpectrum

namespace AddValuation
section TrivialAndStar

/-- The trivial additive valuation on a domain `D` into `WithTop Λ` (without `DecidableEq D`). -/
noncomputable def trivial (D Λ : Type*) [Ring D] [IsDomain D]
    [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ] : AddValuation D (WithTop Λ) :=
  AddValuation.of (fun d ↦ @ite _ (d = 0) (Classical.propDecidable _) ⊤ 0)
    (by classical simp) (by classical simp)
    (fun x y ↦ by
      classical
      change min (if x = 0 then (⊤ : WithTop Λ) else 0) (if y = 0 then ⊤ else 0) ≤
        if x + y = 0 then ⊤ else 0
      split_ifs <;> simp_all)
    (fun x y ↦ by
      classical
      change (if x * y = 0 then (⊤ : WithTop Λ) else 0) =
        (if x = 0 then ⊤ else 0) + (if y = 0 then ⊤ else 0)
      split_ifs <;> simp_all [mul_eq_zero])

section TrivialDomain
variable {D K Λ : Type*} [CommRing D] [IsDomain D] [Field K]
  [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]

/-- Evaluating `trivial D Λ` at `d : D` gives `⊤` when `d = 0` and `0` otherwise. -/
theorem trivial_apply (d : D) [Decidable (d = 0)] : trivial D Λ d = if d = 0 then ⊤ else 0 :=
  @congrArg (Decidable (d = 0)) (WithTop Λ) (Classical.propDecidable (d = 0)) _
    (fun dec ↦ @ite _ (d = 0) dec ⊤ 0) (Subsingleton.elim _ _)

/-- The trivial additive valuation takes value `0` on every nonzero element. -/
@[simp]
theorem trivial_of_ne_zero {d : D} (hd : d ≠ 0) : trivial D Λ d = 0 := by
  classical rw [trivial_apply]; simp [hd]

/-- `trivial D Λ d = ⊤` iff `d = 0`. -/
@[simp]
theorem trivial_eq_top_iff {d : D} : trivial D Λ d = ⊤ ↔ d = 0 := by
  classical rw [trivial_apply]; split_ifs with hd
  exacts [iff_of_true rfl hd, iff_of_false WithTop.zero_ne_top hd]

/-- The support ideal of `trivial D Λ` is `⊥`. -/
@[simp]
theorem supp_trivial : (trivial D Λ).supp = ⊥ := by
  ext d; rw [mem_supp_iff, trivial_eq_top_iff, Ideal.mem_bot]

/-- The value group of `trivial D Λ` is the trivial subgroup `⊥`. -/
@[simp]
theorem valueGroup_trivial : (trivial D Λ).valueGroup = ⊥ := by
  rw [valueGroup_def]
  refine le_antisymm ((AddSubgroup.closure_le ⊥).mpr fun γ hγ ↦ ?_) bot_le
  rcases (mem_valueSet_iff _ γ).mp hγ with ⟨d, hd⟩
  classical rw [trivial_apply] at hd; split_ifs at hd
  exacts [absurd hd WithTop.top_ne_coe, AddSubgroup.mem_bot.mpr (WithTop.coe_inj.mp hd.symm)]

variable (Λ) in
/-- The evaluation additive valuation on `Polynomial K` at `a : K` with values in `WithTop Λ`. -/
noncomputable def evalTrivial (a : K) : AddValuation (Polynomial K) (WithTop Λ) :=
  (trivial K Λ).comap (Polynomial.evalRingHom a)

/-- Definitional unfolding of `evalTrivial Λ a`. -/
theorem evalTrivial_def (a : K) :
    evalTrivial Λ a = (trivial K Λ).comap (Polynomial.evalRingHom a) := (rfl)

/-- Evaluating `evalTrivial Λ a` at `f` gives `⊤` when `f.eval a = 0` and `0` otherwise. -/
theorem evalTrivial_apply (a : K) (f : Polynomial K) [Decidable (f.eval a = 0)] :
    evalTrivial Λ a f = if f.eval a = 0 then ⊤ else 0 := trivial_apply (f.eval a)

/-- `evalTrivial Λ a` sends the linear polynomial `X - C a` to `⊤`. -/
@[simp]
theorem evalTrivial_X_sub_C (a : K) :
    evalTrivial Λ a (Polynomial.X - Polynomial.C a) = ⊤ := by
  change trivial K Λ ((Polynomial.evalRingHom a) (Polynomial.X - Polynomial.C a)) = ⊤
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, map_zero]

/-- For `a ≠ b`, `evalTrivial Λ a` sends `X - C b` to `0`. -/
theorem evalTrivial_X_sub_C_of_ne {a b : K} (hab : a ≠ b) :
    evalTrivial Λ a (Polynomial.X - Polynomial.C b) = 0 := by
  change trivial K Λ ((Polynomial.evalRingHom a) (Polynomial.X - Polynomial.C b)) = 0
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    trivial_of_ne_zero (sub_ne_zero.mpr hab)]

/-- Pulling `evalTrivial Λ a` back along `Polynomial.C` yields `trivial K Λ`. -/
@[simp]
theorem comap_C_evalTrivial (a : K) :
    (evalTrivial Λ a).comap Polynomial.C = trivial K Λ := by
  ext c; change trivial K Λ ((Polynomial.evalRingHom a) (Polynomial.C c)) = trivial K Λ c
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_C]

/-- Pulling `trivial (Polynomial K) Λ` back along `Polynomial.C` yields `trivial K Λ`. -/
@[simp]
theorem comap_C_trivial : (trivial (Polynomial K) Λ).comap Polynomial.C = trivial K Λ := by
  ext c; classical
  change trivial (Polynomial K) Λ (Polynomial.C c) = trivial K Λ c
  rw [trivial_apply, trivial_apply]; simp only [Polynomial.C_eq_zero]

/-- Every `evalTrivial Λ a` defines a point in `valuativeTree (trivial K Λ)`. -/
theorem ofAddValuation_evalTrivial_mem_valuativeTree (a : K) :
    TauCeti.ValuationSpectrum.ofAddValuation (evalTrivial Λ a) ∈
      TauCeti.ValuationSpectrum.valuativeTree (trivial K Λ) := by
  rw [TauCeti.ValuationSpectrum.ofAddValuation_mem_valuativeTree_iff, comap_C_evalTrivial]
  exact IsEquiv.refl

/-- Non-vacuity witness: `evalTrivial ℤ a` and `evalTrivial ℚ a` are equivalent. -/
theorem isEquiv_evalTrivial_int_rat (a : ℚ) : (evalTrivial ℤ a).IsEquiv (evalTrivial ℚ a) := by
  classical refine isValueGroupEquiv_iff_isEquiv.mp (isValueGroupEquiv_iff_forall_le_iff.mpr
    fun f g ↦ ?_)
  simp_rw [evalTrivial_apply]; split_ifs <;> simp

/-- Non-vacuity witness: `evalTrivial ℤ a` and `evalTrivial ℚ a` are value-group equivalent. -/
theorem isValueGroupEquiv_evalTrivial_int_rat (a : ℚ) :
    (evalTrivial ℤ a).IsValueGroupEquiv (evalTrivial ℚ a) :=
  isValueGroupEquiv_iff_isEquiv.mpr (isEquiv_evalTrivial_int_rat a)

/-- Non-tautology witness: for `a ≠ b`, `evalTrivial Λ a` and `evalTrivial Λ b` are inequivalent. -/
theorem not_isEquiv_evalTrivial_of_ne {a b : K} (hab : a ≠ b) :
    ¬ (evalTrivial Λ a).IsEquiv (evalTrivial Λ b) := fun h ↦ by
  have htop := (not_iff_not.mp (h.ne_top (r := Polynomial.X - Polynomial.C a))).mp
    (evalTrivial_X_sub_C a)
  rw [evalTrivial_X_sub_C_of_ne hab.symm] at htop; exact WithTop.zero_ne_top htop

/-- Non-tautology witness: for `a ≠ b`, `evalTrivial Λ a` and `evalTrivial Λ b` are not
value-group equivalent. -/
theorem not_isValueGroupEquiv_evalTrivial_of_ne {a b : K} (hab : a ≠ b) :
    ¬ (evalTrivial Λ a).IsValueGroupEquiv (evalTrivial Λ b) :=
  fun h ↦ not_isEquiv_evalTrivial_of_ne hab (isValueGroupEquiv_iff_isEquiv.mp h)

/-- `valuativeTree (trivial ℚ ℤ)` contains distinct points coming from evaluation at `0` and `1`. -/
theorem exists_ne_mem_valuativeTree_trivial :
    ∃ x ∈ TauCeti.ValuationSpectrum.valuativeTree (trivial ℚ ℤ),
      ∃ y ∈ TauCeti.ValuationSpectrum.valuativeTree (trivial ℚ ℤ), x ≠ y :=
  ⟨TauCeti.ValuationSpectrum.ofAddValuation (evalTrivial ℤ (0 : ℚ)),
    ofAddValuation_evalTrivial_mem_valuativeTree 0,
    TauCeti.ValuationSpectrum.ofAddValuation (evalTrivial ℤ (1 : ℚ)),
    ofAddValuation_evalTrivial_mem_valuativeTree 1,
    fun h ↦ not_isEquiv_evalTrivial_of_ne zero_ne_one
      ((TauCeti.ValuationSpectrum.ofAddValuation_eq_ofAddValuation_iff _ _).mp h)⟩

private theorem trivial_le_evalTrivial (a : K) (f : Polynomial K) :
    trivial (Polynomial K) Λ f ≤ evalTrivial Λ a f := by
  classical rw [trivial_apply, evalTrivial_apply]; split_ifs with hf hfa
  exacts [le_rfl, absurd (by simp [hf] : f.eval a = 0) hfa, le_top, le_rfl]

private theorem not_forall_evalTrivial_le_trivial (a : K) :
    ¬ ∀ f : Polynomial K, evalTrivial Λ a f ≤ trivial (Polynomial K) Λ f := fun h ↦ by
  have hle := h (Polynomial.X - Polynomial.C a)
  rw [evalTrivial_X_sub_C, trivial_of_ne_zero (Polynomial.X_sub_C_ne_zero a)] at hle
  exact WithTop.zero_ne_top (top_le_iff.mp hle)

private theorem not_forall_evalTrivial_le_of_ne {a b : K} (hab : a ≠ b) :
    ¬ ∀ f : Polynomial K, evalTrivial Λ a f ≤ evalTrivial Λ b f := fun h ↦ by
  have hle := h (Polynomial.X - Polynomial.C a)
  rw [evalTrivial_X_sub_C, evalTrivial_X_sub_C_of_ne hab.symm] at hle
  exact WithTop.zero_ne_top (top_le_iff.mp hle)

private theorem not_isEquiv_trivial_evalTrivial (a : K) :
    ¬ (trivial (Polynomial K) Λ).IsEquiv (evalTrivial Λ a) := fun h ↦
  WithTop.zero_ne_top ((trivial_of_ne_zero (Polynomial.X_sub_C_ne_zero a)).symm.trans
    ((not_iff_not.mp (h.ne_top (r := Polynomial.X - Polynomial.C a))).mpr (evalTrivial_X_sub_C a)))

variable (K Λ) in
/-- Set of `trivial (Polynomial K) Λ` together with all evaluation branches `evalTrivial Λ a`. -/
noncomputable def trivialValuativeStarSet : Set (AddValuation (Polynomial K) (WithTop Λ)) :=
  insert (trivial (Polynomial K) Λ) (Set.range fun a : K ↦ evalTrivial Λ a)

/-- Definitional unfolding of `trivialValuativeStarSet K Λ`. -/
theorem trivialValuativeStarSet_def :
    trivialValuativeStarSet K Λ =
      insert (trivial (Polynomial K) Λ) (Set.range fun a : K ↦ evalTrivial Λ a) := (rfl)

/-- Membership in `trivialValuativeStarSet K Λ` characterizes the root and evaluation branches. -/
@[simp, grind =]
theorem mem_trivialValuativeStarSet_iff
    (μ : AddValuation (Polynomial K) (WithTop Λ)) :
    μ ∈ trivialValuativeStarSet K Λ ↔
      μ = trivial (Polynomial K) Λ ∨ ∃ a : K, evalTrivial Λ a = μ := Iff.rfl

variable (K Λ) in
/-- Rooted star of `Λ`-valued additive valuations on `Polynomial K` over trivially valued `K`. -/
@[expose]
def TrivialValuativeStar : Type _ :=
  {μ : AddValuation (Polynomial K) (WithTop Λ) // μ ∈ trivialValuativeStarSet K Λ}
end TrivialDomain

namespace TrivialValuativeStar
variable {K Λ : Type*} [Field K] [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]

/-- Pointwise valuation domination partial order on `TrivialValuativeStar K Λ`. -/
instance instPartialOrder : PartialOrder (TrivialValuativeStar K Λ) where
  le x y := ∀ f : Polynomial K, x.1 f ≤ y.1 f
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ f := (h₁ f).trans (h₂ f)
  le_antisymm _ _ h₁ h₂ := Subtype.ext (AddValuation.ext fun f ↦ (h₁ f).antisymm (h₂ f))

/-- Characterization of `≤` on `TrivialValuativeStar K Λ` as pointwise domination on polynomials. -/
@[grind =]
theorem le_iff (x y : TrivialValuativeStar K Λ) :
    x ≤ y ↔ ∀ f : Polynomial K, x.1 f ≤ y.1 f := Iff.rfl

/-- The root element `trivial (Polynomial K) Λ` of `TrivialValuativeStar K Λ`. -/
noncomputable def root : TrivialValuativeStar K Λ :=
  ⟨trivial (Polynomial K) Λ, Set.mem_insert _ _⟩

/-- The underlying additive valuation of `root` is `trivial (Polynomial K) Λ`. -/
theorem root_def : (root : TrivialValuativeStar K Λ).1 = trivial (Polynomial K) Λ := (rfl)

/-- The evaluation branch `evalTrivial Λ a` at `a : K` in `TrivialValuativeStar K Λ`. -/
noncomputable def branch (a : K) : TrivialValuativeStar K Λ :=
  ⟨evalTrivial Λ a, Set.mem_insert_of_mem _ ⟨a, rfl⟩⟩

/-- Rooted bottom-element structure on `TrivialValuativeStar K Λ` with bottom `root`. -/
noncomputable instance instOrderBot : OrderBot (TrivialValuativeStar K Λ) where
  bot := root
  bot_le := by rintro ⟨_, rfl | ⟨a, rfl⟩⟩; exacts [le_rfl, fun f ↦ trivial_le_evalTrivial a f]

/-- `root` is definitionally the bottom element `⊥` of `TrivialValuativeStar K Λ`. -/
@[simp]
theorem root_eq_bot : (root : TrivialValuativeStar K Λ) = ⊥ := (rfl)

/-- The underlying additive valuation of `⊥` is `trivial (Polynomial K) Λ`. -/
@[simp]
theorem val_bot : (⊥ : TrivialValuativeStar K Λ).1 = trivial (Polynomial K) Λ := (rfl)

/-- The underlying additive valuation of `branch a` is `evalTrivial Λ a`. -/
@[simp]
theorem val_branch (a : K) : (branch a : TrivialValuativeStar K Λ).1 = evalTrivial Λ a :=
  (rfl)

/-- `TrivialValuativeStar K Λ` is a genuinely branching `IsValuativeTreeOrder`. -/
instance instIsValuativeTreeOrder : IsValuativeTreeOrder (TrivialValuativeStar K Λ) where
  le_total_of_le := by
    rintro ⟨_, rfl | ⟨a, rfl⟩⟩ y z hxz hyz
    · exact Or.inl (bot_le : (⊥ : TrivialValuativeStar K Λ) ≤ y)
    · rcases y with ⟨_, rfl | ⟨b, rfl⟩⟩
      · exact Or.inr (bot_le : (⊥ : TrivialValuativeStar K Λ) ≤ _)
      · rcases z with ⟨_, rfl | ⟨c, rfl⟩⟩
        · exact absurd hxz (not_forall_evalTrivial_le_trivial a)
        · obtain rfl : a = c := by_contra fun hne ↦ not_forall_evalTrivial_le_of_ne hne hxz
          obtain rfl : b = a := by_contra fun hne ↦ not_forall_evalTrivial_le_of_ne hne hyz
          exact Or.inl le_rfl

/-- `TrivialValuativeStar K Λ` is nontrivial over every field `K` (`branch 0 ≠ branch 1`). -/
instance instNontrivial : Nontrivial (TrivialValuativeStar K Λ) :=
  ⟨branch 0, branch 1, fun h ↦ not_forall_evalTrivial_le_of_ne (Λ := Λ) zero_ne_one (le_of_eq h)⟩

/-- Every evaluation `branch a` strictly dominates `⊥` in `TrivialValuativeStar K Λ`. -/
theorem bot_lt_branch (a : K) : (⊥ : TrivialValuativeStar K Λ) < branch a :=
  lt_of_le_of_ne bot_le fun h ↦ not_forall_evalTrivial_le_trivial a (le_of_eq h.symm)

/-- Distinct evaluation branches `branch a` and `branch b` (`a ≠ b`) are incomparable. -/
theorem not_branch_le_branch_of_ne {a b : K} (hab : a ≠ b) :
    ¬ (branch a : TrivialValuativeStar K Λ) ≤ branch b := not_forall_evalTrivial_le_of_ne hab

private theorem toSpv_mem_valuativeTree (x : TrivialValuativeStar K Λ) :
    TauCeti.ValuationSpectrum.ofAddValuation x.1 ∈
      TauCeti.ValuationSpectrum.valuativeTree (trivial K Λ) := by
  rcases x with ⟨_, rfl | ⟨a, rfl⟩⟩
  · rw [TauCeti.ValuationSpectrum.ofAddValuation_mem_valuativeTree_iff, comap_C_trivial]
    exact IsEquiv.refl
  · exact ofAddValuation_evalTrivial_mem_valuativeTree a

/-- Canonical map from `TrivialValuativeStar K Λ` into `valuativeTree (trivial K Λ)`. -/
noncomputable def toValuativeTree (x : TrivialValuativeStar K Λ) :
    ↥(TauCeti.ValuationSpectrum.valuativeTree (trivial K Λ)) :=
  ⟨TauCeti.ValuationSpectrum.ofAddValuation x.1, toSpv_mem_valuativeTree x⟩

/-- Coercing `toValuativeTree x` to `Spv (Polynomial K)` returns `ofAddValuation x.1`. -/
@[simp, grind =]
theorem coe_toValuativeTree (x : TrivialValuativeStar K Λ) :
    (toValuativeTree x : TauCeti.ValuationSpectrum (Polynomial K)) =
      TauCeti.ValuationSpectrum.ofAddValuation x.1 := (rfl)

/-- `toValuativeTree` from `TrivialValuativeStar K Λ` into `valuativeTree (trivial K Λ)` is
injective. -/
theorem toValuativeTree_injective :
    Function.Injective (toValuativeTree (K := K) (Λ := Λ)) := by
  rintro ⟨_, rfl | ⟨a, rfl⟩⟩ ⟨_, rfl | ⟨b, rfl⟩⟩ h
  · rfl
  · exact absurd ((TauCeti.ValuationSpectrum.ofAddValuation_eq_ofAddValuation_iff _ _).mp
      (Subtype.mk.inj h)) (not_isEquiv_trivial_evalTrivial b)
  · exact absurd ((TauCeti.ValuationSpectrum.ofAddValuation_eq_ofAddValuation_iff _ _).mp
      (Subtype.mk.inj h)).symm (not_isEquiv_trivial_evalTrivial a)
  · have heq := (TauCeti.ValuationSpectrum.ofAddValuation_eq_ofAddValuation_iff _ _).mp
      (Subtype.mk.inj h)
    obtain rfl : a = b := by_contra fun hab ↦ not_isEquiv_evalTrivial_of_ne hab heq
    rfl
end TrivialValuativeStar
end TrivialAndStar
end AddValuation
