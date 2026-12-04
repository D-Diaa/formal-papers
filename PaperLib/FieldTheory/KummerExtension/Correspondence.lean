module

public import PaperLib.FieldTheory.KummerExtension.Subgroup
public import Mathlib.FieldTheory.LinearDisjoint

import PaperLib.FieldTheory.KummerExtension.Capelli
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# The Galois--Kummer Correspondence, Intersection Law, and Abelian Exponent-`n` Classification

Building on `PaperLib.FieldTheory.KummerExtension.Subgroup`,
`PaperLib.FieldTheory.KummerExtension.Capelli`, `TauCeti.FieldTheory.Kummer.Degree`, and
`TauCeti.FieldTheory.Kummer.IntermediateField`, this module establishes the full lattice
correspondence of Kummer theory and the converse classification of finite abelian Galois extensions
of exponent dividing `n`:

1. **Exact radicand closure on arbitrary Kummer fields**: without any finiteness assumption on
   `Δ ≤ Kˣ`, when `K` has enough `n`-th roots of unity (`n ≠ 0`) and every element of `Δ` admits
   an `n`-th root in `E`,
   `PaperLib.IntermediateField.radicandSubgroup n (TauCeti.kummerField E n Δ)` equals
   `Δ ⊔ TauCeti.powerSubgroup Kˣ n` (proved by compact reduction to finitely generated subgroups of
   `Kˣ` and `TauCeti.finrank_kummerField`).
2. **Order isomorphism of the Kummer correspondence, intersections, and linear disjointness**: for
   a finite-power-index subgroup `Δ ≤ Kˣ`, `PaperLib.IntermediateField.kummerSubgroupOrderIso` gives
   an explicit order-preserving lattice isomorphism between the subgroup interval
   `Set.Icc (Δ ⊓ TauCeti.powerSubgroup Kˣ n) Δ` and `Set.Iic (TauCeti.kummerField E n Δ)` with
   bottom and top degree formulas; for two subgroups `Δ₁, Δ₂ ≥ TauCeti.powerSubgroup Kˣ n` of
   finite relative index, `kummerField E n Δ₁ ⊓ kummerField E n Δ₂ = kummerField E n (Δ₁ ⊓ Δ₂)`,
   and `kummerField E n Δ₁` and `kummerField E n Δ₂` are linearly disjoint over `K` if and only if
   `Δ₁ ⊓ Δ₂ = TauCeti.powerSubgroup Kˣ n`.
3. **Classification of finite abelian extensions of exponent dividing `n`**: both for standalone
   finite extensions `L / K` (`PaperLib.Algebra.isAbelianGalois_and_exponent_dvd_tfae`) and inside
   a radical-closed or separably closed ambient extension `E / K`
   (`PaperLib.IntermediateField.finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff` and the
   bundled order isomorphism `PaperLib.IntermediateField.kummerFiniteAbelianOrderIso`), together
   with a concrete biquadratic linear-disjointness and degree-`4` witness over `ℚ` inside
   `AlgebraicClosure ℚ`.

## Main declarations

* `PaperLib.IntermediateField.radicandSubgroup_kummerField`,
  `PaperLib.IntermediateField.radicandSubgroup_kummerField_eq_self`,
  `PaperLib.IntermediateField.inf_radicandSubgroup_kummerField`: unconditional radicand closure on
  arbitrary Kummer fields.
* `PaperLib.IntermediateField.kummerSubgroupOrderIso`,
  `PaperLib.IntermediateField.finrank_kummerSubgroupOrderIso`,
  `PaperLib.IntermediateField.finrank_extendScalars_kummerSubgroupOrderIso`: the finite-index order
  isomorphism of the Kummer correspondence and its tower degree formulas.
* `PaperLib.Subgroup.isFiniteRelIndex_sup`,
  `PaperLib.IntermediateField.kummerField_inf`,
  `PaperLib.IntermediateField.linearDisjoint_kummerField_iff`: finite relative index of joins in
  abelian groups, exact meet preservation for Kummer fields, and the linear-disjointness criterion.
* `PaperLib.Algebra.isAbelianGalois_and_exponent_dvd_tfae`,
  `PaperLib.Algebra.isAbelianGalois_and_exponent_dvd_iff_exists_kummerField`,
  `PaperLib.Algebra.isAbelianGalois_and_exponent_dvd_iff_kummerRadicandSubgroup`,
  `PaperLib.Algebra.isAbelianGalois_and_exponent_dvd_iff_exists_adjoin_range`: four-way
  classification of standalone finite abelian extensions of exponent dividing `n`.
* `PaperLib.IntermediateField.finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff`,
  `finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff_radicandSubgroup` (under
  `PaperLib.IntermediateField`),
  `PaperLib.IntermediateField.kummerFiniteAbelianOrderIso`,
  `PaperLib.IntermediateField.kummerFiniteAbelianOrderIsoOfIsSepClosed`: bijective classification
  and order isomorphism inside a radical-closed or separably closed ambient extension.
* `PaperLib.IntermediateField.linearDisjoint_and_finrank_biquadratic_kummerField_rat`: concrete
  biquadratic witness over `ℚ` inside `AlgebraicClosure ℚ`.
-/

public section

namespace PaperLib

open _root_.IntermediateField _root_.Module

/-! ### 1. Finite Relative Index Helpers in Commutative Groups -/

namespace Subgroup

/-- In a commutative group `G`, if `P` has finite relative index in both `A` and `B`, then `P` has
finite relative index in their join `A ⊔ B`: in the quotient group `G ⧸ P`, the join of two finite
subgroups is covered by their Cartesian product under multiplication. -/
theorem isFiniteRelIndex_sup {G : Type*} [CommGroup G] {P A B : Subgroup G}
    [P.IsFiniteRelIndex A] [P.IsFiniteRelIndex B] : P.IsFiniteRelIndex (A ⊔ B) := by
  set q := QuotientGroup.mk' P
  have hP : P = (⊥ : Subgroup (G ⧸ P)).comap q := by
    ext x
    rw [_root_.Subgroup.mem_comap, _root_.Subgroup.mem_bot, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
  have hA : (⊥ : Subgroup (G ⧸ P)).IsFiniteRelIndex (A.map q) := by
    have h := ‹P.IsFiniteRelIndex A›
    rwa [hP, _root_.Subgroup.isFiniteRelIndex_comap_iff] at h
  have hB : (⊥ : Subgroup (G ⧸ P)).IsFiniteRelIndex (B.map q) := by
    have h := ‹P.IsFiniteRelIndex B›
    rwa [hP, _root_.Subgroup.isFiniteRelIndex_comap_iff] at h
  have : Finite (A.map q) := by
    have h := hA.to_finiteIndex_subgroupOf
    rwa [_root_.Subgroup.bot_subgroupOf, _root_.Subgroup.finiteIndex_bot_iff] at h
  have : Finite (B.map q) := by
    have h := hB.to_finiteIndex_subgroupOf
    rwa [_root_.Subgroup.bot_subgroupOf, _root_.Subgroup.finiteIndex_bot_iff] at h
  let mulMap : (A.map q) × (B.map q) → (A.map q ⊔ B.map q : Subgroup (G ⧸ P)) :=
    fun ab ↦ ⟨(ab.1 : G ⧸ P) * (ab.2 : G ⧸ P),
      mul_mem (_root_.Subgroup.mem_sup_left ab.1.2) (_root_.Subgroup.mem_sup_right ab.2.2)⟩
  have hsurj : Function.Surjective mulMap := by
    rintro ⟨z, hz⟩
    rw [_root_.Subgroup.mem_sup] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hfinAB : Finite ((A ⊔ B).map q) := by
    rw [_root_.Subgroup.map_sup]
    exact Finite.of_surjective mulMap hsurj
  rw [hP, _root_.Subgroup.isFiniteRelIndex_comap_iff,
    _root_.Subgroup.isFiniteRelIndex_iff_finiteIndex,
    _root_.Subgroup.bot_subgroupOf, _root_.Subgroup.finiteIndex_bot_iff]
  exact hfinAB

end Subgroup

private theorem isFiniteRelIndex_sup_powerSubgroup_of_fg {G : Type*} [CommGroup G] {n : ℕ}
    [NeZero n] {B : Subgroup G} (hB : B.FG) :
    (powMonoidHom n : G →* G).range.IsFiniteRelIndex (B ⊔ TauCeti.powerSubgroup G n) := by
  have := _root_.Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg hB (NeZero.ne n)
  have : (powMonoidHom n : G →* G).range.IsFiniteRelIndex B :=
    _root_.Subgroup.isFiniteRelIndex_of_le_left (H := B.map (powMonoidHom n)) B <| by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
  rw [TauCeti.powerSubgroup_eq_range_powMonoidHom,
    _root_.Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, _root_.Subgroup.relIndex_sup_right]
  exact _root_.Subgroup.relIndex_ne_zero

/-! ### 2. Radicand Closure, Order Isomorphism, and Intersection Law -/

namespace IntermediateField

section LatticeCorrespondence

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-- **Unconditional radicand closure on arbitrary Kummer fields.** Over a field `K` with enough
`n`-th roots of unity (`n ≠ 0`), for any subgroup `Δ ≤ Kˣ` (without any finiteness assumption)
such that every element of `Δ` admits an `n`-th root in `E`, the radicand subgroup of
`K(Δ^{1/n})` is `Δ ⊔ (Kˣ)ⁿ`. -/
theorem radicandSubgroup_kummerField {Δ : Subgroup Kˣ}
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    radicandSubgroup n (TauCeti.kummerField E n Δ) = Δ ⊔ TauCeti.powerSubgroup Kˣ n := by
  refine le_antisymm (fun b hb ↦ ?_)
    (sup_le ((kummerField_le_iff_le_radicandSubgroup hroots).mp le_rfl)
      (powerSubgroup_le_radicandSubgroup n _))
  obtain ⟨y, hyM, hyb⟩ := mem_radicandSubgroup_iff.mp hb
  let S : Set E := {x : E | ∃ a ∈ Δ, x ^ n = algebraMap K E a}
  have hy_iSup : y ∈ ⨆ x : S, K⟮(x : E)⟯ := by
    have heq : TauCeti.kummerField E n Δ = ⨆ x : S, K⟮(x : E)⟯ := by
      rw [TauCeti.kummerField_def, ← biSup_adjoin_simple, iSup_subtype]
    rwa [← heq]
  classical
  obtain ⟨s, hys⟩ := exists_finset_of_mem_iSup hy_iSup
  choose f hfΔ hfx using fun x : S ↦ x.2
  let Δ₀ : Subgroup Kˣ := _root_.Subgroup.closure (s.image f : Set Kˣ)
  have hΔ₀_le : Δ₀ ≤ Δ := (_root_.Subgroup.closure_le Δ).mpr fun a ha ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    exact hfΔ x
  have hy_Δ₀ : y ∈ TauCeti.kummerField E n Δ₀ := by
    refine (IsConcreteLE.le_iff.mp ?_) hys
    refine iSup₂_le fun x hx ↦ _root_.IntermediateField.adjoin_simple_le_iff.mpr ?_
    exact TauCeti.mem_kummerField_of_pow_eq
      (_root_.Subgroup.subset_closure (Finset.mem_image_of_mem f hx)) (hfx x)
  let Λ₀ : Subgroup Kˣ := Δ₀ ⊔ TauCeti.powerSubgroup Kˣ n
  let Λ₁ : Subgroup Kˣ := Λ₀ ⊔ _root_.Subgroup.zpowers b
  have hfg₀ : Δ₀.FG := (_root_.Subgroup.fg_iff Δ₀).mpr ⟨s.image f, rfl, Finset.finite_toSet _⟩
  have hfg₁ : (Δ₀ ⊔ _root_.Subgroup.zpowers b).FG :=
    _root_.Subgroup.FG.sup hfg₀
      ((_root_.Subgroup.fg_iff _).mpr
        ⟨{b}, _root_.Subgroup.zpowers_eq_closure b |>.symm, Set.finite_singleton b⟩)
  set P := (powMonoidHom n : Kˣ →* Kˣ).range
  have hP_eq : TauCeti.powerSubgroup Kˣ n = P := TauCeti.powerSubgroup_eq_range_powMonoidHom Kˣ n
  have hfin₀ : P.IsFiniteRelIndex Λ₀ := isFiniteRelIndex_sup_powerSubgroup_of_fg hfg₀
  have hΛ₁_eq : Λ₁ = (Δ₀ ⊔ _root_.Subgroup.zpowers b) ⊔ TauCeti.powerSubgroup Kˣ n := by
    dsimp [Λ₁, Λ₀]
    ac_rfl
  have hfin₁ : P.IsFiniteRelIndex Λ₁ := hΛ₁_eq ▸ isFiniteRelIndex_sup_powerSubgroup_of_fg hfg₁
  have hΛ₁_rad : Λ₁ ≤ Algebra.kummerRadicandSubgroup K E n := by
    refine sup_le (sup_le ?_ Algebra.powerSubgroup_le_kummerRadicandSubgroup) ?_
    · exact fun a ha ↦ Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mpr (hroots a (hΔ₀_le ha))
    · exact _root_.Subgroup.zpowers_le.mpr
        (Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mpr ⟨y, hyb⟩)
  have hroots_Λ₀ : ∀ a ∈ Λ₀, ∃ x : E, x ^ n = algebraMap K E a :=
    fun a ha ↦ Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp
      (hΛ₁_rad (_root_.Subgroup.mem_sup_left ha))
  have hroots_Λ₁ : ∀ a ∈ Λ₁, ∃ x : E, x ^ n = algebraMap K E a :=
    fun a ha ↦ Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp (hΛ₁_rad ha)
  have hy_Λ₀ : y ∈ TauCeti.kummerField E n Λ₀ := by
    rwa [kummerField_sup_powerSubgroup]
  have hb_rad : b ∈ radicandSubgroup n (TauCeti.kummerField E n Λ₀) :=
    mem_radicandSubgroup_iff.mpr ⟨y, hy_Λ₀, hyb⟩
  have hK_eq : TauCeti.kummerField E n Λ₁ = TauCeti.kummerField E n Λ₀ := by
    refine le_antisymm ?_ (TauCeti.kummerField_mono le_sup_left)
    rw [kummerField_le_iff_le_radicandSubgroup hroots_Λ₁]
    exact sup_le ((kummerField_le_iff_le_radicandSubgroup hroots_Λ₀).mp le_rfl)
      (_root_.Subgroup.zpowers_le.mpr hb_rad)
  have hidx_eq : P.relIndex Λ₁ = P.relIndex Λ₀ := by
    rw [← TauCeti.finrank_kummerField hroots_Λ₁, ← TauCeti.finrank_kummerField hroots_Λ₀, hK_eq]
  have hP_le_Λ₀ : P ≤ Λ₀ := hP_eq ▸ le_sup_right
  have hmul := _root_.Subgroup.relIndex_mul_relIndex P Λ₀ Λ₁ hP_le_Λ₀ le_sup_left
  rw [hidx_eq] at hmul
  have hrel1 : Λ₀.relIndex Λ₁ = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero _root_.Subgroup.relIndex_ne_zero)
      (hmul.trans (mul_one _).symm)
  have hΛ_eq : Λ₁ = Λ₀ := le_antisymm (_root_.Subgroup.relIndex_eq_one.mp hrel1) le_sup_left
  have hb_mem : b ∈ Λ₀ := hΛ_eq ▸ _root_.Subgroup.mem_sup_right (_root_.Subgroup.mem_zpowers b)
  exact sup_le_sup_right hΔ₀_le _ hb_mem

/-- Whenever `Δ` contains `TauCeti.powerSubgroup Kˣ n` and every element of `Δ` admits an `n`-th
root in `E`, `PaperLib.IntermediateField.radicandSubgroup n (TauCeti.kummerField E n Δ) = Δ`. -/
theorem radicandSubgroup_kummerField_eq_self {Δ : Subgroup Kˣ}
    (hP : TauCeti.powerSubgroup Kˣ n ≤ Δ)
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    radicandSubgroup n (TauCeti.kummerField E n Δ) = Δ := by
  rw [radicandSubgroup_kummerField hroots, sup_eq_left.mpr hP]

/-- For any subgroup `Λ` in the interval `Δ ⊓ (Kˣ)ⁿ ≤ Λ ≤ Δ` whose elements admit `n`-th roots in
`E`, intersecting `PaperLib.IntermediateField.radicandSubgroup n (TauCeti.kummerField E n Λ)` with
`Δ` recovers `Λ`. -/
theorem inf_radicandSubgroup_kummerField {Δ Λ : Subgroup Kˣ}
    (hP : Δ ⊓ TauCeti.powerSubgroup Kˣ n ≤ Λ) (hΛ : Λ ≤ Δ)
    (hroots : ∀ a ∈ Λ, ∃ x : E, x ^ n = algebraMap K E a) :
    Δ ⊓ radicandSubgroup n (TauCeti.kummerField E n Λ) = Λ := by
  rw [radicandSubgroup_kummerField hroots]
  refine le_antisymm (fun a ha ↦ ?_)
    (le_inf hΛ (le_sup_left : Λ ≤ Λ ⊔ TauCeti.powerSubgroup Kˣ n))
  obtain ⟨haΔ, ha_sup⟩ := _root_.Subgroup.mem_inf.mp ha
  rw [_root_.Subgroup.mem_sup] at ha_sup
  obtain ⟨u, huΛ, p, hpP, rfl⟩ := ha_sup
  have hp_mem : p ∈ Δ ⊓ TauCeti.powerSubgroup Kˣ n :=
    _root_.Subgroup.mem_inf.mpr ⟨by simpa using mul_mem (inv_mem (hΛ huΛ)) haΔ, hpP⟩
  exact mul_mem huΛ (hP hp_mem)

/-- **Order isomorphism of the finite-index Kummer correspondence.** When `Δ ∩ (Kˣ)ⁿ` has finite
index in `Δ` and every element of `Δ` admits an `n`-th root in `E`, `Λ ↦ K(Λ^{1/n})` and
`L ↦ Δ ⊓ PaperLib.IntermediateField.radicandSubgroup n L` form an order isomorphism between the
subgroup interval `[Δ ⊓ (Kˣ)ⁿ, Δ]` and the lattice `Set.Iic (K(Δ^{1/n}))` of subextensions of
`K(Δ^{1/n}) / K`. -/
noncomputable def kummerSubgroupOrderIso {Δ : Subgroup Kˣ}
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Set.Icc (Δ ⊓ TauCeti.powerSubgroup Kˣ n) Δ ≃o Set.Iic (TauCeti.kummerField E n Δ) where
  toFun Λ := ⟨TauCeti.kummerField E n Λ.1, Set.mem_Iic.mpr (TauCeti.kummerField_mono Λ.2.2)⟩
  invFun L := ⟨Δ ⊓ radicandSubgroup n L.1,
    Set.mem_Icc.mpr ⟨inf_le_inf_left Δ (powerSubgroup_le_radicandSubgroup n L.1), inf_le_left⟩⟩
  left_inv Λ := Subtype.ext <|
    inf_radicandSubgroup_kummerField Λ.2.1 Λ.2.2 fun a ha ↦ hroots a (Λ.2.2 ha)
  right_inv L := Subtype.ext <| by
    dsimp only
    rw [radicandSubgroup_eq_comap_range_powMonoidHom]
    exact TauCeti.kummerField_inf_comap_eq hroots L.2
  map_rel_iff' {Λ₁ Λ₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ TauCeti.kummerField_mono h⟩
    change TauCeti.kummerField E n Λ₁.1 ≤ TauCeti.kummerField E n Λ₂.1 at h
    change Λ₁.1 ≤ Λ₂.1
    rw [← inf_radicandSubgroup_kummerField Λ₁.2.1 Λ₁.2.2 (fun a ha ↦ hroots a (Λ₁.2.2 ha)),
      ← inf_radicandSubgroup_kummerField Λ₂.2.1 Λ₂.2.2 (fun a ha ↦ hroots a (Λ₂.2.2 ha))]
    exact inf_le_inf_left Δ (radicandSubgroup_mono h)

/-- Coercing `PaperLib.IntermediateField.kummerSubgroupOrderIso hroots Λ` to
`IntermediateField K E` yields the Kummer field `TauCeti.kummerField E n Λ.1`. -/
@[simp, grind =]
theorem coe_kummerSubgroupOrderIso_apply {Δ : Subgroup Kˣ}
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (Λ : Set.Icc (Δ ⊓ TauCeti.powerSubgroup Kˣ n) Δ) :
    (kummerSubgroupOrderIso hroots Λ : IntermediateField K E) = TauCeti.kummerField E n Λ.1 :=
  (rfl)

/-- Coercing `(PaperLib.IntermediateField.kummerSubgroupOrderIso hroots).symm L` to `Subgroup Kˣ`
yields the intersected radicand subgroup
`Δ ⊓ PaperLib.IntermediateField.radicandSubgroup n L.1`. -/
@[simp, grind =]
theorem coe_kummerSubgroupOrderIso_symm_apply {Δ : Subgroup Kˣ}
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (L : Set.Iic (TauCeti.kummerField E n Δ)) :
    ((kummerSubgroupOrderIso hroots).symm L : Subgroup Kˣ) = Δ ⊓ radicandSubgroup n L.1 :=
  (rfl)

/-- Bottom degree formula under `kummerSubgroupOrderIso`: for `Λ ∈ [Δ ⊓ (Kˣ)ⁿ, Δ]`, the degree of
`kummerSubgroupOrderIso hroots Λ` over `K` equals `[Λ : Δ ⊓ (Kˣ)ⁿ]`. -/
theorem finrank_kummerSubgroupOrderIso {Δ : Subgroup Kˣ}
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (Λ : Set.Icc (Δ ⊓ TauCeti.powerSubgroup Kˣ n) Δ) :
    finrank K (kummerSubgroupOrderIso hroots Λ).1 =
      (Δ ⊓ TauCeti.powerSubgroup Kˣ n).relIndex Λ.1 := by
  have : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Λ.1 :=
    _root_.Subgroup.isFiniteRelIndex_of_le_right _ Λ.2.2
  rw [coe_kummerSubgroupOrderIso_apply,
    TauCeti.finrank_kummerField fun a ha ↦ hroots a (Λ.2.2 ha),
    ← TauCeti.powerSubgroup_eq_range_powMonoidHom, ← _root_.Subgroup.inf_relIndex_right,
    ← _root_.Subgroup.inf_relIndex_right (H := Δ ⊓ TauCeti.powerSubgroup Kˣ n)]
  congr 1
  exact le_antisymm (le_inf (le_inf (inf_le_right.trans Λ.2.2) inf_le_left) inf_le_right)
    (inf_le_inf_right _ inf_le_right)

/-- Top degree formula under `kummerSubgroupOrderIso`: for `Λ ∈ [Δ ⊓ (Kˣ)ⁿ, Δ]`, the degree of
`K(Δ^{1/n})` over `L = kummerSubgroupOrderIso hroots Λ` equals `[Δ : Λ]`. -/
theorem finrank_extendScalars_kummerSubgroupOrderIso {Δ : Subgroup Kˣ}
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (Λ : Set.Icc (Δ ⊓ TauCeti.powerSubgroup Kˣ n) Δ) :
    finrank (kummerSubgroupOrderIso hroots Λ).1
        (extendScalars (kummerSubgroupOrderIso hroots Λ).2) =
      Λ.1.relIndex Δ := by
  set L := (kummerSubgroupOrderIso hroots Λ).1
  have hL : L ≤ TauCeti.kummerField E n Δ := (kummerSubgroupOrderIso hroots Λ).2
  have hfin := TauCeti.finrank_extendScalars_kummerField hroots hL
  have hrad_def :
      (powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L : K →* L)) =
        radicandSubgroup n L :=
    (radicandSubgroup_eq_comap_range_powMonoidHom n L).symm
  rw [hrad_def] at hfin
  rw [hfin, ← _root_.Subgroup.inf_relIndex_left,
    show L = TauCeti.kummerField E n Λ.1 from rfl,
    inf_radicandSubgroup_kummerField Λ.2.1 Λ.2.2 (fun a ha ↦ hroots a (Λ.2.2 ha))]

/-- **Exact intersection law for finite Kummer fields.** Let `Δ₁, Δ₂ ≤ Kˣ` contain `(Kˣ)ⁿ` with
finite index over `(Kˣ)ⁿ`, and assume every element of `Δ₁` and `Δ₂` admits an `n`-th root in `E`.
Then `K(Δ₁^{1/n}) ⊓ K(Δ₂^{1/n}) = K((Δ₁ ⊓ Δ₂)^{1/n})`. -/
theorem kummerField_inf {Δ₁ Δ₂ : Subgroup Kˣ}
    (hP₁ : TauCeti.powerSubgroup Kˣ n ≤ Δ₁) (hP₂ : TauCeti.powerSubgroup Kˣ n ≤ Δ₂)
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ₁]
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ₂]
    (h₁ : ∀ a ∈ Δ₁, ∃ x : E, x ^ n = algebraMap K E a)
    (h₂ : ∀ a ∈ Δ₂, ∃ x : E, x ^ n = algebraMap K E a) :
    TauCeti.kummerField E n Δ₁ ⊓ TauCeti.kummerField E n Δ₂ =
      TauCeti.kummerField E n (Δ₁ ⊓ Δ₂) := by
  have : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex (Δ₁ ⊔ Δ₂) :=
    Subgroup.isFiniteRelIndex_sup
  have hroots : ∀ a ∈ Δ₁ ⊔ Δ₂, ∃ x : E, x ^ n = algebraMap K E a := by
    intro a ha
    have hrad : Δ₁ ⊔ Δ₂ ≤ Algebra.kummerRadicandSubgroup K E n :=
      sup_le (fun u hu ↦ Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mpr (h₁ u hu))
        (fun u hu ↦ Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mpr (h₂ u hu))
    exact Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp (hrad ha)
  set L := TauCeti.kummerField E n Δ₁ ⊓ TauCeti.kummerField E n Δ₂
  have hL : L ≤ TauCeti.kummerField E n (Δ₁ ⊔ Δ₂) :=
    inf_le_left.trans (TauCeti.kummerField_mono le_sup_left)
  have hrecover : TauCeti.kummerField E n ((Δ₁ ⊔ Δ₂) ⊓ radicandSubgroup n L) = L := by
    rw [radicandSubgroup_eq_comap_range_powMonoidHom]
    exact TauCeti.kummerField_inf_comap_eq hroots hL
  have hrad_eq : (Δ₁ ⊔ Δ₂) ⊓ radicandSubgroup n L = Δ₁ ⊓ Δ₂ := by
    rw [radicandSubgroup_inf, radicandSubgroup_kummerField_eq_self hP₁ h₁,
      radicandSubgroup_kummerField_eq_self hP₂ h₂,
      inf_eq_right.mpr (inf_le_left.trans le_sup_left)]
  rw [← hrecover, hrad_eq]

/-- **Linear-disjointness criterion for finite Kummer extensions.** For subgroups
`Δ₁, Δ₂ ≥ TauCeti.powerSubgroup Kˣ n` of finite relative index whose elements admit `n`-th roots
in `E`, the Kummer fields `K(Δ₁^{1/n})` and `K(Δ₂^{1/n})` are linearly disjoint over `K` if and
only if `Δ₁ ⊓ Δ₂ = TauCeti.powerSubgroup Kˣ n`. -/
theorem linearDisjoint_kummerField_iff {Δ₁ Δ₂ : Subgroup Kˣ}
    (hP₁ : TauCeti.powerSubgroup Kˣ n ≤ Δ₁) (hP₂ : TauCeti.powerSubgroup Kˣ n ≤ Δ₂)
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ₁]
    [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ₂]
    (h₁ : ∀ a ∈ Δ₁, ∃ x : E, x ^ n = algebraMap K E a)
    (h₂ : ∀ a ∈ Δ₂, ∃ x : E, x ^ n = algebraMap K E a) :
    (TauCeti.kummerField E n Δ₁).LinearDisjoint (TauCeti.kummerField E n Δ₂) ↔
      Δ₁ ⊓ Δ₂ = TauCeti.powerSubgroup Kˣ n := by
  rw [_root_.IntermediateField.LinearDisjoint.iff_inf_eq_bot, kummerField_inf hP₁ hP₂ h₁ h₂]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, kummerField_powerSubgroup]⟩
  have hrad := congrArg (radicandSubgroup (K := K) (E := E) n) h
  rwa [radicandSubgroup_kummerField_eq_self (le_inf hP₁ hP₂)
      (fun a ha ↦ h₁ a (_root_.Subgroup.mem_inf.mp ha).1),
    radicandSubgroup_bot] at hrad

end LatticeCorrespondence

end IntermediateField

/-! ### 3. Classification of Finite Abelian Extensions of Exponent Dividing `n` -/

private theorem isAbelianGalois_and_exponent_dvd_of_algEquiv {K L M : Type*} [Field K] [Field L]
    [Field M] [Algebra K L] [Algebra K M] (e : L ≃ₐ[K] M) {n : ℕ}
    [IsAbelianGalois K M] (hexp : Monoid.exponent Gal(M/K) ∣ n) :
    IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n := by
  have hab : IsAbelianGalois K L := IsAbelianGalois.of_algHom e.toAlgHom
  refine ⟨hab, ?_⟩
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one] at hexp ⊢
  intro σ
  have h := hexp (e.autCongr σ)
  rw [← map_pow] at h
  exact e.autCongr.injective (h.trans (map_one _).symm)

namespace Algebra

section StandaloneAbelianClassification

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

private theorem abelian_galois_imp_exists_adjoin_range
    (h1 : IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n) :
    ∃ (r : ℕ) (a : Fin r → Kˣ) (α : Fin r → L),
      (∀ i, α i ^ n = algebraMap K L (a i)) ∧
        _root_.IntermediateField.adjoin K (Set.range α) = ⊤ := by
  rcases h1 with ⟨hab, hexp⟩
  let _ : CommGroup Gal(L/K) :=
    { (inferInstance : Group Gal(L/K)) with mul_comm := IsMulCommutative.is_comm.comm }
  obtain ⟨ι, hι, d, hd_gt, ⟨φ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Gal(L/K)
  let r := Fintype.card ι
  let eι : Fin r ≃ ι := (Fintype.equivFin ι).symm
  let U : ι → Type := fun j ↦ Multiplicative (ZMod (d j))
  let π : ∀ i : Fin r, Gal(L/K) →* U (eι i) :=
    fun i ↦ (Pi.evalMonoidHom U (eι i)).comp φ.toMonoidHom
  have hπ_surj : ∀ i : Fin r, Function.Surjective (π i) := fun i u ↦ by
    classical
    exact ⟨φ.symm (Function.update 1 (eι i) u), by simp [π]⟩
  let H : Fin r → Subgroup Gal(L/K) := fun i ↦ (π i).ker
  let F : Fin r → IntermediateField K L := fun i ↦ fixedField (H i)
  have hiInf : (⨅ i, H i) = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [_root_.Subgroup.mem_iInf] at hσ
    apply φ.injective
    refine funext fun j ↦ ?_
    have hj : φ σ (eι (eι.symm j)) = 1 := hσ (eι.symm j)
    rw [eι.apply_symm_apply] at hj
    exact hj.trans (congrFun (map_one φ) j).symm
  have hiSup : (⨆ i, F i) = ⊤ := by
    rw [← _root_.Subgroup.fixedField_iInf, hiInf, fixedField_bot]
  have hFi_rad : ∀ i : Fin r, ∃ (a : Kˣ) (β : F i),
      β ^ n = algebraMap K (F i) a ∧ K⟮β⟯ = ⊤ := by
    intro i
    have hnorm : (H i).Normal := MonoidHom.normal_ker (π i)
    have hgal_i : IsGalois K (F i) := _root_.IsGalois.of_fixedField_normal_subgroup (H i)
    have hfd_i : FiniteDimensional K (F i) := inferInstance
    let eQuot : Gal(F i/K) ≃* U (eι i) :=
      (_root_.IsGalois.normalAutEquivQuotient (H i)).symm.trans
        (QuotientGroup.quotientKerEquivOfSurjective (π i) (hπ_surj i))
    have : Fact (0 < d (eι i)) := ⟨zero_lt_one.trans (hd_gt (eι i))⟩
    have hcyc_i : IsCyclic Gal(F i/K) := isCyclic_of_surjective _ eQuot.symm.surjective
    have hexp_U : Monoid.exponent (U (eι i)) ∣ n := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one] at hexp ⊢
      intro u
      obtain ⟨σ, rfl⟩ := hπ_surj i u
      rw [← map_pow, hexp σ, map_one]
    have hdvd_i : finrank K (F i) ∣ n := by
      rw [← _root_.IsGalois.card_aut_eq_finrank, Nat.card_congr eQuot.toEquiv,
        ← IsCyclic.exponent_eq_card]
      exact hexp_U
    exact (IsGalois.isGalois_and_isCyclic_and_finrank_dvd_iff_exists_units_of_hasEnoughRootsOfUnity
      (K := K) (L := F i) (n := n)).mp ⟨hfd_i, hgal_i, hcyc_i, hdvd_i⟩
  choose a β hβ_pow hβ_gen using hFi_rad
  refine ⟨r, a, fun i ↦ (β i : L), fun i ↦ ?_, ?_⟩
  · simpa using congrArg (Subtype.val : F i → L) (hβ_pow i)
  · refine top_le_iff.mp ?_
    rw [← hiSup]
    refine iSup_le fun i x hx ↦ ?_
    have hx' : (⟨x, hx⟩ : F i) ∈ K⟮β i⟯ := (hβ_gen i) ▸ mem_top
    have hmap : x ∈ K⟮β i⟯.map (F i).val :=
      (K⟮β i⟯.mem_map).mpr ⟨⟨x, hx⟩, hx', rfl⟩
    rw [_root_.IntermediateField.adjoin_map, Set.image_singleton] at hmap
    exact (_root_.IntermediateField.adjoin_simple_le_iff.mpr
      (_root_.IntermediateField.subset_adjoin K _ (Set.mem_range_self i))) hmap

/-- **Classification of standalone finite abelian extensions of exponent dividing `n`.** When `K`
contains `n` distinct `n`-th roots of unity (`n ≠ 0`) and `L / K` is finite-dimensional, the
following are equivalent:
1. `L / K` is abelian Galois and `Monoid.exponent Gal(L/K) ∣ n`;
2. `L = TauCeti.kummerField L n Δ` (`= ⊤`) for some subgroup `Δ ≤ Kˣ` containing `(Kˣ)ⁿ` of finite
   relative index over `(Kˣ)ⁿ` whose elements admit `n`-th roots in `L`;
3. `TauCeti.kummerField L n (PaperLib.Algebra.kummerRadicandSubgroup K L n) = ⊤` and
   `[PaperLib.Algebra.kummerRadicandSubgroup K L n : (Kˣ)ⁿ] = [L : K]`;
4. `L = K(α_1, …, α_r)` for a finite family `a : Fin r → Kˣ` and `α : Fin r → L` satisfying
   `α i ^ n = algebraMap K L (a i)`. -/
theorem isAbelianGalois_and_exponent_dvd_tfae :
    List.TFAE [
      IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n,
      ∃ Δ : Subgroup Kˣ, TauCeti.powerSubgroup Kˣ n ≤ Δ ∧
        (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ ∧
        (∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a) ∧ TauCeti.kummerField L n Δ = ⊤,
      TauCeti.kummerField L n (Algebra.kummerRadicandSubgroup K L n) = ⊤ ∧
        (powMonoidHom n : Kˣ →* Kˣ).range.relIndex (Algebra.kummerRadicandSubgroup K L n) =
          finrank K L,
      ∃ (r : ℕ) (a : Fin r → Kˣ) (α : Fin r → L),
        (∀ i, α i ^ n = algebraMap K L (a i)) ∧
          _root_.IntermediateField.adjoin K (Set.range α) = ⊤] := by
  tfae_have 1 → 4 := abelian_galois_imp_exists_adjoin_range
  tfae_have 4 → 2
  | ⟨r, a, α, hα, hgen⟩ => by
    let B : Subgroup Kˣ := _root_.Subgroup.closure (Set.range a)
    let Δ : Subgroup Kˣ := B ⊔ TauCeti.powerSubgroup Kˣ n
    have hB_fg : B.FG := (_root_.Subgroup.fg_iff B).mpr ⟨Set.range a, rfl, Set.finite_range a⟩
    have hfin : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ :=
      isFiniteRelIndex_sup_powerSubgroup_of_fg hB_fg
    have hΔ_rad : Δ ≤ Algebra.kummerRadicandSubgroup K L n := by
      refine sup_le ((_root_.Subgroup.closure_le _).mpr ?_)
        Algebra.powerSubgroup_le_kummerRadicandSubgroup
      rintro _ ⟨i, rfl⟩
      exact Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mpr ⟨α i, hα i⟩
    have hroots : ∀ u ∈ Δ, ∃ x : L, x ^ n = algebraMap K L u :=
      fun u hu ↦ Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp (hΔ_rad hu)
    have htop : TauCeti.kummerField L n Δ = ⊤ := by
      refine top_le_iff.mp (hgen ▸ _root_.IntermediateField.adjoin_le_iff.mpr ?_)
      rintro _ ⟨i, rfl⟩
      exact TauCeti.mem_kummerField_of_pow_eq
        (_root_.Subgroup.mem_sup_left (_root_.Subgroup.subset_closure ⟨i, rfl⟩)) (hα i)
    exact ⟨Δ, le_sup_right, hfin, hroots, htop⟩
  tfae_have 2 → 3
  | ⟨Δ, hP, hfin, hroots, htop⟩ => by
    have hrad_eq : Algebra.kummerRadicandSubgroup K L n = Δ := by
      rw [← IntermediateField.radicandSubgroup_top (K := K) (E := L) n, ← htop,
        IntermediateField.radicandSubgroup_kummerField_eq_self hP hroots]
    rw [hrad_eq]
    refine ⟨htop, ?_⟩
    have hdeg := TauCeti.finrank_kummerField (E := L) (n := n) (Δ := Δ) hroots
    rw [htop, _root_.IntermediateField.finrank_top'] at hdeg
    exact hdeg.symm
  tfae_have 3 → 2
  | ⟨htop, hidx⟩ => by
    refine ⟨Algebra.kummerRadicandSubgroup K L n, Algebra.powerSubgroup_le_kummerRadicandSubgroup,
      ⟨by rw [hidx]; exact finrank_pos.ne'⟩,
      fun a ha ↦ Algebra.mem_kummerRadicandSubgroup_iff_exists_eq.mp ha, htop⟩
  tfae_have 2 → 1 := fun ⟨Δ, _, _, _, htop⟩ ↦ by
    let e : L ≃ₐ[K] TauCeti.kummerField L n Δ :=
      _root_.IntermediateField.topEquiv.symm.trans (_root_.IntermediateField.equivOfEq htop.symm)
    exact isAbelianGalois_and_exponent_dvd_of_algEquiv e TauCeti.exponent_algEquiv_kummerField_dvd
  tfae_finish

/-- A finite field extension `L / K` (over `K` with enough `n`-th roots of unity) is abelian
Galois of exponent dividing `n` if and only if `L = TauCeti.kummerField L n Δ` for some subgroup
`Δ ≤ Kˣ` containing `(Kˣ)ⁿ` of finite relative index whose elements admit `n`-th roots in `L`. -/
theorem isAbelianGalois_and_exponent_dvd_iff_exists_kummerField :
    (IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n) ↔
      ∃ Δ : Subgroup Kˣ, TauCeti.powerSubgroup Kˣ n ≤ Δ ∧
        (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ ∧
        (∀ a ∈ Δ, ∃ x : L, x ^ n = algebraMap K L a) ∧ TauCeti.kummerField L n Δ = ⊤ :=
  (isAbelianGalois_and_exponent_dvd_tfae (K := K) (L := L) (n := n)).out 1 2

/-- A finite field extension `L / K` (over `K` with enough `n`-th roots of unity) is abelian
Galois of exponent dividing `n` if and only if `L` is generated as the Kummer field of its own
radicand subgroup `PaperLib.Algebra.kummerRadicandSubgroup K L n` with relative index equal to
`[L : K]`. -/
theorem isAbelianGalois_and_exponent_dvd_iff_kummerRadicandSubgroup :
    (IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n) ↔
      TauCeti.kummerField L n (Algebra.kummerRadicandSubgroup K L n) = ⊤ ∧
        (powMonoidHom n : Kˣ →* Kˣ).range.relIndex (Algebra.kummerRadicandSubgroup K L n) =
          finrank K L :=
  (isAbelianGalois_and_exponent_dvd_tfae (K := K) (L := L) (n := n)).out 1 3

/-- A finite field extension `L / K` (over `K` with enough `n`-th roots of unity) is abelian
Galois of exponent dividing `n` if and only if `L` is generated over `K` by finitely many `n`-th
roots of base units in `Kˣ`. -/
theorem isAbelianGalois_and_exponent_dvd_iff_exists_adjoin_range :
    (IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n) ↔
      ∃ (r : ℕ) (a : Fin r → Kˣ) (α : Fin r → L),
        (∀ i, α i ^ n = algebraMap K L (a i)) ∧
          _root_.IntermediateField.adjoin K (Set.range α) = ⊤ :=
  (isAbelianGalois_and_exponent_dvd_tfae (K := K) (L := L) (n := n)).out 1 4

end StandaloneAbelianClassification

end Algebra

/-! ### 4. Bijective Classification Inside a Radical-Closed Ambient Extension -/

namespace IntermediateField

section AmbientAbelianClassification

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

private theorem kummerField_map_val_eq (L : IntermediateField K E) {Δ : Subgroup Kˣ}
    (hΔ : Δ ≤ radicandSubgroup n L) :
    (TauCeti.kummerField L n Δ).map L.val = TauCeti.kummerField E n Δ := by
  rw [TauCeti.kummerField_def, TauCeti.kummerField_def, _root_.IntermediateField.adjoin_map]
  refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
  · rintro _ ⟨y, ⟨a, haΔ, hy⟩, rfl⟩
    exact subset_adjoin K _ ⟨a, haΔ, by simpa using congrArg (Subtype.val : L → E) hy⟩
  · rintro x ⟨a, haΔ, hx⟩
    obtain ⟨z, hzL, hz⟩ := mem_radicandSubgroup_iff.mp (hΔ haΔ)
    have hxL : x ∈ L := (L.exists_mem_pow_eq_iff_of_pow_eq hx).mp ⟨z, hzL, hz⟩
    exact subset_adjoin K _ ⟨⟨x, hxL⟩, ⟨a, haΔ, Subtype.ext (by simpa using hx)⟩, rfl⟩

/-- **Canonical Kummer realization of finite abelian subextensions.** Inside a field extension
`E / K` (with enough `n`-th roots of unity in `K`), an intermediate field `L` is
finite-dimensional and abelian Galois over `K` with `Monoid.exponent Gal(L/K) ∣ n` if and only if
`L = TauCeti.kummerField E n (PaperLib.IntermediateField.radicandSubgroup n L)` and
`PaperLib.IntermediateField.radicandSubgroup n L` has finite relative index over `(Kˣ)ⁿ`. (Note
that every element of `PaperLib.IntermediateField.radicandSubgroup n L` already admits an `n`-th
root in `L ⊆ E`, so this holds without assuming radical closure of `E`!) -/
theorem finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff_radicandSubgroup
    (L : IntermediateField K E) :
    (FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n) ↔
      L = TauCeti.kummerField E n (radicandSubgroup n L) ∧
        (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex (radicandSubgroup n L) := by
  constructor
  · rintro ⟨hfd, hab, hexp⟩
    obtain ⟨htop, hidx⟩ :=
      (Algebra.isAbelianGalois_and_exponent_dvd_iff_kummerRadicandSubgroup
        (K := K) (L := L) (n := n)).mp ⟨hab, hexp⟩
    rw [← radicandSubgroup_def] at htop hidx
    have hfin : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex (radicandSubgroup n L) :=
      ⟨by rw [hidx]; exact finrank_pos.ne'⟩
    have heq : L = TauCeti.kummerField E n (radicandSubgroup n L) := by
      rw [← kummerField_map_val_eq L le_rfl, htop]
      ext x
      simp
    exact ⟨heq, hfin⟩
  · rintro ⟨heq, hfin⟩
    let e := _root_.IntermediateField.equivOfEq heq
    have hfd : FiniteDimensional K L := e.symm.toLinearEquiv.finiteDimensional
    obtain ⟨hab, hexp⟩ :=
      isAbelianGalois_and_exponent_dvd_of_algEquiv e TauCeti.exponent_algEquiv_kummerField_dvd
    exact ⟨hfd, hab, hexp⟩

/-- **Unique subgroup classification inside a radical-closed ambient extension.** If every base
unit `a : Kˣ` admits an `n`-th root in `E`, then an intermediate field `L` of `E / K` is
finite-dimensional and abelian Galois over `K` with `Monoid.exponent Gal(L/K) ∣ n` if and only if
there exists a unique subgroup `Δ ≤ Kˣ` containing `(Kˣ)ⁿ` of finite relative index over `(Kˣ)ⁿ`
such that `L = TauCeti.kummerField E n Δ` (namely
`Δ = PaperLib.IntermediateField.radicandSubgroup n L`). -/
theorem finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a) (L : IntermediateField K E) :
    (FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n) ↔
      ∃! Δ : Subgroup Kˣ, TauCeti.powerSubgroup Kˣ n ≤ Δ ∧
        (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ ∧
        L = TauCeti.kummerField E n Δ := by
  rw [finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff_radicandSubgroup]
  constructor
  · rintro ⟨heq, hfin⟩
    refine ⟨radicandSubgroup n L, ⟨powerSubgroup_le_radicandSubgroup n L, hfin, heq⟩, ?_⟩
    rintro Δ ⟨hP, -, rfl⟩
    exact (radicandSubgroup_kummerField_eq_self hP fun a _ ↦ hroots a).symm
  · rintro ⟨Δ, ⟨hP, hfin, rfl⟩, -⟩
    rw [radicandSubgroup_kummerField_eq_self hP fun a _ ↦ hroots a]
    exact ⟨rfl, hfin⟩

/-- Separably closed specialization of
`PaperLib.IntermediateField.finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff`: over
`[IsSepClosed E]`, every base unit automatically admits an `n`-th root in `E`. -/
theorem finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff_of_isSepClosed
    [IsSepClosed E] (L : IntermediateField K E) :
    (FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n) ↔
      ∃! Δ : Subgroup Kˣ, TauCeti.powerSubgroup Kˣ n ≤ Δ ∧
        (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ ∧
        L = TauCeti.kummerField E n Δ := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have : NeZero (n : K) := hζ.neZero'
  have : NeZero (n : E) := .nat_of_injective (algebraMap K E).injective
  exact finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff
    (fun a ↦ IsSepClosed.exists_pow_nat_eq (algebraMap K E a) n) L

/-- **Order isomorphism between finite-index subgroups of `Kˣ` containing `(Kˣ)ⁿ` and finite
abelian Galois subextensions of `E / K` of exponent dividing `n`**, inside any extension `E / K` in
which every unit of `Kˣ` admits an `n`-th root. -/
noncomputable def kummerFiniteAbelianOrderIso
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a) :
    {Δ : Subgroup Kˣ // TauCeti.powerSubgroup Kˣ n ≤ Δ ∧
        (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ} ≃o
      {L : IntermediateField K E //
        FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n} where
  toFun Δ := ⟨TauCeti.kummerField E n Δ.1, by
    have := Δ.2.2
    exact ⟨inferInstance, inferInstance, TauCeti.exponent_algEquiv_kummerField_dvd⟩⟩
  invFun L := ⟨radicandSubgroup n L.1, ⟨powerSubgroup_le_radicandSubgroup n L.1,
    ((finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff_radicandSubgroup L.1).mp L.2).2⟩⟩
  left_inv Δ := Subtype.ext <| radicandSubgroup_kummerField_eq_self Δ.2.1 fun a _ ↦ hroots a
  right_inv L := Subtype.ext <|
    ((finiteDimensional_and_isAbelianGalois_and_exponent_dvd_iff_radicandSubgroup L.1).mp
      L.2).1.symm
  map_rel_iff' {Δ₁ Δ₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ TauCeti.kummerField_mono h⟩
    change TauCeti.kummerField E n Δ₁.1 ≤ TauCeti.kummerField E n Δ₂.1 at h
    change Δ₁.1 ≤ Δ₂.1
    rw [kummerField_le_iff_le_radicandSubgroup (fun a _ ↦ hroots a),
      radicandSubgroup_kummerField_eq_self Δ₂.2.1 (fun a _ ↦ hroots a)] at h
    exact h

/-- Coercing `PaperLib.IntermediateField.kummerFiniteAbelianOrderIso hroots Δ` to
`IntermediateField K E` yields the Kummer field `TauCeti.kummerField E n Δ.1`. -/
@[simp, grind =]
theorem coe_kummerFiniteAbelianOrderIso_apply
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a)
    (Δ : {Δ : Subgroup Kˣ // TauCeti.powerSubgroup Kˣ n ≤ Δ ∧
      (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ}) :
    (kummerFiniteAbelianOrderIso hroots Δ : IntermediateField K E) =
      TauCeti.kummerField E n Δ.1 :=
  (rfl)

/-- Coercing `(PaperLib.IntermediateField.kummerFiniteAbelianOrderIso hroots).symm L` to
`Subgroup Kˣ` yields `PaperLib.IntermediateField.radicandSubgroup n L.1`. -/
@[simp, grind =]
theorem coe_kummerFiniteAbelianOrderIso_symm_apply
    (hroots : ∀ a : Kˣ, ∃ x : E, x ^ n = algebraMap K E a)
    (L : {L : IntermediateField K E //
      FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n}) :
    ((kummerFiniteAbelianOrderIso hroots).symm L : Subgroup Kˣ) = radicandSubgroup n L.1 :=
  (rfl)

/-- Separably closed specialization of `PaperLib.IntermediateField.kummerFiniteAbelianOrderIso`:
over `[IsSepClosed E]`, finite-index subgroups of `Kˣ` containing `(Kˣ)ⁿ` correspond bijectively
and monotonically to finite abelian Galois subextensions of `E / K` of exponent dividing `n`. -/
noncomputable def kummerFiniteAbelianOrderIsoOfIsSepClosed [IsSepClosed E] :
    {Δ : Subgroup Kˣ // TauCeti.powerSubgroup Kˣ n ≤ Δ ∧
        (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ} ≃o
      {L : IntermediateField K E //
        FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n} :=
  kummerFiniteAbelianOrderIso fun a ↦ by
    obtain ⟨_, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
    have : NeZero (n : K) := hζ.neZero'
    have : NeZero (n : E) := .nat_of_injective (algebraMap K E).injective
    exact IsSepClosed.exists_pow_nat_eq (algebraMap K E a) n

/-- Coercing `PaperLib.IntermediateField.kummerFiniteAbelianOrderIsoOfIsSepClosed Δ` to
`IntermediateField K E` yields the Kummer field `TauCeti.kummerField E n Δ.1`. -/
@[simp, grind =]
theorem coe_kummerFiniteAbelianOrderIsoOfIsSepClosed_apply [IsSepClosed E]
    (Δ : {Δ : Subgroup Kˣ // TauCeti.powerSubgroup Kˣ n ≤ Δ ∧
      (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ}) :
    (kummerFiniteAbelianOrderIsoOfIsSepClosed (K := K) (E := E) (n := n) Δ :
        IntermediateField K E) =
      TauCeti.kummerField E n Δ.1 :=
  (rfl)

/-- Coercing `(PaperLib.IntermediateField.kummerFiniteAbelianOrderIsoOfIsSepClosed).symm L` to
`Subgroup Kˣ` yields `PaperLib.IntermediateField.radicandSubgroup n L.1`. -/
@[simp, grind =]
theorem coe_kummerFiniteAbelianOrderIsoOfIsSepClosed_symm_apply [IsSepClosed E]
    (L : {L : IntermediateField K E //
      FiniteDimensional K L ∧ IsAbelianGalois K L ∧ Monoid.exponent Gal(L/K) ∣ n}) :
    ((kummerFiniteAbelianOrderIsoOfIsSepClosed (K := K) (E := E) (n := n)).symm L : Subgroup Kˣ) =
      radicandSubgroup n L.1 :=
  (rfl)

end AmbientAbelianClassification

/-! ### 5. Biquadratic Linear-Disjointness Witness over `ℚ` -/

section BiquadraticWitness

open scoped PaperLib.HasEnoughRootsOfUnity

private lemma kummerField_two_zpowers_sup_powerSubgroup {K E : Type*} [Field K] [Field E]
    [Algebra K E] [NeZero (2 : K)] {u : Kˣ} {r : E} (hr : r ^ 2 = algebraMap K E u) :
    TauCeti.kummerField E 2 (_root_.Subgroup.zpowers u ⊔ TauCeti.powerSubgroup Kˣ 2) = K⟮r⟯ := by
  rw [kummerField_sup_powerSubgroup]
  refine le_antisymm (TauCeti.kummerField_le_iff.mpr fun a ha x hx ↦ ?_)
    (adjoin_simple_le_iff.mpr
      (TauCeti.mem_kummerField_of_pow_eq (_root_.Subgroup.mem_zpowers u) hr))
  obtain ⟨k, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp ha
  have hk_pow : (r ^ k) ^ 2 = algebraMap K E (u ^ k : Kˣ) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hr,
      Units.val_zpow_eq_zpow_val, map_zpow₀]
  exact (K⟮r⟯.exists_mem_pow_eq_iff_of_pow_eq hx).mp
    ⟨r ^ k, zpow_mem (mem_adjoin_simple_self K r) k, hk_pow⟩

/-- **Concrete biquadratic Kummer witness over `ℚ` inside `AlgebraicClosure ℚ`.** For the square
classes `Δ₁ = ⟨2⟩ ⊔ (ℚˣ)²` and `Δ₂ = ⟨3⟩ ⊔ (ℚˣ)²`, the quadratic Kummer fields `ℚ(Δ₁^{1/2})` and
`ℚ(Δ₂^{1/2})` are linearly disjoint over `ℚ` (`Δ₁ ⊓ Δ₂ = (ℚˣ)²`), and the biquadratic Kummer field
`ℚ((Δ₁ ⊔ Δ₂)^{1/2})` has degree `4` over `ℚ`. -/
theorem linearDisjoint_and_finrank_biquadratic_kummerField_rat :
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let u3 : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
    let Δ₁ : Subgroup ℚˣ := _root_.Subgroup.zpowers u2 ⊔ TauCeti.powerSubgroup ℚˣ 2
    let Δ₂ : Subgroup ℚˣ := _root_.Subgroup.zpowers u3 ⊔ TauCeti.powerSubgroup ℚˣ 2
    (TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ₁).LinearDisjoint
      (TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ₂) ∧
      finrank ℚ ↥(TauCeti.kummerField (AlgebraicClosure ℚ) 2 (Δ₁ ⊔ Δ₂)) = 4 ∧
      Δ₁ ⊓ Δ₂ = TauCeti.powerSubgroup ℚˣ 2 := by
  intro u2 u3 Δ₁ Δ₂
  obtain ⟨r2, hr2⟩ := IsSepClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) 2
  obtain ⟨r3, hr3⟩ := IsSepClosed.exists_pow_nat_eq (3 : AlgebraicClosure ℚ) 2
  have hr2' : r2 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) u2 := by simpa [u2] using hr2
  have hr3' : r3 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) u3 := by simpa [u3] using hr3
  have hK1 : TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ₁ = ℚ⟮r2⟯ :=
    kummerField_two_zpowers_sup_powerSubgroup hr2'
  have hK2 : TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ₂ = ℚ⟮r3⟯ :=
    kummerField_two_zpowers_sup_powerSubgroup hr3'
  have hnot2 : ¬ IsSquare (2 : ℚ) := by norm_num
  have hnot3 : ¬ IsSquare (3 : ℚ) := by norm_num
  have hfin1 : finrank ℚ ℚ⟮r2⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
      (a := (2 : ℚ)) (by simpa using hr2) hnot2
  have hfin2 : finrank ℚ ℚ⟮r3⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
      (a := (3 : ℚ)) (by simpa using hr3) hnot3
  have hfd1 : FiniteDimensional ℚ ℚ⟮r2⟯ := .of_finrank_pos (by omega)
  have hfd2 : FiniteDimensional ℚ ℚ⟮r3⟯ := .of_finrank_pos (by omega)
  have hgal1 : IsGalois ℚ ℚ⟮r2⟯ := by
    rw [← hK1]
    infer_instance
  have hinf_bot : ℚ⟮r2⟯ ⊓ ℚ⟮r3⟯ = ⊥ := by
    by_contra hne
    have hle_left : ℚ⟮r2⟯ ⊓ ℚ⟮r3⟯ ≤ ℚ⟮r2⟯ := inf_le_left
    have hfd_inf : FiniteDimensional ℚ ↥(ℚ⟮r2⟯ ⊓ ℚ⟮r3⟯) :=
      .of_injective (inclusion hle_left).toLinearMap (inclusion hle_left).injective
    have hgt1 : 1 < finrank ℚ ↥(ℚ⟮r2⟯ ⊓ ℚ⟮r3⟯) := by
      have hpos : 0 < finrank ℚ ↥(ℚ⟮r2⟯ ⊓ ℚ⟮r3⟯) := finrank_pos
      by_contra! hle1
      have heq1 : finrank ℚ ↥(ℚ⟮r2⟯ ⊓ ℚ⟮r3⟯) = 1 := by omega
      exact hne (eq_of_le_of_finrank_eq bot_le
        (by rw [_root_.IntermediateField.finrank_bot, heq1])).symm
    have hle2_1 : finrank ℚ ↥(ℚ⟮r2⟯ ⊓ ℚ⟮r3⟯) ≤ 2 :=
      hfin1 ▸ finrank_le_of_le_right inf_le_left
    have heq2 : finrank ℚ ↥(ℚ⟮r2⟯ ⊓ ℚ⟮r3⟯) = 2 := by omega
    have heq_1 : ℚ⟮r2⟯ ⊓ ℚ⟮r3⟯ = ℚ⟮r2⟯ :=
      eq_of_le_of_finrank_eq inf_le_left (heq2.trans hfin1.symm)
    have heq_2 : ℚ⟮r2⟯ ⊓ ℚ⟮r3⟯ = ℚ⟮r3⟯ :=
      eq_of_le_of_finrank_eq inf_le_right (heq2.trans hfin2.symm)
    have hsame : ℚ⟮r2⟯ = ℚ⟮r3⟯ := heq_1.symm.trans heq_2
    have hsq6 := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq
      (a := (2 : ℚ)) (c := (3 : ℚ)) (by simpa using hr2) (by simpa using hr3) hsame
    norm_num at hsq6
  have hld : ℚ⟮r2⟯.LinearDisjoint ℚ⟮r3⟯ :=
    _root_.IntermediateField.LinearDisjoint.of_inf_eq_bot hinf_bot
  have hld' : (TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ₁).LinearDisjoint
      (TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ₂) := hK1 ▸ hK2 ▸ hld
  have hfin_Δ₁ : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.IsFiniteRelIndex Δ₁ :=
    isFiniteRelIndex_sup_powerSubgroup_of_fg ((_root_.Subgroup.fg_iff _).mpr
      ⟨{u2}, (_root_.Subgroup.zpowers_eq_closure u2).symm, Set.finite_singleton u2⟩)
  have hfin_Δ₂ : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.IsFiniteRelIndex Δ₂ :=
    isFiniteRelIndex_sup_powerSubgroup_of_fg ((_root_.Subgroup.fg_iff _).mpr
      ⟨{u3}, (_root_.Subgroup.zpowers_eq_closure u3).symm, Set.finite_singleton u3⟩)
  have hinf_Δ : Δ₁ ⊓ Δ₂ = TauCeti.powerSubgroup ℚˣ 2 :=
    (linearDisjoint_kummerField_iff le_sup_right le_sup_right
      (fun a _ ↦ IsSepClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) 2)
      (fun a _ ↦ IsSepClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) 2)).mp hld'
  have hsup : TauCeti.kummerField (AlgebraicClosure ℚ) 2 (Δ₁ ⊔ Δ₂) = ℚ⟮r2⟯ ⊔ ℚ⟮r3⟯ := by
    rw [kummerField_sup
      (fun a _ ↦ IsSepClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) 2)
      (fun a _ ↦ IsSepClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) 2),
      hK1, hK2]
  refine ⟨hld', ?_, hinf_Δ⟩
  rw [hsup, hld.finrank_sup, hfin1, hfin2]

end BiquadraticWitness

end IntermediateField

end PaperLib
