module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ExtendedBruhat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem

/-!
# Translated Big-Cell Charts, Local Product Trivialization, and Relative Position on Flag Quotients

For a group `G` and subgroups `U, B, P, P₁, P₂ ≤ G` (not assumed normal), this module develops
translated big-cell charts, local product trivializations of flag fibrations, and relative position
on parabolic coset spaces, together with Tits-system and extended-Tits-system classifications:

1. **Translated big-cell charts and local product trivialization**:
   `bigCellChart U P g₀ : U → G ⧸ P` sends `u` to `(g₀ * u) P`, with range
   `bigCellChartRange U P g₀ ⊆ G ⧸ P`. Injectivity is characterized sharply by `U ⊓ P = ⊥`
   (`bigCellChart_injective_iff`). For `B ≤ P`, the equivariant projection
   `flagFiberProj hBP : G ⧸ B → G ⧸ P` has fiber over `g₀ P` identified with `P ⧸ B.subgroupOf P`
   (`flagFiberEquiv`), and whenever `U ⊓ P = ⊥` admits the local product trivialization
   `localProductTriv` of `{x : G ⧸ B // flagFiberProj hBP x ∈ bigCellChartRange U P g₀}`.
2. **Relative position on coset spaces**:
   `InRelativePosition P₁ P₂ w x₁ x₂` holds when representatives `g₁, g₂ ∈ G` satisfy
   `g₁⁻¹ * g₂ ∈ P₁ w P₂`. The canonical invariant `relativePosition P₁ P₂ : G ⧸ P₁ → G ⧸ P₂ →
   P₁ \ G / P₂` is left `G`-invariant, satisfies `InRelativePosition P₁ P₂ w x₁ x₂ ↔
   relativePosition P₁ P₂ x₁ x₂ = P₁ w P₂`, is reflexive at `1` (characterizing equality when
   `P₁ = P₂`), symmetric under `w ↦ w⁻¹`, and yields unique double-coset classification
   (`existsUnique_doubleCoset_inRelativePosition`).
3. **Tits-system and extended-Tits-system relative position classification**:
   For `T : TauCeti.TitsSystem G` and `I, J : Set T.simple`, `titsRelativePosition` classifies
   relative position on `G ⧸ P_I` and `G ⧸ P_J` by `W_I \ W / W_J`. For `G₀ ◁ G`,
   `T : TauCeti.TitsSystem G₀`, and `ω` normalizing `T.ambientParabolic J`,
   `extendedTitsRelativePosition` classifies relative position in the `ω`-Kottwitz component via
   `T.extendedParabolicDoubleCosetFiberEquiv I J hω`.
4. **Nontrivial `GL₂(ℚ)` witnesses and sharpness counterexample**:
   `lowerUnitriangularGroup m R ⊓ TauCeti.upperTriangularGroup m R = ⊥` over any commutative ring
   `R`, witnessing big-cell injectivity, nontriviality of `localProductTriv`, and distinct relative
   positions `1` vs swap `s` on `GL₂(ℚ)`, while `U = P = ⊤` on `Multiplicative (ZMod 2)` shows
   sharpness of `U ⊓ P = ⊥`.

## Main declarations

* `AlgebraicGeometry.Parahoric.bigCellChart`, `AlgebraicGeometry.Parahoric.bigCellChartRange`,
  `AlgebraicGeometry.Parahoric.bigCellChart_injective_iff`,
  `AlgebraicGeometry.Parahoric.bigCellChart_injective`,
  `AlgebraicGeometry.Parahoric.bigCellChartEquivRange`
* `AlgebraicGeometry.Parahoric.flagFiberProj`, `AlgebraicGeometry.Parahoric.flagFiberEquiv`,
  `AlgebraicGeometry.Parahoric.localProductTriv`
* `AlgebraicGeometry.Parahoric.InRelativePosition`, `AlgebraicGeometry.Parahoric.relativePosition`,
  `AlgebraicGeometry.Parahoric.inRelativePosition_mk_iff`,
  `AlgebraicGeometry.Parahoric.inRelativePosition_left_smul`,
  `AlgebraicGeometry.Parahoric.inRelativePosition_doubleCoset_iff`,
  `AlgebraicGeometry.Parahoric.inRelativePosition_refl`,
  `AlgebraicGeometry.Parahoric.inRelativePosition_symm`,
  `AlgebraicGeometry.Parahoric.existsUnique_doubleCoset_inRelativePosition`
* `AlgebraicGeometry.Parahoric.titsRelativePosition`,
  `AlgebraicGeometry.Parahoric.inRelativePosition_standardParabolic_iff`,
  `AlgebraicGeometry.Parahoric.existsUnique_weylDoubleCoset_inRelativePosition`,
  `AlgebraicGeometry.Parahoric.kottwitzDoubleCosetProj_relativePosition`,
  `AlgebraicGeometry.Parahoric.extendedTitsRelativePosition`,
  `AlgebraicGeometry.Parahoric.inRelativePosition_ambientParabolic_iff`,
  `AlgebraicGeometry.Parahoric.existsUnique_extendedWeylDoubleCoset_inRelativePosition`
* `AlgebraicGeometry.Parahoric.lowerUnitriangularGroup`,
  `AlgebraicGeometry.Parahoric.lowerUnitriangularGroup_inf_upperTriangularGroup`,
  `AlgebraicGeometry.Parahoric.bigCellChart_injective_glTwo_rat`,
  `AlgebraicGeometry.Parahoric.nontrivial_localProductTriv_glTwo_rat`,
  `AlgebraicGeometry.Parahoric.distinct_relativePosition_glTwo_rat`,
  `AlgebraicGeometry.Parahoric.not_injective_bigCellChart_top`,
  `AlgebraicGeometry.Parahoric.not_injective_bigCellChart_top_zmod_two`
-/

public section

open scoped Pointwise

namespace AlgebraicGeometry.Parahoric

/-! ### 1. Translated Big-Cell Charts and Local Product Trivialization -/

section BigCellChart
variable {G : Type*} [Group G]

/-- The **translated big-cell chart** `U → G ⧸ P` centered at `g₀ : G`, sending `u ∈ U` to
`(g₀ * u) P`. -/
def bigCellChart (U P : Subgroup G) (g₀ : G) : U → G ⧸ P :=
  fun u ↦ ((g₀ * (u : G) : G) : G ⧸ P)

/-- Unfolding formula for `bigCellChart`. -/
theorem bigCellChart_def (U P : Subgroup G) (g₀ : G) :
    bigCellChart U P g₀ = fun u : U ↦ ((g₀ * (u : G) : G) : G ⧸ P) := by rfl

/-- At `u = 1`, `bigCellChart U P g₀` evaluates to the base coset `g₀ P`. -/
@[simp, grind =] theorem bigCellChart_one (U P : Subgroup G) (g₀ : G) :
    bigCellChart U P g₀ 1 = (g₀ : G ⧸ P) := by simp [bigCellChart]

/-- Left translation by `g : G` moves `bigCellChart U P g₀` to `bigCellChart U P (g * g₀)`. -/
@[simp, grind =] theorem bigCellChart_smul (U P : Subgroup G) (g g₀ : G) (u : U) :
    g • bigCellChart U P g₀ u = bigCellChart U P (g * g₀) u := by
  change ((g * (g₀ * (u : G)) : G) : G ⧸ P) = ((g * g₀ * (u : G) : G) : G ⧸ P)
  rw [mul_assoc]

/-- The **translated big-cell range** `g₀ U P / P ⊆ G ⧸ P`. -/
def bigCellChartRange (U P : Subgroup G) (g₀ : G) : Set (G ⧸ P) :=
  Set.range (bigCellChart U P g₀)

/-- Unfolding formula for `bigCellChartRange`. -/
theorem bigCellChartRange_def (U P : Subgroup G) (g₀ : G) :
    bigCellChartRange U P g₀ = Set.range (bigCellChart U P g₀) := by rfl

/-- Orbit characterization of membership in `bigCellChartRange U P g₀`. -/
@[grind =] theorem mem_bigCellChartRange_iff (U P : Subgroup G) (g₀ : G) (x : G ⧸ P) :
    x ∈ bigCellChartRange U P g₀ ↔ ∃ u ∈ U, ((g₀ * u : G) : G ⧸ P) = x := by
  simp [bigCellChartRange, bigCellChart]

/-- The center coset `g₀ P` always lies in `bigCellChartRange U P g₀`. -/
theorem coe_mem_bigCellChartRange (U P : Subgroup G) (g₀ : G) :
    (g₀ : G ⧸ P) ∈ bigCellChartRange U P g₀ := ⟨1, bigCellChart_one U P g₀⟩

/-- Every value of `bigCellChart U P g₀` lies in `bigCellChartRange U P g₀`. -/
theorem bigCellChart_mem_range (U P : Subgroup G) (g₀ : G) (u : U) :
    bigCellChart U P g₀ u ∈ bigCellChartRange U P g₀ := Set.mem_range_self u

/-- Left translation of `bigCellChartRange U P g₀` equals `bigCellChartRange U P (g * g₀)`. -/
@[simp, grind =] theorem bigCellChartRange_smul (U P : Subgroup G) (g g₀ : G) :
    g • bigCellChartRange U P g₀ = bigCellChartRange U P (g * g₀) := by
  ext x
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨bigCellChart U P g₀ u, ⟨u, rfl⟩,
    (bigCellChart_smul U P g g₀ u).trans hu⟩⟩
  rintro ⟨_, ⟨u, rfl⟩, rfl⟩
  exact ⟨u, (bigCellChart_smul U P g g₀ u).symm⟩

/-- **Sharp injectivity criterion for translated big-cell charts**: `bigCellChart U P g₀` is
injective if and only if `U ⊓ P = ⊥`. -/
theorem bigCellChart_injective_iff (U P : Subgroup G) (g₀ : G) :
    Function.Injective (bigCellChart U P g₀) ↔ U ⊓ P = ⊥ := by
  constructor
  · intro hinj; rw [eq_bot_iff]; intro x hx
    have hEq : bigCellChart U P g₀ ⟨x, hx.1⟩ = bigCellChart U P g₀ 1 := by
      rw [bigCellChart_one]; change ((g₀ * x : G) : G ⧸ P) = (g₀ : G ⧸ P)
      rw [QuotientGroup.eq]
      have hcalc : (g₀ * x)⁻¹ * g₀ = x⁻¹ := by group
      rw [hcalc]; exact P.inv_mem hx.2
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (hinj hEq))
  · intro hUP u₁ u₂ hEq
    have hP : (g₀ * (u₁ : G))⁻¹ * (g₀ * (u₂ : G)) ∈ P := QuotientGroup.eq.mp hEq
    have hcalc : (g₀ * (u₁ : G))⁻¹ * (g₀ * (u₂ : G)) = (u₁ : G)⁻¹ * (u₂ : G) := by group
    rw [hcalc] at hP
    have hbot : (u₁ : G)⁻¹ * (u₂ : G) ∈ U ⊓ P := ⟨U.mul_mem (U.inv_mem u₁.2) u₂.2, hP⟩
    rw [hUP, Subgroup.mem_bot] at hbot
    exact Subtype.ext (inv_mul_eq_one.mp hbot)

/-- Injectivity of `bigCellChart U P g₀` whenever `U ⊓ P = ⊥`. -/
theorem bigCellChart_injective {U P : Subgroup G} (hUP : U ⊓ P = ⊥) (g₀ : G) :
    Function.Injective (bigCellChart U P g₀) := (bigCellChart_injective_iff U P g₀).mpr hUP

/-- Bijection between `U` and `bigCellChartRange U P g₀` when `U ⊓ P = ⊥`. -/
noncomputable def bigCellChartEquivRange {U P : Subgroup G} (hUP : U ⊓ P = ⊥) (g₀ : G) :
    U ≃ bigCellChartRange U P g₀ :=
  Equiv.ofInjective (bigCellChart U P g₀) (bigCellChart_injective hUP g₀)

/-- Underlying coset value of `bigCellChartEquivRange`. -/
@[simp, grind =] theorem bigCellChartEquivRange_apply {U P : Subgroup G} (hUP : U ⊓ P = ⊥)
    (g₀ : G) (u : U) : (bigCellChartEquivRange hUP g₀ u).1 = bigCellChart U P g₀ u := by rfl

/-- Canonical projection `G ⧸ B → G ⧸ P` for subgroups `B ≤ P` (neither assumed normal), defined
by descending `g ↦ g P` along `Quotient.liftOn'`. -/
def flagFiberProj {B P : Subgroup G} (hBP : B ≤ P) : G ⧸ B → G ⧸ P :=
  fun x ↦ Quotient.liftOn' x (fun g : G ↦ (g : G ⧸ P))
    fun _ _ hab ↦ QuotientGroup.eq.mpr (hBP (QuotientGroup.leftRel_apply.mp hab))

/-- Explicit quotient-lift formula for `flagFiberProj`. -/
theorem flagFiberProj_def {B P : Subgroup G} (hBP : B ≤ P) (x : G ⧸ B) :
    flagFiberProj hBP x = Quotient.liftOn' x (fun g : G ↦ (g : G ⧸ P))
      fun _ _ hab ↦ QuotientGroup.eq.mpr (hBP (QuotientGroup.leftRel_apply.mp hab)) := by rfl

/-- `flagFiberProj hBP` coincides with Mathlib's `Subgroup.quotientMapOfLE hBP`. -/
theorem flagFiberProj_eq_quotientMapOfLE {B P : Subgroup G} (hBP : B ≤ P) :
    flagFiberProj hBP = Subgroup.quotientMapOfLE hBP := by
  funext x; induction x using QuotientGroup.induction_on with | H g => rfl

/-- Evaluation of `flagFiberProj hBP` on a left coset `g B`. -/
@[simp, grind =] theorem flagFiberProj_mk {B P : Subgroup G} (hBP : B ≤ P) (g : G) :
    flagFiberProj hBP (g : G ⧸ B) = (g : G ⧸ P) := by rfl

/-- Surjectivity of `flagFiberProj hBP : G ⧸ B → G ⧸ P`. -/
theorem flagFiberProj_surjective {B P : Subgroup G} (hBP : B ≤ P) :
    Function.Surjective (flagFiberProj hBP) := fun q ↦ by
  induction q using QuotientGroup.induction_on with | H g => exact ⟨(g : G ⧸ B), rfl⟩

/-- Left `G`-equivariance of `flagFiberProj hBP`. -/
@[simp, grind =] theorem flagFiberProj_smul {B P : Subgroup G} (hBP : B ≤ P) (g : G)
    (x : G ⧸ B) : flagFiberProj hBP (g • x) = g • flagFiberProj hBP x := by
  induction x using QuotientGroup.induction_on with | H a => rfl

/-- **Fiber identification of `flagFiberProj hBP`**: for `B ≤ P` and `g₀ : G`, the fiber
`{x : G ⧸ B // flagFiberProj hBP x = g₀ P}` is canonically equivalent to `P ⧸ B.subgroupOf P`,
with inverse sending `p (B ∩ P)` to `(g₀ * p) B`. -/
noncomputable def flagFiberEquiv {B P : Subgroup G} (hBP : B ≤ P) (g₀ : G) :
    {x : G ⧸ B // flagFiberProj hBP x = (g₀ : G ⧸ P)} ≃ P ⧸ B.subgroupOf P := by
  let invMap : P ⧸ B.subgroupOf P → {x : G ⧸ B // flagFiberProj hBP x = (g₀ : G ⧸ P)} :=
    fun q ↦ Quotient.liftOn' q
      (fun p : P ↦ ⟨((g₀ * (p : G) : G) : G ⧸ B), by
        rw [flagFiberProj_mk, QuotientGroup.eq]
        have hcalc : (g₀ * (p : G))⁻¹ * g₀ = (p : G)⁻¹ := by group
        rw [hcalc]; exact P.inv_mem p.2⟩)
      fun p₁ p₂ hp ↦ Subtype.ext <| QuotientGroup.eq.mpr <| by
        have hB : (p₁ : G)⁻¹ * (p₂ : G) ∈ B :=
          Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hp)
        have hcalc : (g₀ * (p₁ : G))⁻¹ * (g₀ * (p₂ : G)) = (p₁ : G)⁻¹ * (p₂ : G) := by group
        rwa [hcalc]
  refine (Equiv.ofBijective invMap ⟨fun q₁ q₂ hEq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩).symm
  · induction q₁ using QuotientGroup.induction_on with | H p₁ =>
    induction q₂ using QuotientGroup.induction_on with | H p₂ =>
    have hB : (g₀ * (p₁ : G))⁻¹ * (g₀ * (p₂ : G)) ∈ B :=
      QuotientGroup.eq.mp (congrArg Subtype.val hEq)
    have hcalc : (g₀ * (p₁ : G))⁻¹ * (g₀ * (p₂ : G)) = (p₁ : G)⁻¹ * (p₂ : G) := by group
    rw [hcalc] at hB; exact QuotientGroup.eq.mpr hB
  · induction x using QuotientGroup.induction_on with | H g =>
    have hgP : g₀⁻¹ * g ∈ P := QuotientGroup.eq.mp (flagFiberProj_mk hBP g ▸ hx).symm
    refine ⟨((⟨g₀⁻¹ * g, hgP⟩ : P) : P ⧸ B.subgroupOf P), Subtype.ext ?_⟩
    change ((g₀ * (g₀⁻¹ * g) : G) : G ⧸ B) = (g : G ⧸ B); rw [mul_inv_cancel_left]

/-- Inverse evaluation of `flagFiberEquiv hBP g₀` on a coset `p (B ∩ P)`. -/
@[simp, grind =] theorem flagFiberEquiv_symm_mk {B P : Subgroup G} (hBP : B ≤ P) (g₀ : G) (p : P) :
    ((flagFiberEquiv hBP g₀).symm (p : P ⧸ B.subgroupOf P)).1 =
      ((g₀ * (p : G) : G) : G ⧸ B) := by rfl

/-- Forward evaluation of `flagFiberEquiv hBP g₀` on `g B` in the fiber over `g₀ P`. -/
@[simp, grind =] theorem flagFiberEquiv_mk {B P : Subgroup G} (hBP : B ≤ P) (g₀ g : G)
    (hg : flagFiberProj hBP (g : G ⧸ B) = (g₀ : G ⧸ P)) :
    flagFiberEquiv hBP g₀ ⟨(g : G ⧸ B), hg⟩ =
      ((⟨g₀⁻¹ * g, QuotientGroup.eq.mp (flagFiberProj_mk hBP g ▸ hg).symm⟩ : P) :
        P ⧸ B.subgroupOf P) := by
  apply (flagFiberEquiv hBP g₀).symm.injective; ext1
  rw [Equiv.symm_apply_apply, flagFiberEquiv_symm_mk]
  exact congrArg (fun z : G ↦ (z : G ⧸ B)) (mul_inv_cancel_left g₀ g).symm

/-- **Local product trivialization over a translated big cell**: for subgroups `B ≤ P` and `U`
satisfying `U ⊓ P = ⊥`, `(u, p (B ∩ P)) ↦ (g₀ * u * p) B` defines a canonical bijection
`U × (P ⧸ B.subgroupOf P) ≃ {x : G ⧸ B // flagFiberProj hBP x ∈ bigCellChartRange U P g₀}`. -/
noncomputable def localProductTriv {B P U : Subgroup G} (hBP : B ≤ P) (hUP : U ⊓ P = ⊥) (g₀ : G) :
    U × (P ⧸ B.subgroupOf P) ≃
      {x : G ⧸ B // flagFiberProj hBP x ∈ bigCellChartRange U P g₀} := by
  let liftPt : U → (P ⧸ B.subgroupOf P) → G ⧸ B := fun u q ↦
    Quotient.liftOn' q (fun p : P ↦ ((g₀ * (u : G) * (p : G) : G) : G ⧸ B))
      fun p₁ p₂ hp ↦ QuotientGroup.eq.mpr <| by
        have hB : (p₁ : G)⁻¹ * (p₂ : G) ∈ B :=
          Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hp)
        have hcalc : (g₀ * (u : G) * (p₁ : G))⁻¹ * (g₀ * (u : G) * (p₂ : G)) =
            (p₁ : G)⁻¹ * (p₂ : G) := by group
        rwa [hcalc]
  have hproj : ∀ (u : U) (q : P ⧸ B.subgroupOf P),
      flagFiberProj hBP (liftPt u q) = bigCellChart U P g₀ u := fun u q ↦ by
    induction q using QuotientGroup.induction_on with | H p =>
    change ((g₀ * (u : G) * (p : G) : G) : G ⧸ P) = ((g₀ * (u : G) : G) : G ⧸ P)
    rw [QuotientGroup.eq]
    have hcalc : (g₀ * (u : G) * (p : G))⁻¹ * (g₀ * (u : G)) = (p : G)⁻¹ := by group
    rw [hcalc]; exact P.inv_mem p.2
  refine Equiv.ofBijective
    (fun uq ↦ ⟨liftPt uq.1 uq.2, hproj uq.1 uq.2 ▸ bigCellChart_mem_range U P g₀ uq.1⟩) ⟨?_, ?_⟩
  · rintro ⟨u₁, q₁⟩ ⟨u₂, q₂⟩ hEq
    have hval : liftPt u₁ q₁ = liftPt u₂ q₂ := congrArg Subtype.val hEq
    have hu : u₁ = u₂ := bigCellChart_injective hUP g₀ (by rw [← hproj u₁ q₁, ← hproj u₂ q₂, hval])
    subst hu; refine Prod.ext rfl ?_
    induction q₁ using QuotientGroup.induction_on with | H p₁ =>
    induction q₂ using QuotientGroup.induction_on with | H p₂ =>
    have hB : (g₀ * (u₁ : G) * (p₁ : G))⁻¹ * (g₀ * (u₁ : G) * (p₂ : G)) ∈ B :=
      QuotientGroup.eq.mp hval
    have hcalc : (g₀ * (u₁ : G) * (p₁ : G))⁻¹ * (g₀ * (u₁ : G) * (p₂ : G)) =
        (p₁ : G)⁻¹ * (p₂ : G) := by group
    rw [hcalc] at hB; exact QuotientGroup.eq.mpr hB
  · rintro ⟨x, hx⟩
    induction x using QuotientGroup.induction_on with | H g =>
    obtain ⟨u, huU, huEq⟩ := (mem_bigCellChartRange_iff U P g₀ _).mp hx
    have hpP : (g₀ * u)⁻¹ * g ∈ P := QuotientGroup.eq.mp huEq
    refine ⟨(⟨u, huU⟩, (⟨(g₀ * u)⁻¹ * g, hpP⟩ : P)), Subtype.ext ?_⟩
    change ((g₀ * u * ((g₀ * u)⁻¹ * g) : G) : G ⧸ B) = (g : G ⧸ B); rw [mul_inv_cancel_left]

/-- Evaluation of `localProductTriv` on `(u, p (B ∩ P))`. -/
@[simp, grind =] theorem localProductTriv_apply {B P U : Subgroup G} (hBP : B ≤ P)
    (hUP : U ⊓ P = ⊥) (g₀ : G) (u : U) (p : P) :
    (localProductTriv hBP hUP g₀ (u, (p : P ⧸ B.subgroupOf P))).1 =
      ((g₀ * (u : G) * (p : G) : G) : G ⧸ B) := by rfl

/-- Compatibility of `localProductTriv` with `flagFiberProj` and `bigCellChart`. -/
@[simp, grind =] theorem flagFiberProj_localProductTriv {B P U : Subgroup G} (hBP : B ≤ P)
    (hUP : U ⊓ P = ⊥) (g₀ : G) (uq : U × (P ⧸ B.subgroupOf P)) :
    flagFiberProj hBP (localProductTriv hBP hUP g₀ uq).1 = bigCellChart U P g₀ uq.1 := by
  rcases uq with ⟨u, q⟩
  induction q using QuotientGroup.induction_on with | H p =>
  rw [localProductTriv_apply, flagFiberProj_mk]
  change ((g₀ * (u : G) * (p : G) : G) : G ⧸ P) = ((g₀ * (u : G) : G) : G ⧸ P)
  rw [QuotientGroup.eq]
  have hcalc : (g₀ * (u : G) * (p : G))⁻¹ * (g₀ * (u : G)) = (p : G)⁻¹ := by group
  rw [hcalc]; exact P.inv_mem p.2

/-- Restricting `localProductTriv` to `u = 1` recovers `(flagFiberEquiv hBP g₀).symm`. -/
@[simp, grind =] theorem localProductTriv_one_fst {B P U : Subgroup G} (hBP : B ≤ P)
    (hUP : U ⊓ P = ⊥) (g₀ : G) (q : P ⧸ B.subgroupOf P) :
    (localProductTriv hBP hUP g₀ (1, q)).1 = ((flagFiberEquiv hBP g₀).symm q).1 := by
  induction q using QuotientGroup.induction_on with | H p =>
  rw [localProductTriv_apply, flagFiberEquiv_symm_mk]; simp

/-- Inverse evaluation of `localProductTriv` on `(g₀ * u * p) B`. -/
@[simp, grind =] theorem localProductTriv_symm_apply_mk {B P U : Subgroup G} (hBP : B ≤ P)
    (hUP : U ⊓ P = ⊥) (g₀ : G) (u : U) (p : P)
    (hmem : flagFiberProj hBP ((g₀ * (u : G) * (p : G) : G) : G ⧸ B) ∈
      bigCellChartRange U P g₀) :
    (localProductTriv hBP hUP g₀).symm
      ⟨((g₀ * (u : G) * (p : G) : G) : G ⧸ B), hmem⟩ = (u, (p : P ⧸ B.subgroupOf P)) := by
  apply (localProductTriv hBP hUP g₀).injective; rw [Equiv.apply_symm_apply]
  exact Subtype.ext (localProductTriv_apply hBP hUP g₀ u p).symm
end BigCellChart

/-! ### 2. Relative Position on Parabolic Coset Spaces -/

section RelativePosition
variable {G : Type*} [Group G]

/-- **Relative position** of `x₁ : G ⧸ P₁` and `x₂ : G ⧸ P₂` with respect to `w : G`: there exist
coset representatives `g₁, g₂ ∈ G` such that `g₁⁻¹ * g₂ ∈ P₁ w P₂`. -/
def InRelativePosition (P₁ P₂ : Subgroup G) (w : G) (x₁ : G ⧸ P₁) (x₂ : G ⧸ P₂) : Prop :=
  ∃ g₁ g₂ : G, (g₁ : G ⧸ P₁) = x₁ ∧ (g₂ : G ⧸ P₂) = x₂ ∧
    g₁⁻¹ * g₂ ∈ DoubleCoset.doubleCoset w P₁ P₂

/-- Unfolding formula for `InRelativePosition`. -/
theorem inRelativePosition_def (P₁ P₂ : Subgroup G) (w : G) (x₁ : G ⧸ P₁) (x₂ : G ⧸ P₂) :
    InRelativePosition P₁ P₂ w x₁ x₂ =
      (∃ g₁ g₂ : G, (g₁ : G ⧸ P₁) = x₁ ∧ (g₂ : G ⧸ P₂) = x₂ ∧
        g₁⁻¹ * g₂ ∈ DoubleCoset.doubleCoset w P₁ P₂) := by rfl

/-- Representative-independence of `InRelativePosition`. -/
@[simp, grind =] theorem inRelativePosition_mk_iff (P₁ P₂ : Subgroup G) (w g₁ g₂ : G) :
    InRelativePosition P₁ P₂ w (g₁ : G ⧸ P₁) (g₂ : G ⧸ P₂) ↔
      g₁⁻¹ * g₂ ∈ DoubleCoset.doubleCoset w P₁ P₂ := by
  refine ⟨?_, fun h ↦ ⟨g₁, g₂, rfl, rfl, h⟩⟩
  rintro ⟨h₁, h₂, hh₁, hh₂, hmem⟩
  obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  have hp₁ : h₁⁻¹ * g₁ ∈ P₁ := QuotientGroup.eq.mp hh₁
  have hp₂ : h₂⁻¹ * g₂ ∈ P₂ := QuotientGroup.eq.mp hh₂
  refine DoubleCoset.mem_doubleCoset.mpr
    ⟨(h₁⁻¹ * g₁)⁻¹ * a, P₁.mul_mem (P₁.inv_mem hp₁) ha,
      b * (h₂⁻¹ * g₂), P₂.mul_mem hb hp₂, ?_⟩
  calc g₁⁻¹ * g₂ = g₁⁻¹ * h₁ * (h₁⁻¹ * h₂) * (h₂⁻¹ * g₂) := by group
    _ = g₁⁻¹ * h₁ * (a * w * b) * (h₂⁻¹ * g₂) := by rw [hab]
    _ = (h₁⁻¹ * g₁)⁻¹ * a * w * (b * (h₂⁻¹ * g₂)) := by group

/-- Diagonal `G`-invariance of `InRelativePosition`. -/
@[simp, grind =] theorem inRelativePosition_left_smul (P₁ P₂ : Subgroup G) (w g : G)
    (x₁ : G ⧸ P₁) (x₂ : G ⧸ P₂) :
    InRelativePosition P₁ P₂ w (g • x₁) (g • x₂) ↔ InRelativePosition P₁ P₂ w x₁ x₂ := by
  induction x₁ using QuotientGroup.induction_on with | H g₁ =>
  induction x₂ using QuotientGroup.induction_on with | H g₂ =>
  change InRelativePosition P₁ P₂ w ((g * g₁ : G) : G ⧸ P₁) ((g * g₂ : G) : G ⧸ P₂) ↔ _
  rw [inRelativePosition_mk_iff, inRelativePosition_mk_iff]
  have hcalc : (g * g₁)⁻¹ * (g * g₂) = g₁⁻¹ * g₂ := by group
  rw [hcalc]

/-- `InRelativePosition P₁ P₂ w x₁ x₂` depends only on the double coset `P₁ w P₂`. -/
theorem inRelativePosition_doubleCoset_iff {P₁ P₂ : Subgroup G} {w w' : G}
    (hw : w' ∈ DoubleCoset.doubleCoset w P₁ P₂) (x₁ : G ⧸ P₁) (x₂ : G ⧸ P₂) :
    InRelativePosition P₁ P₂ w' x₁ x₂ ↔ InRelativePosition P₁ P₂ w x₁ x₂ := by
  simp only [inRelativePosition_def, DoubleCoset.doubleCoset_eq_of_mem hw]

/-- Reflexivity of `InRelativePosition` at `w = 1`. -/
theorem inRelativePosition_refl (P : Subgroup G) (x : G ⧸ P) :
    InRelativePosition P P 1 x x := by
  induction x using QuotientGroup.induction_on with | H g =>
  rw [inRelativePosition_mk_iff, inv_mul_cancel]; exact DoubleCoset.mem_doubleCoset_self P P 1

/-- For a single subgroup `P`, relative position `1` characterizes equality of cosets. -/
theorem inRelativePosition_one_iff (P : Subgroup G) (x₁ x₂ : G ⧸ P) :
    InRelativePosition P P 1 x₁ x₂ ↔ x₁ = x₂ := by
  induction x₁ using QuotientGroup.induction_on with | H g₁ =>
  induction x₂ using QuotientGroup.induction_on with | H g₂ =>
  rw [inRelativePosition_mk_iff, QuotientGroup.eq, DoubleCoset.mem_doubleCoset]
  refine ⟨fun ⟨a, ha, b, hb, hEq⟩ ↦ ?_, fun h ↦ ⟨g₁⁻¹ * g₂, h, 1, P.one_mem, by simp⟩⟩
  rw [hEq, mul_one]; exact P.mul_mem ha hb

/-- Symmetry of `InRelativePosition`: swapping `(x₁, x₂)` inverts `w` and swaps `(P₁, P₂)`. -/
theorem inRelativePosition_symm {P₁ P₂ : Subgroup G} {w : G} {x₁ : G ⧸ P₁} {x₂ : G ⧸ P₂} :
    InRelativePosition P₁ P₂ w x₁ x₂ ↔ InRelativePosition P₂ P₁ w⁻¹ x₂ x₁ := by
  induction x₁ using QuotientGroup.induction_on with | H g₁ =>
  induction x₂ using QuotientGroup.induction_on with | H g₂ =>
  rw [inRelativePosition_mk_iff, inRelativePosition_mk_iff,
    DoubleCoset.mem_doubleCoset, DoubleCoset.mem_doubleCoset]
  refine ⟨fun ⟨a, ha, b, hb, hEq⟩ ↦ ⟨b⁻¹, P₂.inv_mem hb, a⁻¹, P₁.inv_mem ha, ?_⟩,
    fun ⟨b, hb, a, ha, hEq⟩ ↦ ⟨a⁻¹, P₁.inv_mem ha, b⁻¹, P₂.inv_mem hb, ?_⟩⟩
  · calc g₂⁻¹ * g₁ = (g₁⁻¹ * g₂)⁻¹ := by group
      _ = (a * w * b)⁻¹ := by rw [hEq]
      _ = b⁻¹ * w⁻¹ * a⁻¹ := by group
  · calc g₁⁻¹ * g₂ = (g₂⁻¹ * g₁)⁻¹ := by group
      _ = (b * w⁻¹ * a)⁻¹ := by rw [hEq]
      _ = a⁻¹ * w * b⁻¹ := by group

/-- The canonical **relative-position double-coset map** `(G ⧸ P₁) → (G ⧸ P₂) → P₁ \ G / P₂`,
sending `(g₁ P₁, g₂ P₂)` to `P₁ (g₁⁻¹ * g₂) P₂`. -/
def relativePosition (P₁ P₂ : Subgroup G) :
    G ⧸ P₁ → G ⧸ P₂ → DoubleCoset.Quotient (P₁ : Set G) P₂ :=
  fun x₁ x₂ ↦ Quotient.liftOn₂' x₁ x₂ (fun g₁ g₂ : G ↦ DoubleCoset.mk P₁ P₂ (g₁⁻¹ * g₂))
    fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ DoubleCoset.eq.mpr
      ⟨(a₁⁻¹ * b₁)⁻¹, P₁.inv_mem (QuotientGroup.leftRel_apply.mp h₁),
        a₂⁻¹ * b₂, QuotientGroup.leftRel_apply.mp h₂, by group⟩

/-- Explicit quotient-lift formula for `relativePosition`. -/
theorem relativePosition_def (P₁ P₂ : Subgroup G) (x₁ : G ⧸ P₁) (x₂ : G ⧸ P₂) :
    relativePosition P₁ P₂ x₁ x₂ =
      Quotient.liftOn₂' x₁ x₂ (fun g₁ g₂ : G ↦ DoubleCoset.mk P₁ P₂ (g₁⁻¹ * g₂))
        fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ DoubleCoset.eq.mpr
          ⟨(a₁⁻¹ * b₁)⁻¹, P₁.inv_mem (QuotientGroup.leftRel_apply.mp h₁),
            a₂⁻¹ * b₂, QuotientGroup.leftRel_apply.mp h₂, by group⟩ := by rfl

/-- Evaluation of `relativePosition` on cosets `g₁ P₁` and `g₂ P₂`. -/
@[simp, grind =] theorem relativePosition_mk (P₁ P₂ : Subgroup G) (g₁ g₂ : G) :
    relativePosition P₁ P₂ (g₁ : G ⧸ P₁) (g₂ : G ⧸ P₂) = DoubleCoset.mk P₁ P₂ (g₁⁻¹ * g₂) := by rfl

/-- `InRelativePosition P₁ P₂ w x₁ x₂` holds iff `relativePosition P₁ P₂ x₁ x₂ = P₁ w P₂`. -/
theorem inRelativePosition_iff_relativePosition_eq (P₁ P₂ : Subgroup G) (w : G)
    (x₁ : G ⧸ P₁) (x₂ : G ⧸ P₂) :
    InRelativePosition P₁ P₂ w x₁ x₂ ↔
      relativePosition P₁ P₂ x₁ x₂ = DoubleCoset.mk P₁ P₂ w := by
  induction x₁ using QuotientGroup.induction_on with | H g₁ =>
  induction x₂ using QuotientGroup.induction_on with | H g₂ =>
  rw [inRelativePosition_mk_iff, relativePosition_mk, eq_comm, DoubleCoset.eq,
    DoubleCoset.mem_doubleCoset]
  simp only [SetLike.mem_coe]

/-- Diagonal `G`-invariance of `relativePosition`. -/
@[simp, grind =] theorem relativePosition_left_smul (P₁ P₂ : Subgroup G) (g : G)
    (x₁ : G ⧸ P₁) (x₂ : G ⧸ P₂) :
    relativePosition P₁ P₂ (g • x₁) (g • x₂) = relativePosition P₁ P₂ x₁ x₂ := by
  induction x₁ using QuotientGroup.induction_on with | H g₁ =>
  induction x₂ using QuotientGroup.induction_on with | H g₂ =>
  change DoubleCoset.mk P₁ P₂ ((g * g₁)⁻¹ * (g * g₂)) = DoubleCoset.mk P₁ P₂ (g₁⁻¹ * g₂)
  congr 1; group

/-- The relative position of a coset with itself is the identity double coset. -/
@[simp, grind =] theorem relativePosition_self (P : Subgroup G) (x : G ⧸ P) :
    relativePosition P P x x = DoubleCoset.mk P P 1 :=
  (inRelativePosition_iff_relativePosition_eq P P 1 x x).mp (inRelativePosition_refl P x)

/-- **Existence and uniqueness of relative position double coset**: for any `x₁ : G ⧸ P₁` and
`x₂ : G ⧸ P₂`, there exists a unique `c : DoubleCoset.Quotient P₁ P₂` such that every
representative `w` of `c` satisfies `InRelativePosition P₁ P₂ w x₁ x₂`. -/
theorem existsUnique_doubleCoset_inRelativePosition (P₁ P₂ : Subgroup G)
    (x₁ : G ⧸ P₁) (x₂ : G ⧸ P₂) :
    ∃! c : DoubleCoset.Quotient (P₁ : Set G) P₂,
      ∀ w : G, DoubleCoset.mk P₁ P₂ w = c → InRelativePosition P₁ P₂ w x₁ x₂ := by
  refine ⟨relativePosition P₁ P₂ x₁ x₂,
    fun w hw ↦ (inRelativePosition_iff_relativePosition_eq P₁ P₂ w x₁ x₂).mpr hw.symm,
    fun c hc ↦ ?_⟩
  have hout := hc c.out (DoubleCoset.out_eq' c)
  rw [inRelativePosition_iff_relativePosition_eq, DoubleCoset.out_eq'] at hout
  exact hout.symm
end RelativePosition

/-! ### 3. Tits-System and Extended-Tits-System Relative Position Classification -/

section TitsRelativePosition
variable {G : Type*} [Group G]

/-- The **Weyl double-coset relative position** in `W_I \ W / W_J` of two standard parabolic cosets
`x₁ : G ⧸ P_I` and `x₂ : G ⧸ P_J` for `T : TauCeti.TitsSystem G`. -/
noncomputable def titsRelativePosition (T : TauCeti.TitsSystem G) (I J : Set T.simple)
    (x₁ : G ⧸ T.standardParabolic I) (x₂ : G ⧸ T.standardParabolic J) :
    DoubleCoset.Quotient (Subgroup.closure (Subtype.val '' I) : Set T.WeylGroup)
      (Subgroup.closure (Subtype.val '' J)) :=
  (T.parabolicDoubleCosetEquiv I J).symm
    (relativePosition (T.standardParabolic I) (T.standardParabolic J) x₁ x₂)

/-- Unfolding formula for `titsRelativePosition`. -/
theorem titsRelativePosition_def (T : TauCeti.TitsSystem G) (I J : Set T.simple)
    (x₁ : G ⧸ T.standardParabolic I) (x₂ : G ⧸ T.standardParabolic J) :
    titsRelativePosition T I J x₁ x₂ =
      (T.parabolicDoubleCosetEquiv I J).symm
        (relativePosition (T.standardParabolic I) (T.standardParabolic J) x₁ x₂) := by rfl

/-- Diagonal `G`-invariance of `titsRelativePosition`. -/
@[simp, grind =] theorem titsRelativePosition_left_smul (T : TauCeti.TitsSystem G)
    (I J : Set T.simple) (g : G)
    (x₁ : G ⧸ T.standardParabolic I) (x₂ : G ⧸ T.standardParabolic J) :
    titsRelativePosition T I J (g • x₁) (g • x₂) = titsRelativePosition T I J x₁ x₂ := by
  simp [titsRelativePosition]

/-- Relative position with respect to `g ∈ T.bruhatCell w` on standard parabolic quotients is
characterized by equality of `titsRelativePosition` with `W_I w W_J`. -/
theorem inRelativePosition_standardParabolic_iff (T : TauCeti.TitsSystem G) (I J : Set T.simple)
    {w : T.WeylGroup} {g : G} (hg : g ∈ T.bruhatCell w)
    (x₁ : G ⧸ T.standardParabolic I) (x₂ : G ⧸ T.standardParabolic J) :
    InRelativePosition (T.standardParabolic I) (T.standardParabolic J) g x₁ x₂ ↔
      titsRelativePosition T I J x₁ x₂ =
        DoubleCoset.mk (Subgroup.closure (Subtype.val '' I))
          (Subgroup.closure (Subtype.val '' J)) w := by
  rw [inRelativePosition_iff_relativePosition_eq, ← T.parabolicDoubleCosetEquiv_apply_mk I J hg,
    titsRelativePosition_def, Equiv.symm_apply_eq]

/-- For `g₁⁻¹ * g₂ ∈ T.bruhatCell v` and `n ∈ T.bruhatCell w`, parabolic relative position holds
iff `v ∈ W_I w W_J`. -/
theorem inRelativePosition_standardParabolic_mk_bruhatCell_iff (T : TauCeti.TitsSystem G)
    (I J : Set T.simple) {w v : T.WeylGroup} {n g₁ g₂ : G}
    (hn : n ∈ T.bruhatCell w) (hg : g₁⁻¹ * g₂ ∈ T.bruhatCell v) :
    InRelativePosition (T.standardParabolic I) (T.standardParabolic J) n
        (g₁ : G ⧸ T.standardParabolic I) (g₂ : G ⧸ T.standardParabolic J) ↔
      v ∈ DoubleCoset.doubleCoset w
        (Subgroup.closure (Subtype.val '' I)) (Subgroup.closure (Subtype.val '' J)) := by
  rw [inRelativePosition_mk_iff]
  exact T.mem_doubleCoset_standardParabolic_iff_of_mem_bruhatCell I J hn hg

/-- **Tits-system relative position classification**: every pair `(x₁, x₂)` of standard parabolic
cosets has a unique Weyl double coset `c ∈ W_I \ W / W_J` such that every Bruhat representative
`g ∈ T.bruhatCell w` of `c` satisfies `InRelativePosition (T.standardParabolic I)
(T.standardParabolic J) g x₁ x₂`. -/
theorem existsUnique_weylDoubleCoset_inRelativePosition (T : TauCeti.TitsSystem G)
    (I J : Set T.simple) (x₁ : G ⧸ T.standardParabolic I) (x₂ : G ⧸ T.standardParabolic J) :
    ∃! c : DoubleCoset.Quotient (Subgroup.closure (Subtype.val '' I) : Set T.WeylGroup)
        (Subgroup.closure (Subtype.val '' J)),
      ∀ (w : T.WeylGroup) (g : G), g ∈ T.bruhatCell w →
        DoubleCoset.mk (Subgroup.closure (Subtype.val '' I))
          (Subgroup.closure (Subtype.val '' J)) w = c →
        InRelativePosition (T.standardParabolic I) (T.standardParabolic J) g x₁ x₂ := by
  refine ⟨titsRelativePosition T I J x₁ x₂,
    fun w g hg hw ↦ (inRelativePosition_standardParabolic_iff T I J hg x₁ x₂).mpr hw.symm,
    fun c hc ↦ ?_⟩
  obtain ⟨n, _, hn⟩ := T.exists_mem_bruhatCell c.out
  have hrel := hc c.out n hn (DoubleCoset.out_eq' c)
  rw [inRelativePosition_standardParabolic_iff T I J hn, DoubleCoset.out_eq'] at hrel
  exact hrel.symm

/-- Compatibility of `T.kottwitzDoubleCosetProj` with `relativePosition` and `T.kottwitzProj`. -/
@[simp, grind =] theorem kottwitzDoubleCosetProj_relativePosition {G₀ : Subgroup G} [G₀.Normal]
    (T : TauCeti.TitsSystem G₀) (I J : Set T.simple)
    (x₁ : G ⧸ T.ambientParabolic I) (x₂ : G ⧸ T.ambientParabolic J) :
    T.kottwitzDoubleCosetProj I J
        (relativePosition (T.ambientParabolic I) (T.ambientParabolic J) x₁ x₂) =
      (T.kottwitzProj I x₁)⁻¹ * T.kottwitzProj J x₂ := by
  induction x₁ using QuotientGroup.induction_on with | H g₁ =>
  induction x₂ using QuotientGroup.induction_on with | H g₂ =>
  rw [relativePosition_mk, T.kottwitzDoubleCosetProj_mk, T.kottwitzProj_mk, T.kottwitzProj_mk,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv]

/-- If `(x₁, x₂)` lies in relative position `(g₀ : G) * ω` with `g₀ : G₀`, then its relative
Kottwitz component equals `ω G₀`. -/
theorem inRelativePosition_ambientParabolic_kottwitz_eq {G₀ : Subgroup G} [G₀.Normal]
    (T : TauCeti.TitsSystem G₀) (I J : Set T.simple) {ω : G} {g₀ : G₀}
    {x₁ : G ⧸ T.ambientParabolic I} {x₂ : G ⧸ T.ambientParabolic J}
    (h : InRelativePosition (T.ambientParabolic I) (T.ambientParabolic J) ((g₀ : G) * ω) x₁ x₂) :
    (T.kottwitzProj I x₁)⁻¹ * T.kottwitzProj J x₂ = (ω : G ⧸ G₀) := by
  rw [← kottwitzDoubleCosetProj_relativePosition T I J x₁ x₂,
    (inRelativePosition_iff_relativePosition_eq _ _ _ x₁ x₂).mp h,
    T.kottwitzDoubleCosetProj_mk, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff (g₀ : G)).mpr g₀.2, one_mul]

/-- The **extended Weyl double-coset relative position** in `W_I \ W_0 / W_J` for `(x₁, x₂)` in
the `ω`-Kottwitz component when `G₀ ◁ G` and `ω` normalizes `T.ambientParabolic J`. -/
noncomputable def extendedTitsRelativePosition {G₀ : Subgroup G} [G₀.Normal]
    (T : TauCeti.TitsSystem G₀) (I J : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic J : Set G))
    (x₁ : G ⧸ T.ambientParabolic I) (x₂ : G ⧸ T.ambientParabolic J)
    (hκ : (T.kottwitzProj I x₁)⁻¹ * T.kottwitzProj J x₂ = (ω : G ⧸ G₀)) :
    DoubleCoset.Quotient (Subgroup.closure (Subtype.val '' I) : Set T.WeylGroup)
      (Subgroup.closure (Subtype.val '' J)) :=
  (T.extendedParabolicDoubleCosetFiberEquiv I J hω).symm
    ⟨relativePosition (T.ambientParabolic I) (T.ambientParabolic J) x₁ x₂, by
      rw [kottwitzDoubleCosetProj_relativePosition, hκ]⟩

/-- Unfolding formula for `extendedTitsRelativePosition`. -/
theorem extendedTitsRelativePosition_def {G₀ : Subgroup G} [G₀.Normal]
    (T : TauCeti.TitsSystem G₀) (I J : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic J : Set G))
    (x₁ : G ⧸ T.ambientParabolic I) (x₂ : G ⧸ T.ambientParabolic J)
    (hκ : (T.kottwitzProj I x₁)⁻¹ * T.kottwitzProj J x₂ = (ω : G ⧸ G₀)) :
    extendedTitsRelativePosition T I J hω x₁ x₂ hκ =
      (T.extendedParabolicDoubleCosetFiberEquiv I J hω).symm
        ⟨relativePosition (T.ambientParabolic I) (T.ambientParabolic J) x₁ x₂, by
          rw [kottwitzDoubleCosetProj_relativePosition, hκ]⟩ := by rfl

/-- Diagonal `G`-invariance of `extendedTitsRelativePosition`. -/
theorem extendedTitsRelativePosition_left_smul {G₀ : Subgroup G} [G₀.Normal]
    (T : TauCeti.TitsSystem G₀) (I J : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic J : Set G))
    (g : G) (x₁ : G ⧸ T.ambientParabolic I) (x₂ : G ⧸ T.ambientParabolic J)
    (hκ : (T.kottwitzProj I x₁)⁻¹ * T.kottwitzProj J x₂ = (ω : G ⧸ G₀))
    (hκ' : (T.kottwitzProj I (g • x₁))⁻¹ * T.kottwitzProj J (g • x₂) = (ω : G ⧸ G₀)) :
    extendedTitsRelativePosition T I J hω (g • x₁) (g • x₂) hκ' =
      extendedTitsRelativePosition T I J hω x₁ x₂ hκ := by
  rw [extendedTitsRelativePosition_def, extendedTitsRelativePosition_def]
  exact congrArg _ (Subtype.ext (relativePosition_left_smul _ _ g x₁ x₂))

/-- Relative position with respect to `(g₀ : G) * ω` (`g₀ ∈ T.bruhatCell w`) in the `ω`-Kottwitz
component holds iff `extendedTitsRelativePosition` equals `W_I w W_J`. -/
theorem inRelativePosition_ambientParabolic_iff {G₀ : Subgroup G} [G₀.Normal]
    (T : TauCeti.TitsSystem G₀) (I J : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic J : Set G))
    {x₁ : G ⧸ T.ambientParabolic I} {x₂ : G ⧸ T.ambientParabolic J}
    (hκ : (T.kottwitzProj I x₁)⁻¹ * T.kottwitzProj J x₂ = (ω : G ⧸ G₀))
    {w : T.WeylGroup} {g₀ : G₀} (hg₀ : g₀ ∈ T.bruhatCell w) :
    InRelativePosition (T.ambientParabolic I) (T.ambientParabolic J) ((g₀ : G) * ω) x₁ x₂ ↔
      extendedTitsRelativePosition T I J hω x₁ x₂ hκ =
        DoubleCoset.mk (Subgroup.closure (Subtype.val '' I))
          (Subgroup.closure (Subtype.val '' J)) w := by
  rw [inRelativePosition_iff_relativePosition_eq, extendedTitsRelativePosition_def,
    Equiv.symm_apply_eq, Subtype.ext_iff,
    T.extendedParabolicDoubleCosetFiberEquiv_apply_mk I J hω hg₀]

/-- **Extended-Tits-system relative position classification in the `ω`-Kottwitz component**:
when `G₀ ◁ G`, `ω` normalizes `T.ambientParabolic J`, and `(κ_I x₁)⁻¹ * κ_J x₂ = ω G₀`, there
exists a unique `c ∈ W_I \ W_0 / W_J` such that every `(g₀ : G) * ω` with `g₀ ∈ T.bruhatCell w`
representing `c` satisfies
`InRelativePosition (T.ambientParabolic I) (T.ambientParabolic J) ((g₀ : G) * ω) x₁ x₂`. -/
theorem existsUnique_extendedWeylDoubleCoset_inRelativePosition {G₀ : Subgroup G} [G₀.Normal]
    (T : TauCeti.TitsSystem G₀) (I J : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic J : Set G))
    {x₁ : G ⧸ T.ambientParabolic I} {x₂ : G ⧸ T.ambientParabolic J}
    (hκ : (T.kottwitzProj I x₁)⁻¹ * T.kottwitzProj J x₂ = (ω : G ⧸ G₀)) :
    ∃! c : DoubleCoset.Quotient (Subgroup.closure (Subtype.val '' I) : Set T.WeylGroup)
        (Subgroup.closure (Subtype.val '' J)),
      ∀ (w : T.WeylGroup) (g₀ : G₀), g₀ ∈ T.bruhatCell w →
        DoubleCoset.mk (Subgroup.closure (Subtype.val '' I))
          (Subgroup.closure (Subtype.val '' J)) w = c →
        InRelativePosition (T.ambientParabolic I) (T.ambientParabolic J)
          ((g₀ : G) * ω) x₁ x₂ := by
  refine ⟨extendedTitsRelativePosition T I J hω x₁ x₂ hκ,
    fun w g₀ hg₀ hw ↦ (inRelativePosition_ambientParabolic_iff T I J hω hκ hg₀).mpr hw.symm,
    fun c hc ↦ ?_⟩
  obtain ⟨n₀, _, hn₀⟩ := T.exists_mem_bruhatCell c.out
  have hrel := hc c.out n₀ hn₀ (DoubleCoset.out_eq' c)
  rw [inRelativePosition_ambientParabolic_iff T I J hω hκ hn₀, DoubleCoset.out_eq'] at hrel
  exact hrel.symm
end TitsRelativePosition

/-! ### 4. Concrete `GL₂(ℚ)` Witnesses and Sharpness Counterexample -/

section Witnesses
open Matrix

/-- The **lower-unitriangular subgroup** `U⁻_m(R) ≤ GL_m(R)`, defined as the image of
`TauCeti.upperUnitriangularGroup m R` under the inverse-transpose automorphism `g ↦ (g⁻¹)ᵀ`. -/
def lowerUnitriangularGroup (m : Type*) [Fintype m] [LinearOrder m] (R : Type*) [CommRing R] :
    Subgroup (GL m R) :=
  (TauCeti.upperUnitriangularGroup m R).map GeneralLinearGroup.inverseTranspose.toMonoidHom

/-- Unfolding formula for `lowerUnitriangularGroup`. -/
theorem lowerUnitriangularGroup_def (m : Type*) [Fintype m] [LinearOrder m]
    (R : Type*) [CommRing R] :
    lowerUnitriangularGroup m R =
      (TauCeti.upperUnitriangularGroup m R).map
        GeneralLinearGroup.inverseTranspose.toMonoidHom := by rfl

/-- `g : GL_m(R)` lies in `lowerUnitriangularGroup m R` iff `gᵀ` is upper unitriangular. -/
@[simp, grind =] theorem mem_lowerUnitriangularGroup_iff {m : Type*} [Fintype m] [LinearOrder m]
    {R : Type*} [CommRing R] (g : GL m R) :
    g ∈ lowerUnitriangularGroup m R ↔ (g : Matrix m m R).transpose.IsUpperUnitriangular := by
  rw [lowerUnitriangularGroup_def, Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hinv := TauCeti.UpperUnitriangularGroup.mem_iff.mp
      ((TauCeti.upperUnitriangularGroup m R).inv_mem hh)
    simpa only [MulEquiv.coe_toMonoidHom, GeneralLinearGroup.coe_inverseTranspose,
      transpose_transpose] using hinv
  · intro hg
    refine ⟨GeneralLinearGroup.inverseTranspose g, ?_, by simp⟩
    have hmem : (GeneralLinearGroup.inverseTranspose g)⁻¹ ∈
        TauCeti.upperUnitriangularGroup m R :=
      TauCeti.UpperUnitriangularGroup.mem_iff.mpr <| by
        rw [← map_inv, GeneralLinearGroup.coe_inverseTranspose, inv_inv]; exact hg
    simpa using (TauCeti.upperUnitriangularGroup m R).inv_mem hmem

/-- **Big-cell disjointness in `GL_m(R)`**: the lower-unitriangular and upper-triangular subgroups
intersect trivially (`U⁻ ⊓ B = ⊥`). -/
theorem lowerUnitriangularGroup_inf_upperTriangularGroup (m : Type*) [Fintype m] [LinearOrder m]
    (R : Type*) [CommRing R] :
    lowerUnitriangularGroup m R ⊓ TauCeti.upperTriangularGroup m R = ⊥ := by
  rw [eq_bot_iff]; intro g hg
  have hL := (mem_lowerUnitriangularGroup_iff g).mp hg.1
  have hU := TauCeti.UpperTriangularGroup.mem_iff.mp hg.2
  rw [Subgroup.mem_bot]; apply Units.ext; ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [Units.val_one, one_apply_ne hij.ne]; exact hL.isUpperTriangular hij
  · simp only [Units.val_one, one_apply_eq]; exact hL.apply_diag i
  · simp only [Units.val_one, one_apply_ne hji.ne']; exact hU hji

/-- Every strictly lower elementary transvection `x_{ij}(c)` (`j < i`) lies in
`lowerUnitriangularGroup m R`. -/
theorem transvectionUnit_mem_lowerUnitriangularGroup {m : Type*} [Fintype m] [LinearOrder m]
    {R : Type*} [CommRing R] {i j : m} (hji : j < i) (c : R) :
    TauCeti.transvectionUnit (ne_of_gt hji) c ∈ lowerUnitriangularGroup m R := by
  rw [mem_lowerUnitriangularGroup_iff, isUpperUnitriangular_def]
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · have hba : b ≠ a := ne_of_lt hab
    change (TauCeti.transvectionUnit (ne_of_gt hji) c : Matrix m m R) b a = 0
    rw [TauCeti.coe_transvectionUnit, transvection, Matrix.add_apply, one_apply_ne hba,
      zero_add, single_apply]
    split_ifs with h
    · exact absurd (h.1 ▸ h.2 ▸ (hab : b < a)) (not_lt.mpr (le_of_lt hji))
    · rfl
  · change (TauCeti.transvectionUnit (ne_of_gt hji) c : Matrix m m R) a a = 1
    rw [TauCeti.coe_transvectionUnit, transvection, Matrix.add_apply, one_apply_eq, single_apply]
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) (ne_of_gt hji)
    · simp

/-- Concrete `GL₂(ℚ)` witness: the translated big-cell chart for the lower-unitriangular subgroup
`U⁻` on `GL₂(ℚ) ⧸ B` is injective at every base point `g₀`. -/
theorem bigCellChart_injective_glTwo_rat (g₀ : GL (Fin 2) ℚ) :
    Function.Injective (bigCellChart (lowerUnitriangularGroup (Fin 2) ℚ)
      (TauCeti.upperTriangularGroup (Fin 2) ℚ) g₀) :=
  bigCellChart_injective (lowerUnitriangularGroup_inf_upperTriangularGroup (Fin 2) ℚ) g₀

/-- Concrete `GL₂(ℚ)` nontriviality witness for `localProductTriv`: with `B = U⁺`, `P` upper
triangular, and `U = U⁻`, `B ≤ P`, `U ⊓ P = ⊥`, both `U` and `P ⧸ (B ∩ P)` are nontrivial, and
the trivialized preimage over every translated big cell is nontrivial. -/
theorem nontrivial_localProductTriv_glTwo_rat (g₀ : GL (Fin 2) ℚ) :
    let B := TauCeti.upperUnitriangularGroup (Fin 2) ℚ
    let P := TauCeti.upperTriangularGroup (Fin 2) ℚ
    let U := lowerUnitriangularGroup (Fin 2) ℚ
    ∃ hBP : B ≤ P, U ⊓ P = ⊥ ∧ Nontrivial U ∧ Nontrivial (P ⧸ B.subgroupOf P) ∧
      Nontrivial {x : GL (Fin 2) ℚ ⧸ B // flagFiberProj hBP x ∈ bigCellChartRange U P g₀} := by
  intro B P U
  have hBP : B ≤ P := fun _ hg ↦
    TauCeti.UpperTriangularGroup.mem_iff.mpr
      (TauCeti.UpperUnitriangularGroup.mem_iff.mp hg).isUpperTriangular
  have hUP : U ⊓ P = ⊥ := lowerUnitriangularGroup_inf_upperTriangularGroup (Fin 2) ℚ
  have hU_nontriv : Nontrivial U := by
    let u₁ : U := ⟨TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : ℚ),
      transvectionUnit_mem_lowerUnitriangularGroup (by decide : (0 : Fin 2) < 1) 1⟩
    refine ⟨⟨1, u₁, fun h ↦ ?_⟩⟩
    have hentry := congrArg (fun x : U ↦ ((x : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 0) h
    simp [u₁, TauCeti.coe_transvectionUnit, transvection] at hentry
  have hF_nontriv : Nontrivial (P ⧸ B.subgroupOf P) := by
    let d : Fin 2 → ℚˣ := fun i ↦ if i = 0 then (-1 : ℚˣ) else 1
    have hdP : TauCeti.diagGL d ∈ P :=
      TauCeti.UpperTriangularGroup.diagonalTorus_le
        (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩)
    refine ⟨⟨((1 : P) : P ⧸ B.subgroupOf P), ((⟨TauCeti.diagGL d, hdP⟩ : P) : P ⧸ B.subgroupOf P),
      fun h ↦ ?_⟩⟩
    have hB : TauCeti.diagGL d ∈ B := by
      have h' := QuotientGroup.eq.mp h; simpa [Subgroup.mem_subgroupOf] using h'
    have h00 := (TauCeti.UpperUnitriangularGroup.mem_iff.mp hB).apply_diag 0
    simp [d] at h00; norm_num at h00
  refine ⟨hBP, hUP, hU_nontriv, hF_nontriv, ?_⟩
  have hprod : Nontrivial (U × (P ⧸ B.subgroupOf P)) :=
    let _ := hU_nontriv; let _ := hF_nontriv; inferInstance
  let _ := hprod
  exact (localProductTriv hBP hUP g₀).symm.nontrivial

/-- Concrete `GL₂(ℚ)` relative-position witness: for `B = TauCeti.upperTriangularGroup (Fin 2) ℚ`
and the swap matrix `s = TauCeti.permutationGL (Equiv.swap 0 1)` (entries `0, 1; 1, 0`), the pairs
`(1 B, 1 B)` and `(1 B, s B)` lie in strictly distinct relative positions `1` and `s`. -/
theorem distinct_relativePosition_glTwo_rat :
    let B := TauCeti.upperTriangularGroup (Fin 2) ℚ
    let s : GL (Fin 2) ℚ := TauCeti.permutationGL (k := ℚ) (Equiv.swap (0 : Fin 2) 1)
    let e₁ : GL (Fin 2) ℚ ⧸ B := ((1 : GL (Fin 2) ℚ) : GL (Fin 2) ℚ ⧸ B)
    let es : GL (Fin 2) ℚ ⧸ B := (s : GL (Fin 2) ℚ ⧸ B)
    ((s : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 ∧ (s : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 1 ∧
      (s : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 1 ∧ (s : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0) ∧
    InRelativePosition B B 1 e₁ e₁ ∧ InRelativePosition B B s e₁ es ∧
    ¬ InRelativePosition B B 1 e₁ es ∧ ¬ InRelativePosition B B s e₁ e₁ ∧
    relativePosition B B e₁ e₁ ≠ relativePosition B B e₁ es := by
  intro B s e₁ es
  have hs_entry : ∀ i j : Fin 2,
      (s : Matrix (Fin 2) (Fin 2) ℚ) i j =
        (1 : Matrix (Fin 2) (Fin 2) ℚ) i (Equiv.swap (0 : Fin 2) 1 j) := fun i j ↦ by
    simpa [s] using TauCeti.coe_mul_permutationGL_apply (k := ℚ)
      (1 : GL (Fin 2) ℚ) (Equiv.swap (0 : Fin 2) 1) i j
  have hs00 : (s : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 := by rw [hs_entry]; decide
  have hs01 : (s : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 1 := by rw [hs_entry]; decide
  have hs10 : (s : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 1 := by rw [hs_entry]; decide
  have hs11 : (s : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 := by rw [hs_entry]; decide
  have hs_not_B : s ∉ B := fun hsB ↦ by
    have hzero : (s : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
      TauCeti.UpperTriangularGroup.mem_iff.mp hsB (by decide : (0 : Fin 2) < 1)
    rw [hs10] at hzero; exact one_ne_zero hzero
  have h1s : InRelativePosition B B s e₁ es := by
    dsimp only [e₁, es]; rw [inRelativePosition_mk_iff, inv_one, one_mul]
    exact DoubleCoset.mem_doubleCoset_self B B s
  have hnot1s : ¬ InRelativePosition B B 1 e₁ es := fun h ↦ by
    rw [inRelativePosition_one_iff] at h
    exact hs_not_B (by simpa [e₁, es, QuotientGroup.eq] using h)
  have hnots1 : ¬ InRelativePosition B B s e₁ e₁ := fun h ↦ by
    obtain ⟨b₁, hb₁, b₂, hb₂, hEq⟩ :=
      DoubleCoset.mem_doubleCoset.mp ((inRelativePosition_mk_iff B B s 1 1).mp h)
    have hs_eq : s = b₁⁻¹ * b₂⁻¹ := by
      have hprod : b₁ * s * b₂ = 1 := by simpa using hEq.symm
      calc s = b₁⁻¹ * (b₁ * s * b₂) * b₂⁻¹ := by group
        _ = b₁⁻¹ * 1 * b₂⁻¹ := by rw [hprod]
        _ = b₁⁻¹ * b₂⁻¹ := by group
    exact hs_not_B (hs_eq ▸ B.mul_mem (B.inv_mem hb₁) (B.inv_mem hb₂))
  have hne : relativePosition B B e₁ e₁ ≠ relativePosition B B e₁ es := fun hEq ↦
    hnot1s ((inRelativePosition_iff_relativePosition_eq B B 1 e₁ es).mpr
      (hEq.symm.trans (relativePosition_self B e₁)))
  exact ⟨⟨hs00, hs01, hs10, hs11⟩, inRelativePosition_refl B e₁, h1s, hnot1s, hnots1, hne⟩

/-- **Sharpness counterexample (general)**: on any nontrivial group `G`, taking `U = P = ⊤`
violates `U ⊓ P = ⊥` and makes `bigCellChart ⊤ ⊤ g₀` non-injective for every `g₀ : G`. -/
theorem not_injective_bigCellChart_top {G : Type*} [Group G] [Nontrivial G] (g₀ : G) :
    (⊤ : Subgroup G) ⊓ ⊤ ≠ ⊥ ∧ ¬ Function.Injective (bigCellChart (⊤ : Subgroup G) ⊤ g₀) := by
  have hne : (⊤ : Subgroup G) ⊓ ⊤ ≠ ⊥ := by
    rw [inf_idem]; intro htop
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top g))
  exact ⟨hne, fun hinj ↦ hne ((bigCellChart_injective_iff ⊤ ⊤ g₀).mp hinj)⟩

/-- **Sharpness counterexample on `Multiplicative (ZMod 2)`**: when `U = P = ⊤`, `U ⊓ P ≠ ⊥` and
`bigCellChart ⊤ ⊤ 1` is not injective. -/
theorem not_injective_bigCellChart_top_zmod_two :
    (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊓ ⊤ ≠ ⊥ ∧
      ¬ Function.Injective (bigCellChart (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊤ 1) :=
  not_injective_bigCellChart_top (G := Multiplicative (ZMod 2)) 1
end Witnesses

end AlgebraicGeometry.Parahoric
