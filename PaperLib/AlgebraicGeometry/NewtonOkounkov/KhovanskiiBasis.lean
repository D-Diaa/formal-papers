module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.LinearValuation.Basic
public import PaperLib.AlgebraicGeometry.NewtonOkounkov.LinearValuation.FlagValuation
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Khovanskii Bases, Subduction, and Graded Semigroup Generation

When `v : AlgebraValuation k A Γ` has leaves of dimension at most one over `k`, Kaveh–Manon's
Khovanskii subduction principle lifts additive generators of `v.semigroup` to `k`-algebra generators
of `A` under `WellFoundedGT v.semigroup`, or on locally finite `ℕ`-graded algebras. On the local
ring `ℚ[X]_{(X)}` equipped with the `X`-adic valuation, `{X}` is a Khovanskii basis that fails to
generate `ℚ[X]_{(X)}` as a `ℚ`-algebra, demonstrating the necessity of well-founded ascent.

## Main declarations

* `AlgebraValuation`: `IsKhovanskiiBasis`, `IsSubalgebraKhovanskiiBasis`,
  `isSubalgebraKhovanskiiBasis_top_iff`, `isSubalgebraKhovanskiiBasis_iff_closure_eq`,
  `isSubalgebraKhovanskiiBasis_image_val_iff`, `isKhovanskiiBasis_iff_forall_exists_mem_closure`,
  `isKhovanskiiBasis_iff_leafMk_ne_zero`, `isKhovanskiiBasis_iff_leaf_span_of_hasOneDimLeaves`,
  `mem_span_closure_of_isKhovanskiiBasis`, `adjoin_eq_top_of_isKhovanskiiBasis`,
  `adjoin_eq_of_isSubalgebraKhovanskiiBasis`, `gradedAlgebraSemigroup`,
  `adjoin_eq_top_of_closure_eq_gradedAlgebraSemigroup`, `fg_gradedAlgebraSemigroup_iff`,
  `finiteType_of_fg_gradedAlgebraSemigroup`.
* `Polynomial`: `LocalX`, `ordX`, `localXValuation`, `hasOneDimLeaves_localXValuation`,
  `semigroup_localXValuation_eq_closure_one`, `isKhovanskiiBasis_singleton_X_localXValuation`,
  `adjoin_singleton_X_ne_top_localX`.
* `MvPolynomial`: `isKhovanskiiBasis_range_X_lexFlagValuation`,
  `isSubalgebraKhovanskiiBasis_range_X_top_lexFlagValuation`,
  `not_isKhovanskiiBasis_empty_lexFlagValuation`,
  `not_isKhovanskiiBasis_singleton_X_zero_lexFlagValuation`,
  `not_isSubalgebraKhovanskiiBasis_singleton_X_zero_top_lexFlagValuation`.
-/

@[expose] public section

namespace AlgebraValuation
section KhovanskiiBasis
variable {k A Γ : Type*} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- `B : Set A` is a Khovanskii basis of `(A, v)` if `{v b | b ∈ B \ {0}}` generates
`v.semigroup`. -/
def IsKhovanskiiBasis (v : AlgebraValuation k A Γ) (B : Set A) : Prop :=
  AddSubmonoid.closure {γ : Γ | ∃ b ∈ B, b ≠ 0 ∧ v b = (γ : WithTop Γ)} = v.semigroup

/-- Definitional unfolding of `v.IsKhovanskiiBasis B`. -/
theorem isKhovanskiiBasis_def (v : AlgebraValuation k A Γ) (B : Set A) : v.IsKhovanskiiBasis B ↔
    AddSubmonoid.closure {γ : Γ | ∃ b ∈ B, b ≠ 0 ∧ v b = (γ : WithTop Γ)} = v.semigroup := by rfl

/-- Characterization of `v.IsKhovanskiiBasis B` via additive closure of nonzero values in `B`. -/
@[grind =] theorem isKhovanskiiBasis_iff (v : AlgebraValuation k A Γ) {B : Set A} :
    v.IsKhovanskiiBasis B ↔
      AddSubmonoid.closure {γ : Γ | ∃ b ∈ B, b ≠ 0 ∧ v b = (γ : WithTop Γ)} = v.semigroup :=
  v.isKhovanskiiBasis_def B

/-- The whole algebra `Set.univ` is always a Khovanskii basis of `(A, v)`. -/
@[simp] theorem isKhovanskiiBasis_univ (v : AlgebraValuation k A Γ) :
    v.IsKhovanskiiBasis Set.univ := (v.isKhovanskiiBasis_iff).mpr <| le_antisymm
  (AddSubmonoid.closure_le.mpr fun _ ⟨b, _, _, hvb⟩ ↦ v.mem_semigroup_iff.mpr ⟨b, hvb⟩)
  fun _ hγ ↦ let ⟨f, hf⟩ := v.mem_semigroup_iff.mp hγ
    AddSubmonoid.subset_closure ⟨f, trivial, v.map_ne_top_iff.mp (hf ▸ WithTop.coe_ne_top), hf⟩

/-- Removing `0` from `B` does not change whether `B` is a Khovanskii basis of `(A, v)`. -/
@[simp] theorem isKhovanskiiBasis_sdiff_singleton_zero (v : AlgebraValuation k A Γ)
    {B : Set A} : v.IsKhovanskiiBasis (B \ {0}) ↔ v.IsKhovanskiiBasis B := by
  simp only [v.isKhovanskiiBasis_iff, Set.mem_sdiff, Set.mem_singleton_iff, and_assoc]
  congr! 4; tauto

/-- Enlarging a Khovanskii basis inside `A` preserves the Khovanskii basis property. -/
theorem IsKhovanskiiBasis.mono {v : AlgebraValuation k A Γ} {B B' : Set A}
    (hBB' : B ⊆ B') (hB : v.IsKhovanskiiBasis B) : v.IsKhovanskiiBasis B' := by
  rw [v.isKhovanskiiBasis_iff] at hB ⊢; exact le_antisymm
    (AddSubmonoid.closure_le.mpr fun _ ⟨b, _, _, hvb⟩ ↦ v.mem_semigroup_iff.mpr ⟨b, hvb⟩)
    (hB ▸ AddSubmonoid.closure_mono fun _ ⟨b, hb, hb0, hvb⟩ ↦ ⟨b, hBB' hb, hb0, hvb⟩)

/-- `γ` lies in the additive closure of `{v b | b ∈ B \ {0}}` iff `γ = v p` for some
`p ∈ Submonoid.closure (B \ {0})`. -/
theorem mem_closure_val_iff_exists_mem_closure (v : AlgebraValuation k A Γ) {B : Set A} {γ : Γ} :
    γ ∈ AddSubmonoid.closure {δ : Γ | ∃ b ∈ B, b ≠ 0 ∧ v b = (δ : WithTop Γ)} ↔
      ∃ p ∈ Submonoid.closure (B \ {0}), v p = (γ : WithTop Γ) := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, hvp⟩ ↦ ?_⟩
  · induction h using AddSubmonoid.closure_induction with
    | mem _ hδ =>
      obtain ⟨b, hbB, hb0, hvb⟩ := hδ; exact ⟨b, Submonoid.subset_closure ⟨hbB, hb0⟩, hvb⟩
    | zero => exact ⟨1, one_mem _, v.map_one⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨p₁, hp₁, hvp₁⟩ := ih₁; obtain ⟨p₂, hp₂, hvp₂⟩ := ih₂
      exact ⟨p₁ * p₂, mul_mem hp₁ hp₂, by rw [v.map_mul, hvp₁, hvp₂, WithTop.coe_add]⟩
  · refine (show ∀ q ∈ Submonoid.closure (B \ {0}), ∀ δ : Γ, v q = (δ : WithTop Γ) →
        δ ∈ AddSubmonoid.closure {δ : Γ | ∃ b ∈ B, b ≠ 0 ∧ v b = (δ : WithTop Γ)} from
      fun q hq ↦ ?_) p hp γ hvp
    induction hq using Submonoid.closure_induction with
    | mem b hb => exact fun _ hvb ↦ AddSubmonoid.subset_closure ⟨b, hb.1, hb.2, hvb⟩
    | one => exact fun _ hv1 ↦ (WithTop.coe_eq_coe.mp (hv1.symm.trans v.map_one)) ▸ zero_mem _
    | mul p₁ p₂ _ _ ih₁ ih₂ =>
      intro δ hv12; have hp0 : p₁ * p₂ ≠ 0 := v.map_ne_top_iff.mp (hv12 ▸ WithTop.coe_ne_top)
      obtain ⟨γ₁, hγ₁⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero (left_ne_zero_of_mul hp0)
      obtain ⟨γ₂, hγ₂⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero (right_ne_zero_of_mul hp0)
      rw [v.toLinearValuation_apply] at hγ₁ hγ₂
      have heq : δ = γ₁ + γ₂ :=
        WithTop.coe_eq_coe.mp (by rw [WithTop.coe_add, ← hγ₁, ← hγ₂, ← v.map_mul, hv12])
      exact heq ▸ add_mem (ih₁ γ₁ hγ₁) (ih₂ γ₂ hγ₂)

/-- Multiplicative-monoid characterization: `v.IsKhovanskiiBasis B` holds iff every nonzero `f : A`
has the same valuation as some product in `Submonoid.closure (B \ {0})`. -/
theorem isKhovanskiiBasis_iff_forall_exists_mem_closure (v : AlgebraValuation k A Γ) {B : Set A} :
    v.IsKhovanskiiBasis B ↔ ∀ f : A, f ≠ 0 → ∃ p ∈ Submonoid.closure (B \ {0}), v p = v f := by
  rw [v.isKhovanskiiBasis_iff]; refine ⟨fun h f hf ↦ ?_, fun h ↦ le_antisymm
    (AddSubmonoid.closure_le.mpr fun _ ⟨b, _, _, hvb⟩ ↦ v.mem_semigroup_iff.mpr ⟨b, hvb⟩)
    fun _ hγ ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero hf
    rw [v.toLinearValuation_apply] at hγ; exact (v.mem_closure_val_iff_exists_mem_closure.mp
      (h ▸ v.mem_semigroup_iff.mpr ⟨f, hγ⟩)).imp fun _ hp ↦ ⟨hp.1, hp.2.trans hγ.symm⟩
  · obtain ⟨f, hf⟩ := v.mem_semigroup_iff.mp hγ
    obtain ⟨p, hp, hvp⟩ := h f (v.map_ne_top_iff.mp (hf ▸ WithTop.coe_ne_top))
    exact v.mem_closure_val_iff_exists_mem_closure.mpr ⟨p, hp, hvp.trans hf⟩

/-- Leaf-hitting characterization: `v.IsKhovanskiiBasis B` holds iff for every `γ ∈ v.semigroup`,
some `p ∈ Submonoid.closure (B \ {0})` has nonzero residue in `v.leaf γ`. -/
theorem isKhovanskiiBasis_iff_leafMk_ne_zero (v : AlgebraValuation k A Γ) {B : Set A} :
    v.IsKhovanskiiBasis B ↔ ∀ γ ∈ v.semigroup, ∃ p ∈ Submonoid.closure (B \ {0}),
      ∃ hp : p ∈ v.filtration γ, v.leafMk γ ⟨p, hp⟩ ≠ 0 := by
  rw [v.isKhovanskiiBasis_iff]; refine ⟨fun h γ hγ ↦ ?_, fun h ↦ le_antisymm
    (AddSubmonoid.closure_le.mpr fun _ ⟨b, _, _, hvb⟩ ↦ v.mem_semigroup_iff.mpr ⟨b, hvb⟩)
    fun γ hγ ↦ ?_⟩
  · obtain ⟨p, hp, hvp⟩ := v.mem_closure_val_iff_exists_mem_closure.mp (h ▸ hγ); exact ⟨p, hp,
      v.toLinearValuation.mem_filtration_iff.mpr (by rw [v.toLinearValuation_apply, hvp]),
      v.toLinearValuation.leafMk_ne_zero_iff.mpr (by rwa [v.toLinearValuation_apply])⟩
  · obtain ⟨p, hp, hp_filt, hne⟩ := h γ hγ
    exact v.mem_closure_val_iff_exists_mem_closure.mpr ⟨p, hp, by
      simpa [v.toLinearValuation_apply] using
        v.toLinearValuation.leafMk_ne_zero_iff (x := ⟨p, hp_filt⟩).mp hne⟩

/-- Under `v.HasOneDimLeaves`, `v.IsKhovanskiiBasis B` holds iff for every `γ ∈ v.semigroup`, some
product in `Submonoid.closure (B \ {0})` spans `v.leaf γ`. -/
theorem isKhovanskiiBasis_iff_leaf_span_of_hasOneDimLeaves (v : AlgebraValuation k A Γ)
    (hv : v.HasOneDimLeaves) {B : Set A} :
    v.IsKhovanskiiBasis B ↔ ∀ γ ∈ v.semigroup, ∃ p ∈ Submonoid.closure (B \ {0}),
      ∃ hp : p ∈ v.filtration γ, ∀ w : v.leaf γ, ∃ c : k, w = c • v.leafMk γ ⟨p, hp⟩ := by
  rw [v.isKhovanskiiBasis_iff_leafMk_ne_zero]; refine ⟨fun h γ hγ ↦ ?_, fun h γ hγ ↦ ?_⟩
  · obtain ⟨p, hp, hp_filt, hne⟩ := h γ hγ
    exact ⟨p, hp, hp_filt, fun w ↦ (v.toLinearValuation.hasOneDimLeaves_iff.mp hv) γ hne (w := w)⟩
  · obtain ⟨p, hp, hp_filt, hspan⟩ := h γ hγ; obtain ⟨f, hf⟩ := v.mem_semigroup_iff.mp hγ
    let wf : v.leaf γ := v.leafMk γ
      ⟨f, v.toLinearValuation.mem_filtration_iff.mpr (by rw [v.toLinearValuation_apply, hf])⟩
    have hwf_ne : wf ≠ 0 :=
      v.toLinearValuation.leafMk_ne_zero_iff.mpr (by rwa [v.toLinearValuation_apply])
    obtain ⟨c, hcw⟩ := hspan wf
    exact ⟨p, hp, hp_filt, fun h0 ↦ hwf_ne (by rw [hcw, h0, smul_zero])⟩

/-- `B : Set A` is a subalgebra Khovanskii basis of `S : Subalgebra k A` for `v` if `B ⊆ S` and
`Subtype.val ⁻¹' B` is a Khovanskii basis of `(S, v.restrictSubalgebra S)`. -/
def IsSubalgebraKhovanskiiBasis (v : AlgebraValuation k A Γ) (B : Set A)
    (S : Subalgebra k A) : Prop :=
  B ⊆ S ∧ (v.restrictSubalgebra S).IsKhovanskiiBasis (Subtype.val ⁻¹' B)

/-- Definitional unfolding of `v.IsSubalgebraKhovanskiiBasis B S`. -/
theorem isSubalgebraKhovanskiiBasis_def (v : AlgebraValuation k A Γ) (B : Set A)
    (S : Subalgebra k A) : v.IsSubalgebraKhovanskiiBasis B S ↔
      B ⊆ S ∧ (v.restrictSubalgebra S).IsKhovanskiiBasis (Subtype.val ⁻¹' B) := by rfl

/-- Characterization of `v.IsSubalgebraKhovanskiiBasis B S` via `B ⊆ S` and restriction to `S`. -/
@[grind =] theorem isSubalgebraKhovanskiiBasis_iff (v : AlgebraValuation k A Γ) {B : Set A}
    {S : Subalgebra k A} : v.IsSubalgebraKhovanskiiBasis B S ↔
      B ⊆ S ∧ (v.restrictSubalgebra S).IsKhovanskiiBasis (Subtype.val ⁻¹' B) :=
  v.isSubalgebraKhovanskiiBasis_def B S

/-- Explicit additive-closure characterization of `v.IsSubalgebraKhovanskiiBasis B S` inside `Γ`. -/
theorem isSubalgebraKhovanskiiBasis_iff_closure_eq (v : AlgebraValuation k A Γ) {B : Set A}
    {S : Subalgebra k A} : v.IsSubalgebraKhovanskiiBasis B S ↔
      B ⊆ S ∧ AddSubmonoid.closure {γ : Γ | ∃ b ∈ B, b ≠ 0 ∧ v b = (γ : WithTop Γ)} =
        (v.restrictSubalgebra S).semigroup := by
  rw [v.isSubalgebraKhovanskiiBasis_iff, (v.restrictSubalgebra S).isKhovanskiiBasis_iff]
  refine and_congr_right fun hBS ↦ ?_; rw [show {γ : Γ | ∃ b : S, b ∈ Subtype.val ⁻¹' B ∧ b ≠ 0 ∧
        v.restrictSubalgebra S b = (γ : WithTop Γ)} =
      {γ : Γ | ∃ b ∈ B, b ≠ 0 ∧ v b = (γ : WithTop Γ)} from
    Set.ext fun _ ↦ ⟨fun ⟨b, hbB, hb0, hvb⟩ ↦ ⟨b.1, hbB, fun h0 ↦ hb0 (Subtype.ext h0), hvb⟩,
      fun ⟨b, hbB, hb0, hvb⟩ ↦ ⟨⟨b, hBS hbB⟩, hbB, fun h0 ↦ hb0 (congrArg Subtype.val h0), hvb⟩⟩]

/-- A subalgebra Khovanskii basis of `⊤` is equivalent to a Khovanskii basis of `(A, v)`. -/
@[simp, grind =] theorem isSubalgebraKhovanskiiBasis_top_iff (v : AlgebraValuation k A Γ)
    {B : Set A} : v.IsSubalgebraKhovanskiiBasis B ⊤ ↔ v.IsKhovanskiiBasis B := by
  rw [v.isSubalgebraKhovanskiiBasis_iff_closure_eq, v.isKhovanskiiBasis_iff,
    and_iff_right (show B ⊆ (⊤ : Subalgebra k A) from fun _ _ ↦ Algebra.mem_top),
    show (v.restrictSubalgebra ⊤).semigroup = v.semigroup by
      ext γ; simp [AlgebraValuation.mem_semigroup_iff]]

/-- `B₀ : Set S` is a Khovanskii basis of `(S, v.restrictSubalgebra S)` iff `Subtype.val '' B₀` is
a subalgebra Khovanskii basis of `S` for `v`. -/
theorem isSubalgebraKhovanskiiBasis_image_val_iff (v : AlgebraValuation k A Γ)
    {S : Subalgebra k A} {B₀ : Set S} : v.IsSubalgebraKhovanskiiBasis (Subtype.val '' B₀) S ↔
      (v.restrictSubalgebra S).IsKhovanskiiBasis B₀ := by
  rw [v.isSubalgebraKhovanskiiBasis_iff, Set.preimage_image_eq B₀ Subtype.val_injective]
  exact and_iff_right (by rintro _ ⟨b, _, rfl⟩; exact b.2)

/-- **Well-founded Khovanskii subduction.** Under `v.HasOneDimLeaves` and `WellFoundedGT` on
`v.semigroup`, any Khovanskii basis `B` spans `A` via
`{p ∈ Submonoid.closure (B \ {0}) | v f ≤ v p}`. -/
theorem mem_span_closure_of_isKhovanskiiBasis (v : AlgebraValuation k A Γ)
    (hv : v.HasOneDimLeaves) {B : Set A} (hB : v.IsKhovanskiiBasis B)
    (hwf : WellFoundedGT v.semigroup) (f : A) :
    f ∈ Submodule.span k {p : A | p ∈ Submonoid.closure (B \ {0}) ∧ v f ≤ v p} := by
  by_cases hf0 : f = 0; · subst hf0; exact zero_mem _
  obtain ⟨γ, hγ⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero hf0
  rw [v.toLinearValuation_apply] at hγ
  have hwf' : WellFounded (fun x y : v.semigroup ↦ x > y) := hwf
  suffices ∀ (s : v.semigroup) (g : A), v g = (s.1 : WithTop Γ) →
      g ∈ Submodule.span k {p : A | p ∈ Submonoid.closure (B \ {0}) ∧ v g ≤ v p} from
    this ⟨γ, v.mem_semigroup_iff.mpr ⟨f, hγ⟩⟩ f hγ
  intro s; induction s using hwf'.induction with
  | h s ih =>
    intro g hvg; let M := Submodule.span k {p : A | p ∈ Submonoid.closure (B \ {0}) ∧ v g ≤ v p}
    change g ∈ M
    obtain ⟨p₀, hp₀, hvp₀⟩ := (v.isKhovanskiiBasis_iff_forall_exists_mem_closure.mp hB) g
      (v.map_ne_top_iff.mp (hvg ▸ WithTop.coe_ne_top))
    obtain ⟨c, hc⟩ := hv.exists_lt_map_sub_smul (x := g) (y := p₀)
      (by rw [v.toLinearValuation_apply, hvg]) (by rw [v.toLinearValuation_apply, hvp₀, hvg])
    rw [v.toLinearValuation_apply] at hc
    have hp₀_span : p₀ ∈ M := Submodule.subset_span ⟨hp₀, hvp₀.symm.le⟩
    by_cases hrem : g - c • p₀ = 0
    · rw [sub_eq_zero.mp hrem]; exact Submodule.smul_mem M c hp₀_span
    · obtain ⟨δ, hδ⟩ := v.toLinearValuation.exists_coe_eq_of_ne_zero hrem
      rw [v.toLinearValuation_apply] at hδ
      have hδ_mem : δ ∈ v.semigroup := v.mem_semigroup_iff.mpr ⟨g - c • p₀, hδ⟩
      have hlt : (⟨δ, hδ_mem⟩ : v.semigroup) > s := by
        change s.1 < δ; rw [hδ] at hc; exact WithTop.coe_lt_coe.mp hc
      have hmono : Submodule.span k
          {p : A | p ∈ Submonoid.closure (B \ {0}) ∧ v (g - c • p₀) ≤ v p} ≤ M :=
        Submodule.span_mono fun _ hp ↦ ⟨hp.1, (hvg ▸ hc.le).trans hp.2⟩
      rw [← add_sub_cancel (c • p₀) g]; exact add_mem (Submodule.smul_mem M c hp₀_span)
        (hmono (ih ⟨δ, hδ_mem⟩ hlt (g - c • p₀) hδ))

/-- Under `v.HasOneDimLeaves` and `WellFoundedGT v.semigroup`, any Khovanskii basis `B` of `(A, v)`
generates `A` as a `k`-algebra (`Algebra.adjoin k B = ⊤`). -/
theorem adjoin_eq_top_of_isKhovanskiiBasis (v : AlgebraValuation k A Γ)
    (hv : v.HasOneDimLeaves) {B : Set A} (hB : v.IsKhovanskiiBasis B)
    (hwf : WellFoundedGT v.semigroup) : Algebra.adjoin k B = ⊤ := by
  refine eq_top_iff.mpr fun f _ ↦ ?_
  have hcl : Submonoid.closure (B \ {0}) ≤ (Algebra.adjoin k B).toSubmonoid :=
    Submonoid.closure_le.mpr (Set.sdiff_subset.trans Algebra.subset_adjoin)
  have hspan : Submodule.span k {p : A | p ∈ Submonoid.closure (B \ {0}) ∧ v f ≤ v p} ≤
      (Algebra.adjoin k B).toSubmodule := Submodule.span_le.mpr fun _ hp ↦ hcl hp.1
  exact hspan (v.mem_span_closure_of_isKhovanskiiBasis hv hB hwf f)

/-- Subalgebra Khovanskii subduction: under `(v.restrictSubalgebra S).HasOneDimLeaves` and
`WellFoundedGT`, any subalgebra Khovanskii basis `B` of `S` satisfies `Algebra.adjoin k B = S`. -/
theorem adjoin_eq_of_isSubalgebraKhovanskiiBasis (v : AlgebraValuation k A Γ)
    {S : Subalgebra k A} (hv : (v.restrictSubalgebra S).HasOneDimLeaves) {B : Set A}
    (hB : v.IsSubalgebraKhovanskiiBasis B S)
    (hwf : WellFoundedGT (v.restrictSubalgebra S).semigroup) : Algebra.adjoin k B = S := by
  obtain ⟨hBS, hB₀⟩ := v.isSubalgebraKhovanskiiBasis_iff.mp hB
  refine le_antisymm (Algebra.adjoin_le hBS) fun f hf ↦ ?_
  have htop := (v.restrictSubalgebra S).adjoin_eq_top_of_isKhovanskiiBasis hv hB₀ hwf
  have hmap : f ∈ (Algebra.adjoin k (Subtype.val ⁻¹' B)).map S.val :=
    ⟨⟨f, hf⟩, htop ▸ Algebra.mem_top, rfl⟩
  rw [S.val.map_adjoin] at hmap
  exact Algebra.adjoin_mono (Set.image_preimage_subset Subtype.val B) hmap

/-- The degree-augmented valuation semigroup `Γ_v(A) = {(γ, n) | ∃ f ∈ 𝒜 n, v f = γ}` of an
`ℕ`-graded `k`-algebra `A = ⨁ n, 𝒜 n`. -/
def gradedAlgebraSemigroup (v : AlgebraValuation k A Γ) (𝒜 : ℕ → Submodule k A)
    [GradedAlgebra 𝒜] : AddSubmonoid (Γ × ℕ) where
  carrier := {q : Γ × ℕ | ∃ f ∈ 𝒜 q.2, v f = (q.1 : WithTop Γ)}
  zero_mem' := ⟨1, SetLike.one_mem_graded 𝒜, v.map_one⟩
  add_mem' := fun ⟨f₁, hf₁, hvf₁⟩ ⟨f₂, hf₂, hvf₂⟩ ↦ ⟨f₁ * f₂, SetLike.mul_mem_graded hf₁ hf₂,
    by rw [v.map_mul, hvf₁, hvf₂]; exact WithTop.coe_add _ _⟩

/-- Definitional unfolding of the carrier of `v.gradedAlgebraSemigroup 𝒜`. -/
theorem gradedAlgebraSemigroup_def (v : AlgebraValuation k A Γ) (𝒜 : ℕ → Submodule k A)
    [GradedAlgebra 𝒜] : (v.gradedAlgebraSemigroup 𝒜 : Set (Γ × ℕ)) =
      {q : Γ × ℕ | ∃ f ∈ 𝒜 q.2, v f = (q.1 : WithTop Γ)} := by rfl

/-- Membership criterion for the degree-augmented valuation semigroup
`v.gradedAlgebraSemigroup 𝒜`. -/
@[simp, grind =] theorem mem_gradedAlgebraSemigroup_iff (v : AlgebraValuation k A Γ)
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {q : Γ × ℕ} :
    q ∈ v.gradedAlgebraSemigroup 𝒜 ↔ ∃ f ∈ 𝒜 q.2, v f = (q.1 : WithTop Γ) := by rfl

/-- **Graded Khovanskii subduction.** On a locally finite `ℕ`-graded `k`-algebra `A = ⨁ n, 𝒜 n`
under `v.HasOneDimLeaves`, any `B` whose homogeneous degree-valuation pairs generate
`v.gradedAlgebraSemigroup 𝒜` satisfies `Algebra.adjoin k B = ⊤`. -/
theorem adjoin_eq_top_of_closure_eq_gradedAlgebraSemigroup (v : AlgebraValuation k A Γ)
    (hv : v.HasOneDimLeaves) (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (hfin : ∀ n : ℕ, FiniteDimensional k (𝒜 n)) {B : Set A}
    (hgen : AddSubmonoid.closure {p : Γ × ℕ | ∃ b ∈ B, b ∈ 𝒜 p.2 ∧ v b = (p.1 : WithTop Γ)} =
      v.gradedAlgebraSemigroup 𝒜) : Algebra.adjoin k B = ⊤ := by
  have hlift : ∀ q ∈ v.gradedAlgebraSemigroup 𝒜,
      ∃ p ∈ Algebra.adjoin k B, p ∈ 𝒜 q.2 ∧ v p = (q.1 : WithTop Γ) := fun q hq ↦ by
    rw [← hgen] at hq; induction hq using AddSubmonoid.closure_induction with
    | mem _ hp => obtain ⟨b, hbB, hb𝒜, hvb⟩ := hp; exact ⟨b, Algebra.subset_adjoin hbB, hb𝒜, hvb⟩
    | zero => exact ⟨1, one_mem _, SetLike.one_mem_graded 𝒜, v.map_one⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨g₁, hg₁B, hg₁𝒜, hvg₁⟩ := ih₁; obtain ⟨g₂, hg₂B, hg₂𝒜, hvg₂⟩ := ih₂
      exact ⟨g₁ * g₂, mul_mem hg₁B hg₂B, SetLike.mul_mem_graded hg₁𝒜 hg₂𝒜,
        by rw [v.map_mul, hvg₁, hvg₂]; exact WithTop.coe_add _ _⟩
  have hdeg : ∀ (n : ℕ) (f : 𝒜 n), f.1 ∈ Algebra.adjoin k B := fun n ↦ by
    have _ : FiniteDimensional k (𝒜 n) := hfin n; let vn := v.toLinearValuation.restrict (𝒜 n)
    have _ : Finite vn.valueSet := vn.finite_valueSet
    have hwf : WellFounded (fun x y : vn.valueSet ↦ y < x) :=
      Finite.wellFounded_of_trans_of_irrefl (r := fun x y : vn.valueSet ↦ y < x)
    have hind : ∀ (s : vn.valueSet) (f : 𝒜 n), vn f = (s.1 : WithTop Γ) →
        f.1 ∈ Algebra.adjoin k B := fun s ↦ by
      induction s using hwf.induction with
      | h s ih =>
        intro f hvf; obtain ⟨p₀, hp₀B, hp₀𝒜, hvp₀⟩ := hlift (s.1, n)
          ((v.mem_gradedAlgebraSemigroup_iff 𝒜).mpr ⟨f.1, f.2, by simpa [vn] using hvf⟩)
        obtain ⟨c, hc⟩ := (hv.restrict (𝒜 n)).exists_lt_map_sub_smul (x := f) (y := ⟨p₀, hp₀𝒜⟩)
          hvf.ge (by simpa [vn] using hvp₀); by_cases hrem : f - c • ⟨p₀, hp₀𝒜⟩ = 0
        · rw [sub_eq_zero.mp (congrArg Subtype.val hrem)]; exact Subalgebra.smul_mem _ hp₀B c
        · obtain ⟨δ, hδ⟩ := vn.exists_coe_eq_of_ne_zero hrem
          have hδ_mem : δ ∈ vn.valueSet := ⟨f - c • ⟨p₀, hp₀𝒜⟩, hδ⟩
          have hlt : (⟨δ, hδ_mem⟩ : vn.valueSet) > s := by
            change s.1 < δ; rw [hδ] at hc; exact WithTop.coe_lt_coe.mp hc
          rw [← add_sub_cancel (c • p₀) f.1]
          exact add_mem (Subalgebra.smul_mem _ hp₀B c) (ih ⟨δ, hδ_mem⟩ hlt (f - c • ⟨p₀, hp₀𝒜⟩) hδ)
    intro f; by_cases hf0 : f = 0; · subst hf0; exact zero_mem _
    obtain ⟨γ, hγ⟩ := vn.exists_coe_eq_of_ne_zero hf0; exact hind ⟨γ, ⟨f, hγ⟩⟩ f hγ
  exact eq_top_iff.mpr fun f _ ↦ DirectSum.Decomposition.inductionOn 𝒜 (zero_mem _)
    (fun m ↦ hdeg _ m) (fun _ _ hx hy ↦ add_mem hx hy) f

/-- **Finite generation of `Γ_v(A)` vs. finite homogeneous generating sets.** On any `ℕ`-graded
`k`-algebra `A = ⨁ n, 𝒜 n`, `(v.gradedAlgebraSemigroup 𝒜).FG` holds iff some finite homogeneous
subset `B : Finset A` of nonzero elements generates `v.gradedAlgebraSemigroup 𝒜`. -/
theorem fg_gradedAlgebraSemigroup_iff (v : AlgebraValuation k A Γ)
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] : (v.gradedAlgebraSemigroup 𝒜).FG ↔
      ∃ B : Finset A, (∀ b ∈ B, ∃ n : ℕ, b ∈ 𝒜 n ∧ b ≠ 0) ∧ AddSubmonoid.closure
        {p : Γ × ℕ | ∃ b ∈ (B : Set A), b ∈ 𝒜 p.2 ∧ v b = (p.1 : WithTop Γ)} =
          v.gradedAlgebraSemigroup 𝒜 := by
  classical
  rw [AddSubmonoid.fg_iff]; refine ⟨fun ⟨S, hScl, hSfin⟩ ↦ ?_, fun ⟨B, hBhom, hBcl⟩ ↦ ?_⟩
  · have hSsub : S ⊆ (v.gradedAlgebraSemigroup 𝒜 : Set (Γ × ℕ)) :=
      hScl ▸ AddSubmonoid.subset_closure
    let pick : S → A := fun q ↦ ((v.mem_gradedAlgebraSemigroup_iff 𝒜).mp (hSsub q.2)).choose
    have hpick : ∀ q : S, pick q ∈ 𝒜 q.1.2 ∧ v (pick q) = (q.1.1 : WithTop Γ) :=
      fun q ↦ ((v.mem_gradedAlgebraSemigroup_iff 𝒜).mp (hSsub q.2)).choose_spec
    let _ : Fintype S := hSfin.fintype; refine ⟨Finset.univ.image pick, ?_, le_antisymm
      (AddSubmonoid.closure_le.mpr fun _ ⟨b, _, hb𝒜, hvb⟩ ↦
        (v.mem_gradedAlgebraSemigroup_iff 𝒜).mpr ⟨b, hb𝒜, hvb⟩) ?_⟩
    · intro b hb; obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨q.1.2, (hpick q).1, v.map_ne_top_iff.mp ((hpick q).2 ▸ WithTop.coe_ne_top)⟩
    · rw [← hScl]; exact AddSubmonoid.closure_mono fun p hp ↦
        ⟨pick ⟨p, hp⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          (hpick ⟨p, hp⟩).1, (hpick ⟨p, hp⟩).2⟩
  · have huniq : ∀ {b : A} {m n : ℕ}, b ≠ 0 → b ∈ 𝒜 m → b ∈ 𝒜 n → m = n := fun hb0 hbm hbn ↦
      by_contradiction fun hmn ↦ hb0 ((DirectSum.decompose_of_mem_same 𝒜 hbn).symm.trans
        (DirectSum.decompose_of_mem_ne 𝒜 hbm hmn))
    let valOf : B → Γ := fun b ↦
      (v.toLinearValuation.exists_coe_eq_of_ne_zero (hBhom b.1 b.2).choose_spec.2).choose
    refine ⟨{p : Γ × ℕ | ∃ b ∈ (B : Set A), b ∈ 𝒜 p.2 ∧ v b = (p.1 : WithTop Γ)}, hBcl,
      Set.Finite.subset (Set.finite_range fun b : B ↦ (valOf b, (hBhom b.1 b.2).choose)) ?_⟩
    rintro ⟨γ, n⟩ ⟨b, hbB, hbn, hvb⟩
    refine ⟨⟨b, hbB⟩, Prod.ext ?_ (huniq (v.map_ne_top_iff.mp (hvb ▸ WithTop.coe_ne_top))
      (hBhom b hbB).choose_spec.1 hbn)⟩
    have hch : v.toLinearValuation b = (valOf ⟨b, hbB⟩ : WithTop Γ) :=
      (v.toLinearValuation.exists_coe_eq_of_ne_zero (hBhom b hbB).choose_spec.2).choose_spec
    rw [v.toLinearValuation_apply] at hch; exact WithTop.coe_eq_coe.mp (hch.symm.trans hvb)

/-- Under `v.HasOneDimLeaves` and `∀ n, FiniteDimensional k (𝒜 n)`,
`(v.gradedAlgebraSemigroup 𝒜).FG` implies `Algebra.FiniteType k A`. -/
theorem finiteType_of_fg_gradedAlgebraSemigroup (v : AlgebraValuation k A Γ)
    (hv : v.HasOneDimLeaves) (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (hfin : ∀ n : ℕ, FiniteDimensional k (𝒜 n)) (hfg : (v.gradedAlgebraSemigroup 𝒜).FG) :
    Algebra.FiniteType k A := let ⟨B, _, hBcl⟩ := (v.fg_gradedAlgebraSemigroup_iff 𝒜).mp hfg
  ⟨⟨B, v.adjoin_eq_top_of_closure_eq_gradedAlgebraSemigroup hv 𝒜 hfin hBcl⟩⟩
end KhovanskiiBasis
end AlgebraValuation

namespace Polynomial
section LocalXValuation
/-- The principal ideal `(X)` in `ℚ[X]` is prime. -/
local instance instIsPrimeSpanXRat : (Ideal.span {(X : Polynomial ℚ)}).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

/-- The localization `ℚ[X]_{(X)}` of `Polynomial ℚ` at the prime ideal `(X)`. -/
abbrev LocalX : Type := Localization.AtPrime (Ideal.span {(X : Polynomial ℚ)})

private lemma coeff_zero_ne_zero_of_mem_primeCompl
    (s : (Ideal.span {(X : Polynomial ℚ)}).primeCompl) : s.1.coeff 0 ≠ 0 := by
  have hs := s.2; rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton, X_dvd_iff] at hs; exact hs

private lemma natTrailingDegree_eq_zero_of_mem_primeCompl
    (s : (Ideal.span {(X : Polynomial ℚ)}).primeCompl) : s.1.natTrailingDegree = 0 :=
  natTrailingDegree_eq_zero.mpr (.inr (coeff_zero_ne_zero_of_mem_primeCompl s))

private lemma ne_zero_of_mem_primeCompl
    (s : (Ideal.span {(X : Polynomial ℚ)}).primeCompl) : s.1 ≠ 0 :=
  fun h ↦ coeff_zero_ne_zero_of_mem_primeCompl s (by simp [h])

/-- The `X`-adic order of `p : Polynomial ℚ`, sending `0` to `⊤` and `p ≠ 0` to
`(p.natTrailingDegree : ℤ)`. -/
noncomputable def ordX (p : Polynomial ℚ) : WithTop ℤ := p.support.inf fun n ↦ ((n : ℤ) : WithTop ℤ)

/-- Definitional unfolding of the `X`-adic order `ordX p`. -/
theorem ordX_def (p : Polynomial ℚ) : ordX p = p.support.inf fun n ↦ ((n : ℤ) : WithTop ℤ) := by rfl

/-- The `X`-adic order of `0` is `⊤`. -/
@[simp, grind =] theorem ordX_zero : ordX 0 = ⊤ := by simp [ordX_def]

/-- For `p ≠ 0`, `ordX p` equals the integer cast of `p.natTrailingDegree`. -/
@[simp, grind =] theorem ordX_of_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0) :
    ordX p = ((p.natTrailingDegree : ℤ) : WithTop ℤ) := by
  rw [ordX_def]; exact le_antisymm
    (Finset.inf_le (f := fun n : ℕ ↦ ((n : ℤ) : WithTop ℤ))
      (natTrailingDegree_mem_support_of_ne_zero hp))
    (Finset.le_inf fun _ hn ↦ WithTop.coe_le_coe.mpr (Nat.cast_le.mpr
      (natTrailingDegree_le_of_ne_zero (mem_support_iff.mp hn))))

/-- The `X`-adic order of `1` is `0`. -/
theorem ordX_one : ordX 1 = 0 := by
  rw [ordX_of_ne_zero one_ne_zero, natTrailingDegree_one, Nat.cast_zero, WithTop.coe_zero]

/-- The `X`-adic order `ordX p` equals `⊤` iff `p = 0`. -/
@[simp, grind =] theorem ordX_eq_top_iff {p : Polynomial ℚ} : ordX p = ⊤ ↔ p = 0 :=
  ⟨fun h ↦ by_contradiction fun hp ↦ WithTop.coe_ne_top ((ordX_of_ne_zero hp).symm.trans h),
    fun hp ↦ hp ▸ ordX_zero⟩

/-- The `X`-adic order `ordX` is additive on products of polynomials in `ℚ[X]`. -/
theorem ordX_mul (p q : Polynomial ℚ) : ordX (p * q) = ordX p + ordX q := by
  by_cases hp : p = 0; · simp [hp]
  by_cases hq : q = 0; · simp [hq]
  rw [ordX_of_ne_zero (mul_ne_zero hp hq), ordX_of_ne_zero hp, ordX_of_ne_zero hq,
    natTrailingDegree_mul hp hq, Nat.cast_add, WithTop.coe_add]

private lemma ordX_eq_zero_of_mem_primeCompl (s : (Ideal.span {(X : Polynomial ℚ)}).primeCompl) :
    ordX s.1 = 0 := by
  rw [ordX_of_ne_zero (ne_zero_of_mem_primeCompl s),
    natTrailingDegree_eq_zero_of_mem_primeCompl s, Nat.cast_zero, WithTop.coe_zero]

/-- Fractions equivalent in `ℚ[X]_{(X)}` have equal numerator `X`-adic orders. -/
theorem ordX_congr {a c : Polynomial ℚ} {b d : (Ideal.span {(X : Polynomial ℚ)}).primeCompl}
    (h : Localization.r (Ideal.span {(X : Polynomial ℚ)}).primeCompl (a, b) (c, d)) :
    ordX a = ordX c := by
  obtain ⟨u, hu⟩ := Localization.r_iff_exists.mp h; dsimp only at hu
  have hval := congrArg ordX (show (u.1 * d.1) * a = (u.1 * b.1) * c by linear_combination hu)
  rwa [ordX_mul, ordX_mul, ordX_mul, ordX_mul, ordX_eq_zero_of_mem_primeCompl u,
    ordX_eq_zero_of_mem_primeCompl b, ordX_eq_zero_of_mem_primeCompl d, zero_add, zero_add,
    zero_add] at hval

/-- The `X`-adic valuation `ord_X : ℚ[X]_{(X)} → ℤ ∪ {⊤}` sending `0` to `⊤` and `p / s` (`p ≠ 0`,
`s(0) ≠ 0`) to `(p.natTrailingDegree : ℤ)`. -/
noncomputable def localXValuation : AlgebraValuation ℚ LocalX ℤ where
  toFun z := Localization.liftOn z (fun p _ ↦ ordX p) (fun {_ _ _ _} h ↦ ordX_congr h)
  map_zero' := by
    rw [← Localization.mk_zero (1 : (Ideal.span {(X : Polynomial ℚ)}).primeCompl),
      Localization.liftOn_mk, ordX_zero]
  eq_zero_of_map_eq_top' {z} hz := Localization.induction_on z (fun ⟨_, s⟩ hz ↦ by
    rw [Localization.liftOn_mk, ordX_eq_top_iff] at hz; exact hz ▸ Localization.mk_zero s) hz
  min_le_map_add' x y := Localization.induction_on₂ x y fun ⟨p, s⟩ ⟨q, t⟩ ↦ by
    rw [Localization.add_mk, Localization.liftOn_mk, Localization.liftOn_mk, Localization.liftOn_mk]
    calc min (ordX p) (ordX q)
      _ = min (ordX (s.1 * q)) (ordX (t.1 * p)) := by
        rw [ordX_mul, ordX_mul, ordX_eq_zero_of_mem_primeCompl s,
          ordX_eq_zero_of_mem_primeCompl t, zero_add, zero_add, min_comm]
      _ ≤ ordX (s.1 * q + t.1 * p) := by
        rw [ordX_def, ordX_def, ordX_def]
        exact Finset.inf_union.symm.le.trans (Finset.inf_mono support_add)
  map_smul_ne_zero' {c} hc x := Localization.induction_on x fun ⟨p, s⟩ ↦ by
    rw [show c • Localization.mk p s = Localization.mk (C c * p) s by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) LocalX,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, algebraMap_eq],
      Localization.liftOn_mk, Localization.liftOn_mk, ordX_mul, ordX_of_ne_zero (C_ne_zero.mpr hc),
      natTrailingDegree_C, Nat.cast_zero, WithTop.coe_zero, zero_add]
  map_one' := by rw [← Localization.mk_one, Localization.liftOn_mk, ordX_one]
  map_mul' x y := Localization.induction_on₂ x y fun ⟨p, s⟩ ⟨q, t⟩ ↦ by
    rw [Localization.mk_mul, Localization.liftOn_mk, Localization.liftOn_mk,
      Localization.liftOn_mk, ordX_mul]

/-- Definitional unfolding of `localXValuation z` via `Localization.liftOn`. -/
theorem localXValuation_def (z : LocalX) : localXValuation z =
    Localization.liftOn z (fun p _ ↦ ordX p) (fun {_ _ _ _} h ↦ ordX_congr h) := by rfl

/-- Evaluating `localXValuation` on a fraction `Localization.mk p s` yields `ordX p`. -/
@[simp, grind =] theorem localXValuation_mk (p : Polynomial ℚ)
    (s : (Ideal.span {(X : Polynomial ℚ)}).primeCompl) :
    localXValuation (Localization.mk p s) = ordX p := by rfl

/-- On a fraction `Localization.mk p s` with `p ≠ 0`, `localXValuation` equals
`p.natTrailingDegree`. -/
theorem localXValuation_mk_of_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0)
    (s : (Ideal.span {(X : Polynomial ℚ)}).primeCompl) :
    localXValuation (Localization.mk p s) = ((p.natTrailingDegree : ℤ) : WithTop ℤ) := by
  rw [localXValuation_mk, ordX_of_ne_zero hp]

/-- The `X`-adic valuation of the image of `X` in `ℚ[X]_{(X)}` equals `1`. -/
@[simp, grind =] theorem localXValuation_algebraMap_X :
    localXValuation (algebraMap (Polynomial ℚ) LocalX X) = (1 : WithTop ℤ) := by
  rw [← Localization.mk_one_eq_algebraMap, localXValuation_mk_of_ne_zero X_ne_zero,
    natTrailingDegree_X, Nat.cast_one, WithTop.coe_one]

/-- `localXValuation` on `ℚ[X]_{(X)}` has leaves of dimension at most one over `ℚ`. -/
theorem hasOneDimLeaves_localXValuation : localXValuation.HasOneDimLeaves := by
  intro γ u w hu; let v := localXValuation.toLinearValuation; by_cases hγ0 : γ < 0
  · have hnot : γ ∉ v.valueSet := fun ⟨z, hz⟩ ↦ Localization.induction_on z (fun ⟨p, s⟩ hz ↦ by
      rw [localXValuation.toLinearValuation_apply, localXValuation_mk] at hz; by_cases hp : p = 0
      · rw [hp, ordX_zero] at hz; exact WithTop.top_ne_coe hz
      · rw [ordX_of_ne_zero hp] at hz; have heq := WithTop.coe_eq_coe.mp hz; omega) hz
    have _ : Subsingleton (v.leaf γ) := v.subsingleton_leaf_iff_notMem_valueSet.mpr hnot
    exact absurd (Subsingleton.elim u 0) hu
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = γ := ⟨γ.toNat, Int.toNat_of_nonneg (not_lt.mp hγ0)⟩
    let xn : LocalX := Localization.mk (X ^ n) 1
    have hvxn : v xn = ((n : ℤ) : WithTop ℤ) := by
      rw [localXValuation.toLinearValuation_apply,
        localXValuation_mk_of_ne_zero (pow_ne_zero n X_ne_zero), natTrailingDegree_X_pow]
    let xnf : v.filtration (n : ℤ) := ⟨xn, v.mem_filtration_iff.mpr hvxn.ge⟩
    let m₀ : v.leaf (n : ℤ) := v.leafMk (n : ℤ) xnf
    have hd : ∀ q : v.leaf (n : ℤ), ∃ c : ℚ, q = c • m₀ := fun q ↦ by
      obtain ⟨⟨zval, hzval⟩, rfl⟩ := v.leafMk_surjective (n : ℤ) q
      induction zval using Localization.induction_on with
      | H x =>
        rcases x with ⟨p, s⟩
        obtain ⟨r, rfl⟩ : X ^ n ∣ p := X_pow_dvd_iff.mpr fun d hd ↦ by
          by_cases hp0 : p = 0; · simp [hp0]
          have hle : ((n : ℤ) : WithTop ℤ) ≤ localXValuation (Localization.mk p s) := hzval
          rw [localXValuation_mk_of_ne_zero hp0, WithTop.coe_le_coe, Int.ofNat_le] at hle
          exact coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd hle)
        let c : ℚ := r.coeff 0 / s.1.coeff 0
        let zf : v.filtration (n : ℤ) := ⟨Localization.mk (X ^ n * r) s, hzval⟩
        have hgoal : v.leafMk (n : ℤ) (zf - c • xnf) = 0 := by
          rw [v.leafMk_eq_zero_iff]
          change ((n : ℤ) : WithTop ℤ) < localXValuation (Localization.mk (X ^ n * r) s - c • xn)
          rw [show Localization.mk (X ^ n * r) s - c • xn =
              Localization.mk (X ^ n * (r - C c * s.1)) s by
            change Localization.mk (X ^ n * r) s - c • Localization.mk (X ^ n) 1 = _
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) LocalX,
              ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, algebraMap_eq,
              sub_eq_add_neg, Localization.neg_mk, Localization.add_mk, mul_one, Submonoid.coe_one,
              one_mul]; congr 1; ring]
          by_cases hrem : r - C c * s.1 = 0
          · rw [hrem, mul_zero, Localization.mk_zero, localXValuation.map_zero]
            exact WithTop.coe_lt_top _
          · obtain ⟨w, hw⟩ := X_dvd_iff.mpr (show (r - C c * s.1).coeff 0 = 0 by
              simp [c, div_mul_cancel₀ _ (coeff_zero_ne_zero_of_mem_primeCompl s)])
            have hw0 : w ≠ 0 := fun hw0 ↦ hrem (by simp [hw, hw0])
            have hxn0 : (X ^ n : Polynomial ℚ) ≠ 0 := pow_ne_zero n X_ne_zero
            rw [localXValuation_mk_of_ne_zero (mul_ne_zero hxn0 hrem), hw,
              natTrailingDegree_mul hxn0 (by rwa [← hw]),
              natTrailingDegree_mul X_ne_zero hw0, natTrailingDegree_X_pow, natTrailingDegree_X,
              WithTop.coe_lt_coe]; omega
        have hlin : (v.leafMk (n : ℤ)) (zf - c • xnf) =
            (v.leafMk (n : ℤ)) zf - c • (v.leafMk (n : ℤ)) xnf :=
          ((v.leafMk (n : ℤ)).map_sub zf (c • xnf)).trans
            (congrArg (fun t ↦ (v.leafMk (n : ℤ)) zf - t) ((v.leafMk (n : ℤ)).map_smul c xnf))
        exact ⟨c, sub_eq_zero.mp (hlin ▸ hgoal)⟩
    obtain ⟨cu, hcu⟩ := hd u; obtain ⟨cw, hcw⟩ := hd w
    exact ⟨cw * cu⁻¹, by rw [hcw, hcu, mul_smul, inv_smul_smul₀ (fun h0 ↦ hu (by simp [hcu, h0]))]⟩

/-- The valuation semigroup of `localXValuation` on `ℚ[X]_{(X)}` is `{z : ℤ | 0 ≤ z} = ⟨1⟩_+`. -/
theorem semigroup_localXValuation_eq_closure_one :
    localXValuation.semigroup = AddSubmonoid.closure ({(1 : ℤ)} : Set ℤ) := by
  ext z; rw [localXValuation.mem_semigroup_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ Localization.induction_on x (fun ⟨p, s⟩ hx ↦ ?_) hx, fun hz ↦ ?_⟩
  · by_cases hp0 : p = 0
    · rw [hp0, Localization.mk_zero, localXValuation.map_zero] at hx
      exact absurd hx WithTop.top_ne_coe
    · rw [localXValuation_mk_of_ne_zero hp0, WithTop.coe_eq_coe] at hx
      rw [← hx, ← Nat.smul_one_eq_cast]
      exact nsmul_mem (AddSubmonoid.subset_closure rfl) p.natTrailingDegree
  · induction hz using AddSubmonoid.closure_induction with
    | mem _ hd =>
      rcases hd with rfl; exact ⟨algebraMap (Polynomial ℚ) LocalX X, localXValuation_algebraMap_X⟩
    | zero => exact ⟨1, localXValuation.map_one⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁; obtain ⟨x₂, hx₂⟩ := ih₂
      exact ⟨x₁ * x₂, by rw [localXValuation.map_mul, hx₁, hx₂, WithTop.coe_add]⟩

/-- `{X}` is a Khovanskii basis of `(ℚ[X]_{(X)}, localXValuation)`. -/
theorem isKhovanskiiBasis_singleton_X_localXValuation :
    localXValuation.IsKhovanskiiBasis ({algebraMap (Polynomial ℚ) LocalX X} : Set LocalX) := by
  rw [localXValuation.isKhovanskiiBasis_iff, semigroup_localXValuation_eq_closure_one]
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun _ ⟨_, hb, _, hvb⟩ ↦ ?_)
    (AddSubmonoid.closure_mono ?_)
  · rcases hb with rfl
    rw [localXValuation_algebraMap_X, ← WithTop.coe_one, WithTop.coe_eq_coe] at hvb
    exact hvb ▸ AddSubmonoid.subset_closure rfl
  · rintro _ rfl; exact ⟨algebraMap (Polynomial ℚ) LocalX X, rfl,
      localXValuation.map_ne_top_iff.mp (localXValuation_algebraMap_X ▸ WithTop.one_ne_top),
      localXValuation_algebraMap_X⟩

private lemma one_add_X_mem_primeCompl :
    (1 + X : Polynomial ℚ) ∈ (Ideal.span {(X : Polynomial ℚ)}).primeCompl := by
  rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton, X_dvd_iff]; simp

/-- **Necessity of well-founded ascent.** Although `localXValuation` has leaves of dimension at
most one over `ℚ` and `{X}` is a Khovanskii basis of `ℚ[X]_{(X)}`, `{X}` fails to generate
`ℚ[X]_{(X)}` as a `ℚ`-algebra (`(1 + X)⁻¹ ∉ ℚ[X]`). -/
theorem adjoin_singleton_X_ne_top_localX :
    Algebra.adjoin ℚ ({algebraMap (Polynomial ℚ) LocalX X} : Set LocalX) ≠ ⊤ := by
  intro htop; let u : LocalX := Localization.mk 1 ⟨1 + X, one_add_X_mem_primeCompl⟩
  obtain ⟨q, hq⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ (algebraMap (Polynomial ℚ) LocalX X) ▸
    (show u ∈ Algebra.adjoin ℚ ({algebraMap (Polynomial ℚ) LocalX X} : Set LocalX) from
      htop ▸ Algebra.mem_top)
  have haeval : aeval (algebraMap (Polynomial ℚ) LocalX X) =
      IsScalarTower.toAlgHom ℚ (Polynomial ℚ) LocalX := algHom_ext (aeval_X _)
  change aeval (algebraMap (Polynomial ℚ) LocalX X) q = u at hq
  rw [haeval, IsScalarTower.toAlgHom_apply, ← Localization.mk_one_eq_algebraMap] at hq
  obtain ⟨t, ht⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp hq)
  dsimp only at ht; rw [Submonoid.coe_one, one_mul] at ht
  have hmul : (1 + X) * q = 1 := mul_left_cancel₀ (ne_zero_of_mem_primeCompl t) ht
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have h1X0 : (1 + X : Polynomial ℚ) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p ↦ p.coeff 1) h0
    rw [coeff_add, coeff_one, coeff_X_one, coeff_zero] at hc; norm_num at hc
  have hdeg := congrArg natDegree hmul
  rw [natDegree_mul h1X0 hq0, show (1 + X : Polynomial ℚ).natDegree = 1 by
    rw [add_comm, ← C_1, natDegree_X_add_C 1], natDegree_one] at hdeg; omega
end LocalXValuation
end Polynomial

namespace MvPolynomial
section Witnesses
variable (k : Type*) [Field k]
/-- Positive `[Nontrivial]` witness: `Set.range X` is a Khovanskii basis for
`lexFlagValuation k d`. -/
theorem isKhovanskiiBasis_range_X_lexFlagValuation (d : ℕ) :
    (lexFlagValuation k d).IsKhovanskiiBasis (Set.range (X : Fin d → MvPolynomial (Fin d) k)) := by
  rw [(lexFlagValuation k d).isKhovanskiiBasis_iff]; refine le_antisymm
    (AddSubmonoid.closure_le.mpr fun _ ⟨b, _, _, hvb⟩ ↦
      (lexFlagValuation k d).mem_semigroup_iff.mpr ⟨b, hvb⟩) fun x hx ↦ ?_
  obtain ⟨α, rfl⟩ : x ∈ Set.range (lexExponent d) := by
    rw [range_lexExponent d]; exact (mem_semigroup_lexFlagValuation_iff k d).mp hx
  have hlex_sum : lexExponent d α = ∑ i : Fin d, α i • lexExponent d (Finsupp.single i 1) := by
    conv_lhs => rw [show α = ∑ i : Fin d, α i • Finsupp.single i 1 by ext j; simp]
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, lexExponent_add, ih]; congr 1
      induction (α i) with
      | zero => simp
      | succ _ ihn => rw [succ_nsmul, succ_nsmul, lexExponent_add, ihn]
  rw [hlex_sum]; refine sum_mem fun i _ ↦ nsmul_mem (AddSubmonoid.subset_closure ?_) (α i)
  exact ⟨X i, ⟨i, rfl⟩, X_ne_zero i, lexFlagValuation_X k d i⟩

/-- Positive `[Nontrivial]` witness for `IsSubalgebraKhovanskiiBasis` on `⊤`. -/
theorem isSubalgebraKhovanskiiBasis_range_X_top_lexFlagValuation (d : ℕ) :
    (lexFlagValuation k d).IsSubalgebraKhovanskiiBasis
      (Set.range (X : Fin d → MvPolynomial (Fin d) k)) ⊤ :=
  ((lexFlagValuation k d).isSubalgebraKhovanskiiBasis_top_iff).mpr
    (isKhovanskiiBasis_range_X_lexFlagValuation k d)

/-- Negative `[Nontrivial]` witness: for `1 ≤ d`, `∅` is not a Khovanskii basis for
`lexFlagValuation k d`. -/
theorem not_isKhovanskiiBasis_empty_lexFlagValuation {d : ℕ} (hd : 1 ≤ d) :
    ¬ (lexFlagValuation k d).IsKhovanskiiBasis (∅ : Set (MvPolynomial (Fin d) k)) := by
  rw [(lexFlagValuation k d).isKhovanskiiBasis_iff]; intro h; let i₀ : Fin d := ⟨0, hd⟩
  have hmem := h ▸ (lexFlagValuation k d).mem_semigroup_iff.mpr ⟨X i₀, lexFlagValuation_X k d i₀⟩
  rw [show AddSubmonoid.closure {γ : Lex (Fin d →₀ ℤ) |
      ∃ b ∈ (∅ : Set (MvPolynomial (Fin d) k)), b ≠ 0 ∧
        lexFlagValuation k d b = (γ : WithTop (Lex (Fin d →₀ ℤ)))} = ⊥ by simp,
    AddSubmonoid.mem_bot] at hmem
  simpa [ofLex_lexExponent_apply] using congrArg (fun z : Lex (Fin d →₀ ℤ) ↦ ofLex z i₀) hmem

/-- Negative `[Nontrivial]` witness: `{X 0}` is not a Khovanskii basis for
`lexFlagValuation k 2`. -/
theorem not_isKhovanskiiBasis_singleton_X_zero_lexFlagValuation :
    ¬ (lexFlagValuation k 2).IsKhovanskiiBasis ({X 0} : Set (MvPolynomial (Fin 2) k)) := by
  rw [(lexFlagValuation k 2).isKhovanskiiBasis_iff]; intro h
  have hmem := h ▸ (lexFlagValuation k 2).mem_semigroup_iff.mpr ⟨X 1, lexFlagValuation_X k 2 1⟩
  have hvanish : ∀ γ ∈ AddSubmonoid.closure {δ : Lex (Fin 2 →₀ ℤ) |
      ∃ b ∈ ({X 0} : Set (MvPolynomial (Fin 2) k)), b ≠ 0 ∧
        lexFlagValuation k 2 b = (δ : WithTop (Lex (Fin 2 →₀ ℤ)))}, ofLex γ 1 = 0 := fun γ hγ ↦ by
    induction hγ using AddSubmonoid.closure_induction with
    | mem _ hδ =>
      obtain ⟨_, rfl, _, hvb⟩ := hδ; rw [lexFlagValuation_X] at hvb
      rw [WithTop.coe_eq_coe.mp hvb.symm, ofLex_lexExponent_apply]; simp
    | zero => rfl
    | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  simpa [ofLex_lexExponent_apply] using hvanish _ hmem

/-- Negative `[Nontrivial]` witness: `{X 0}` is not a subalgebra Khovanskii basis of `⊤` for
`lexFlagValuation k 2`. -/
theorem not_isSubalgebraKhovanskiiBasis_singleton_X_zero_top_lexFlagValuation :
    ¬ (lexFlagValuation k 2).IsSubalgebraKhovanskiiBasis
      ({X 0} : Set (MvPolynomial (Fin 2) k)) ⊤ := by
  rw [(lexFlagValuation k 2).isSubalgebraKhovanskiiBasis_top_iff]
  exact not_isKhovanskiiBasis_singleton_X_zero_lexFlagValuation k
end Witnesses
end MvPolynomial
