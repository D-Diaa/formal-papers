module

public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Convexity
public import PaperLib.AlgebraicGeometry.Toric.StarSubdivision
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision

import TauCeti.Geometry.Convex.Cone.Face.Basic

/-!
# Projective Toric Fans, Relative Projectivity, and Star Subdivisions

For a finite fan `Φ` of toric cones in an integral lattice `i : N →+ V`, projectivity of the
associated toric variety is characterized combinatorially by completeness together with the
existence of an integral support function `ψ : SupportFunction Φ` that is strictly upper convex on
all maximal cones of `Φ` (`Fan.IsProjective`). More generally, a subdivision `Φ ⪯ Ψ` is
*relatively projective* (`Fan.IsRelativelyProjective`) when `Φ` admits an integral support function
`g` whose restriction to every cone subfan `Φ|_τ` (`τ ∈ Ψ.cones`) is strictly upper convex on
maximal cones (`SupportFunction.IsRelativelyStrictlyUpperConvex`).

We establish the full functorial API for maximal strict upper convexity and relative projectivity
(closure under positive scaling, addition, pullback of upper convexity along subdivisions, passage
to intermediate subdivisions `Φ ⪯ A ⪯ Ψ`, reflexivity, and transitivity), prove the sandwich
projectivity theorem (`isProjective_of_isSubdivision_of_isRelativelyProjective`), show that every
regular star subdivision `Φ.starSubdivisionAlong hΦ hσ` along a nonzero cone `σ` is relatively
projective (and preserves projectivity) via the negative exceptional prime divisor, and provide
concrete non-degenerate and sharpness witnesses (`ℙ¹`, `𝔸²`, and `Bl_0(𝔸²)`).

## Main declarations

- `TauCeti.Toric.Fan.IsProjective`, `TauCeti.Toric.Fan.isProjective_iff`,
  `TauCeti.Toric.Fan.SupportFunction.isStrictlyUpperConvexOnMaximal_iff_forall_maximal`,
  `TauCeti.Toric.Fan.SupportFunction.IsStrictlyUpperConvexOnMaximal.nsmul`,
  `TauCeti.Toric.Fan.SupportFunction.IsStrictlyUpperConvexOnMaximal.add_isUpperConvex`,
  `TauCeti.Toric.Fan.SupportFunction.IsUpperConvex.comap_of_isSubdivision`: projective fans and
  maximal strict upper convexity closure properties.
- `TauCeti.Toric.Fan.restrictToCone`,
  `TauCeti.Toric.Fan.SupportFunction.IsRelativelyStrictlyUpperConvex`,
  `TauCeti.Toric.Fan.IsRelativelyProjective`,
  `TauCeti.Toric.Fan.IsRelativelyProjective.of_subdivision_mid`,
  `TauCeti.Toric.Fan.IsRelativelyProjective.trans`: cone restrictions, relative strict upper
  convexity, and relative projectivity of fan subdivisions.
- `TauCeti.Toric.Fan.isProjective_of_isRelativelyProjective`,
  `TauCeti.Toric.Fan.isProjective_of_isSubdivision_of_isRelativelyProjective`: sandwich projectivity
  theorem via positive-integer scaling on finite ray sets.
- `TauCeti.Toric.Fan.starSubdivisionExceptionalSupport`,
  `TauCeti.Toric.Fan.isRelativelyStrictlyUpperConvex_starSubdivisionExceptionalSupport`,
  `TauCeti.Toric.Fan.isRelativelyProjective_starSubdivisionAlong`,
  `TauCeti.Toric.Fan.isProjective_starSubdivisionAlong`: relative projectivity and preservation of
  projectivity for regular star subdivisions.
- `TauCeti.Toric.Fan.isProjective_projectiveLineFan`,
  `TauCeti.Toric.Fan.not_isStrictlyUpperConvexOnMaximal_zero_projectiveLineFan`,
  `TauCeti.Toric.Fan.not_isProjective_affinePlaneFan`,
  `TauCeti.Toric.Fan.isRelativelyProjective_affinePlaneBlowUpFan`: concrete non-degenerate and
  sharpness witnesses under standard Lean axioms.
-/

public section

namespace TauCeti.Toric.Fan

section ProjectiveFans

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

namespace SupportFunction

variable {Φ : Fan i}

/-- Strict upper convexity on maximal cones already implies global upper convexity. -/
theorem isStrictlyUpperConvexOnMaximal_iff_forall_maximal {ψ : SupportFunction Φ} :
    ψ.IsStrictlyUpperConvexOnMaximal ↔
      ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ), ∃ m : N →+ ℤ,
        (∀ (x : V) (hx : x ∈ σ),
          ψ ⟨x, Φ.subset_support hσ.prop hx⟩ = Φ.lattice.realCharacter m x) ∧
          ∀ y : Φ.support, y.1 ∉ σ → ψ y < Φ.lattice.realCharacter m y.1 := by
  refine ⟨fun h ↦ (isStrictlyUpperConvexOnMaximal_iff.1 h).2, fun h ↦
    isStrictlyUpperConvexOnMaximal_iff.2
      ⟨(isUpperConvex_iff_forall_maximal ψ).2 fun σ hσ ↦ ?_, h⟩⟩
  obtain ⟨m, hmeq, hmlt⟩ := h σ hσ
  refine ⟨m, hmeq, fun y ↦ ?_⟩
  by_cases hy : y.1 ∈ σ
  · exact (hmeq y.1 hy).le
  · exact (hmlt y hy).le

/-- Positive natural multiples of support functions strictly upper convex on maximal cones remain
strictly upper convex on maximal cones. -/
theorem IsStrictlyUpperConvexOnMaximal.nsmul {ψ : SupportFunction Φ}
    (hψ : ψ.IsStrictlyUpperConvexOnMaximal) (k : ℕ) (hk : 0 < k) :
    (k • ψ).IsStrictlyUpperConvexOnMaximal := by
  refine isStrictlyUpperConvexOnMaximal_iff.2
    ⟨(isStrictlyUpperConvexOnMaximal_iff.1 hψ).1.nsmul k, fun σ hσ ↦ ?_⟩
  obtain ⟨m, hmeq, hmlt⟩ := (isStrictlyUpperConvexOnMaximal_iff.1 hψ).2 σ hσ
  refine ⟨k • m, fun x hx ↦ by simp [hmeq x hx], fun y hy ↦ ?_⟩
  simp only [nsmul_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  exact mul_lt_mul_of_pos_left (hmlt y hy) (Nat.cast_pos.2 hk)

/-- Adding an upper convex support function to one strictly upper convex on maximal cones preserves
strict upper convexity on maximal cones. -/
theorem IsStrictlyUpperConvexOnMaximal.add_isUpperConvex {ψ₁ ψ₂ : SupportFunction Φ}
    (h₁ : ψ₁.IsStrictlyUpperConvexOnMaximal) (h₂ : ψ₂.IsUpperConvex) :
    (ψ₁ + ψ₂).IsStrictlyUpperConvexOnMaximal := by
  refine isStrictlyUpperConvexOnMaximal_iff.2
    ⟨(isStrictlyUpperConvexOnMaximal_iff.1 h₁).1.add h₂, fun σ hσ ↦ ?_⟩
  obtain ⟨m₁, h₁eq, h₁lt⟩ := (isStrictlyUpperConvexOnMaximal_iff.1 h₁).2 σ hσ
  obtain ⟨m₂, h₂eq, h₂le⟩ := isUpperConvex_iff.1 h₂ σ hσ.prop
  refine ⟨m₁ + m₂, fun x hx ↦ by simp [h₁eq x hx, h₂eq x hx], fun y hy ↦ ?_⟩
  simp only [add_apply, map_add, LinearMap.add_apply]
  exact add_lt_add_of_lt_of_le (h₁lt y hy) (h₂le y)

/-- Adding a support function strictly upper convex on maximal cones to an upper convex one yields
a support function strictly upper convex on maximal cones. -/
theorem IsUpperConvex.add_isStrictlyUpperConvexOnMaximal {ψ₁ ψ₂ : SupportFunction Φ}
    (h₁ : ψ₁.IsUpperConvex) (h₂ : ψ₂.IsStrictlyUpperConvexOnMaximal) :
    (ψ₁ + ψ₂).IsStrictlyUpperConvexOnMaximal :=
  add_comm ψ₂ ψ₁ ▸ h₂.add_isUpperConvex h₁

/-- Sums of support functions strictly upper convex on maximal cones remain strictly upper convex
on maximal cones. -/
theorem IsStrictlyUpperConvexOnMaximal.add {ψ₁ ψ₂ : SupportFunction Φ}
    (h₁ : ψ₁.IsStrictlyUpperConvexOnMaximal) (h₂ : ψ₂.IsStrictlyUpperConvexOnMaximal) :
    (ψ₁ + ψ₂).IsStrictlyUpperConvexOnMaximal :=
  h₁.add_isUpperConvex (isStrictlyUpperConvexOnMaximal_iff.1 h₂).1

/-- Evaluation of the pullback of a support function along a subdivision `Γ ⪯ Φ`. -/
theorem comap_apply_of_isSubdivision {Γ Φ : Fan i} (hsub : Γ.IsSubdivision Φ)
    (ψ : SupportFunction Φ) (x : Γ.support) :
    SupportFunction.comap hsub.toFanHom ψ x = ψ ⟨x.1, hsub.support_eq ▸ x.2⟩ := by
  rw [SupportFunction.comap_apply]
  congr 1
  exact Subtype.ext (by simp)

/-- Pulling back an upper convex support function along a subdivision preserves upper convexity. -/
theorem IsUpperConvex.comap_of_isSubdivision {Γ Φ : Fan i} (hsub : Γ.IsSubdivision Φ)
    {ψ : SupportFunction Φ} (hψ : ψ.IsUpperConvex) :
    (SupportFunction.comap hsub.toFanHom ψ).IsUpperConvex := by
  rw [isUpperConvex_iff]
  intro σ hσ
  obtain ⟨τ, hτ, hστ⟩ := hsub.exists_cone_le hσ
  obtain ⟨m, hmeq, hmle⟩ := isUpperConvex_iff.1 hψ τ hτ
  refine ⟨m, fun x hx ↦ ?_, fun y ↦ ?_⟩
  · rw [comap_apply_of_isSubdivision hsub ψ ⟨x, Γ.subset_support hσ hx⟩]
    exact hmeq x (hστ hx)
  · rw [comap_apply_of_isSubdivision hsub ψ y]
    exact hmle ⟨y.1, hsub.support_eq ▸ y.2⟩

end SupportFunction

/-- A finite toric fan `Φ` is *projective* when it is complete and admits an integral support
function that is strictly upper convex on all maximal cones. -/
def IsProjective (Φ : Fan i) : Prop :=
  Φ.IsComplete ∧ ∃ ψ : SupportFunction Φ, ψ.IsStrictlyUpperConvexOnMaximal

/-- Definitional characterization of `Φ.IsProjective`. -/
@[grind =]
theorem isProjective_iff {Φ : Fan i} :
    Φ.IsProjective ↔ Φ.IsComplete ∧ ∃ ψ : SupportFunction Φ, ψ.IsStrictlyUpperConvexOnMaximal :=
  Iff.rfl

/-- Every projective fan is complete. -/
theorem IsProjective.isComplete {Φ : Fan i} (h : Φ.IsProjective) : Φ.IsComplete := h.1

/-- Every projective fan admits a support function strictly upper convex on all maximal cones. -/
theorem IsProjective.exists_supportFunction {Φ : Fan i} (h : Φ.IsProjective) :
    ∃ ψ : SupportFunction Φ, ψ.IsStrictlyUpperConvexOnMaximal := h.2

end ProjectiveFans

section RelativeProjectivity

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The subfan `Φ|_τ` consisting of all cones of `Φ` contained in a cone `τ`. -/
noncomputable def restrictToCone (Φ : Fan i) (τ : PointedCone ℝ V) : Fan i :=
  Φ.subfan {σ | σ ∈ Φ.cones ∧ σ ≤ τ} (fun _ h ↦ h.1)
    (fun _ _ hσ hface ↦ ⟨Φ.mem_of_isFaceOf hσ.1 hface, hface.le.trans hσ.2⟩)

/-- The cones of `Φ.restrictToCone τ` are the cones of `Φ` contained in `τ`. -/
@[simp, grind =]
theorem restrictToCone_cones (Φ : Fan i) (τ : PointedCone ℝ V) :
    (Φ.restrictToCone τ).cones = {σ | σ ∈ Φ.cones ∧ σ ≤ τ} :=
  Φ.subfan_cones _ _ _

/-- For a subdivision `Φ ⪯ Ψ` and a cone `τ ∈ Ψ.cones`, the support of `Φ.restrictToCone τ` is
precisely `τ`. -/
theorem restrictToCone_support_of_isSubdivision {Φ Ψ : Fan i} (hsub : Φ.IsSubdivision Ψ)
    {τ : PointedCone ℝ V} (hτ : τ ∈ Ψ.cones) :
    (Φ.restrictToCone τ).support = (τ : Set V) := by
  ext x
  rw [Fan.mem_support, restrictToCone_cones, SetLike.mem_coe, hsub.mem_iff_exists hτ]
  simp [and_assoc]

/-- Canonical fan inclusion `Φ.restrictToCone τ → Φ`. -/
noncomputable def restrictToConeInclusion (Φ : Fan i) (τ : PointedCone ℝ V) :
    FanHom (Φ.restrictToCone τ) Φ :=
  Φ.subfanInclusion {σ | σ ∈ Φ.cones ∧ σ ≤ τ} (fun _ h ↦ h.1)
    (fun _ _ hσ hface ↦ ⟨Φ.mem_of_isFaceOf hσ.1 hface, hface.le.trans hσ.2⟩)

/-- The underlying real linear map of `Φ.restrictToConeInclusion τ` is the identity. -/
@[simp, grind =]
theorem restrictToConeInclusion_realMap (Φ : Fan i) (τ : PointedCone ℝ V) :
    (Φ.restrictToConeInclusion τ).realMap = LinearMap.id :=
  Φ.subfanInclusion_realMap _ _ _

/-- Ray-linearity criterion for strict upper bounding of a support function on a cone `σ'` outside
a cone `σ`. -/
private lemma lt_realCharacter_of_forall_rayGenerator {Φ : Fan i} {ψ : SupportFunction Φ}
    {m : N →+ ℤ} {σ σ' : PointedCone ℝ V} (hσ' : σ' ∈ Φ.cones)
    (hge : ∀ ρ : Φ.Ray, ρ.toCone ≤ ⟨σ', hσ'⟩ →
      ψ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ ≤
        Φ.lattice.realCharacter m (i (Φ.rayGenerator ρ)))
    (hlt : ∀ ρ : Φ.Ray, ρ.toCone ≤ ⟨σ', hσ'⟩ → i (Φ.rayGenerator ρ) ∉ σ →
      ψ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ <
        Φ.lattice.realCharacter m (i (Φ.rayGenerator ρ)))
    {y : V} (hyσ' : y ∈ σ') (hyσ : y ∉ σ) :
    ψ ⟨y, Φ.subset_support hσ' hyσ'⟩ < Φ.lattice.realCharacter m y := by
  obtain ⟨m', hm'⟩ := ψ.exists_character σ' hσ'
  simp only [SupportFunction.toFun_eq_coe] at hm'
  let φ : Module.Dual ℝ V := Φ.lattice.realCharacter m - Φ.lattice.realCharacter m'
  have hdiff : Φ.lattice.realCharacter m y - ψ ⟨y, Φ.subset_support hσ' hyσ'⟩ = φ y := by
    simp [φ, hm' y hyσ']
  suffices hpos : 0 < φ y by linarith
  have hy_hull : y ∈ PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ', hσ'⟩}) := by
    rwa [Φ.hull_rayGenerator_eq_cone ⟨σ', hσ'⟩]
  obtain ⟨c, hc_supp, hc_nonneg, hc_eq⟩ :=
    (PointedCone.mem_hull_image_iff_linearCombination (R := ℝ)).1 hy_hull
  have hsupp_le : ∀ ρ ∈ c.support, ρ.toCone ≤ ⟨σ', hσ'⟩ := fun ρ hρ ↦
    (Finsupp.mem_supported ℝ c).1 hc_supp hρ
  have hφ_eq : φ y = ∑ ρ ∈ c.support, c ρ * φ (i (Φ.rayGenerator ρ)) := by
    rw [← hc_eq, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp [smul_eq_mul]
  rw [hφ_eq]
  have hterm_nonneg : ∀ ρ ∈ c.support, 0 ≤ c ρ * φ (i (Φ.rayGenerator ρ)) := fun ρ hρ ↦ by
    have hρle := hsupp_le ρ hρ
    have hval := hm' (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le hρle)
    have hφρ : 0 ≤ φ (i (Φ.rayGenerator ρ)) := by
      simp only [φ, LinearMap.sub_apply, sub_nonneg, ← hval]
      exact hge ρ hρle
    exact mul_nonneg (hc_nonneg ρ) hφρ
  have hex : ∃ ρ₀ ∈ c.support, i (Φ.rayGenerator ρ₀) ∉ σ := by
    by_contra hall
    push Not at hall
    apply hyσ
    rw [← hc_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem σ fun ρ hρ ↦ σ.smul_mem (hc_nonneg ρ) (hall ρ hρ)
  obtain ⟨ρ₀, hρ₀, hρ₀σ⟩ := hex
  have hρ₀le := hsupp_le ρ₀ hρ₀
  have hcρ₀_pos : 0 < c ρ₀ := lt_of_le_of_ne (hc_nonneg ρ₀) (Finsupp.mem_support_iff.1 hρ₀).symm
  have hval₀ := hm' (i (Φ.rayGenerator ρ₀)) (Φ.rayGenerator_mem_of_le hρ₀le)
  have hφρ₀_pos : 0 < φ (i (Φ.rayGenerator ρ₀)) := by
    simp only [φ, LinearMap.sub_apply, sub_pos, ← hval₀]
    exact hlt ρ₀ hρ₀le hρ₀σ
  exact Finset.sum_pos' hterm_nonneg ⟨ρ₀, hρ₀, mul_pos hcρ₀_pos hφρ₀_pos⟩

/-- For finite-fan positive scaling, pick a single `M ≥ 1` making `M * a p + b p > 0` across a
finite index type whenever `0 < a p`. -/
private lemma exists_pos_nat_forall_mul_add_pos {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ p : ι, 0 < a p → 0 < (M : ℝ) * a p + b p := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hstep : ∀ p : ι, ∃ k : ℕ, 0 < a p → 0 < (k : ℝ) * a p + b p := fun p ↦ by
    by_cases hap : 0 < a p
    · obtain ⟨k, hk⟩ := exists_nat_gt (-b p / a p)
      refine ⟨k, fun _ ↦ ?_⟩
      have hmul := mul_lt_mul_of_pos_right hk hap
      rw [div_mul_cancel₀ _ hap.ne'] at hmul
      linarith
    · exact ⟨0, fun h ↦ (hap h).elim⟩
  choose k hk using hstep
  refine ⟨max 1 (Finset.univ.sup k), lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    fun p hap ↦ ?_⟩
  have hkp : (k p : ℝ) ≤ ((max 1 (Finset.univ.sup k) : ℕ) : ℝ) := by
    exact_mod_cast le_trans (Finset.le_sup (Finset.mem_univ p)) (le_max_right 1 _)
  have hlt := hk p hap
  have hmul : (k p : ℝ) * a p ≤ ((max 1 (Finset.univ.sup k) : ℕ) : ℝ) * a p :=
    mul_le_mul_of_nonneg_right hkp hap.le
  linarith

namespace SupportFunction

/-- An integral support function `g : SupportFunction Φ` is *relatively strictly upper convex* for
a subdivision `hsub : Φ.IsSubdivision Ψ` when, on every cone `τ ∈ Ψ.cones` and every maximal cone
`σ` of `Φ` contained in `τ`, there is an integral character `m` agreeing with `g` on `σ` and
strictly exceeding `g` on `τ \ σ`. -/
def IsRelativelyStrictlyUpperConvex {Φ Ψ : Fan i} (hsub : Φ.IsSubdivision Ψ)
    (g : SupportFunction Φ) : Prop :=
  ∀ (τ : PointedCone ℝ V) (hτ : τ ∈ Ψ.cones)
    (σ : PointedCone ℝ V) (hσ : Maximal (fun c ↦ c ∈ Φ.cones ∧ c ≤ τ) σ),
    ∃ m : N →+ ℤ,
      (∀ (x : V) (hx : x ∈ σ),
        g ⟨x, Φ.subset_support hσ.prop.1 hx⟩ = Φ.lattice.realCharacter m x) ∧
      ∀ (y : V) (hy : y ∈ τ), y ∉ σ →
        g ⟨y, hsub.support_eq ▸ Ψ.subset_support hτ hy⟩ < Φ.lattice.realCharacter m y

/-- Definitional characterization of `g.IsRelativelyStrictlyUpperConvex hsub`. -/
@[grind =]
theorem isRelativelyStrictlyUpperConvex_iff {Φ Ψ : Fan i} (hsub : Φ.IsSubdivision Ψ)
    {g : SupportFunction Φ} :
    g.IsRelativelyStrictlyUpperConvex hsub ↔
      ∀ (τ : PointedCone ℝ V) (hτ : τ ∈ Ψ.cones)
        (σ : PointedCone ℝ V) (hσ : Maximal (fun c ↦ c ∈ Φ.cones ∧ c ≤ τ) σ),
        ∃ m : N →+ ℤ,
          (∀ (x : V) (hx : x ∈ σ),
            g ⟨x, Φ.subset_support hσ.prop.1 hx⟩ = Φ.lattice.realCharacter m x) ∧
          ∀ (y : V) (hy : y ∈ τ), y ∉ σ →
            g ⟨y, hsub.support_eq ▸ Ψ.subset_support hτ hy⟩ < Φ.lattice.realCharacter m y :=
  Iff.rfl

/-- Relative strict upper convexity over `Ψ` is equivalent to strict upper convexity on maximal
cones of every cone restriction `Φ.restrictToCone τ` (`τ ∈ Ψ.cones`). -/
theorem isRelativelyStrictlyUpperConvex_iff_restrictToCone {Φ Ψ : Fan i}
    (hsub : Φ.IsSubdivision Ψ) (g : SupportFunction Φ) :
    g.IsRelativelyStrictlyUpperConvex hsub ↔
      ∀ (τ : PointedCone ℝ V) (_hτ : τ ∈ Ψ.cones),
        (SupportFunction.comap (Φ.restrictToConeInclusion τ) g).IsStrictlyUpperConvexOnMaximal := by
  constructor
  · intro hg τ hτ
    rw [isStrictlyUpperConvexOnMaximal_iff_forall_maximal]
    intro σ hσ
    have hσ' : Maximal (fun c ↦ c ∈ Φ.cones ∧ c ≤ τ) σ := by
      simpa only [restrictToCone_cones, Set.mem_ofPred_eq] using hσ
    obtain ⟨m, hmeq, hmlt⟩ := hg τ hτ σ hσ'
    refine ⟨m, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · simp only [comap_apply, restrictToConeInclusion_realMap, LinearMap.id_apply]
      exact hmeq x hx
    · have hyτ : y.1 ∈ τ :=
        (Set.ext_iff.1 (restrictToCone_support_of_isSubdivision hsub hτ) y.1).1 y.2
      simp only [comap_apply, restrictToConeInclusion_realMap, LinearMap.id_apply]
      exact hmlt y.1 hyτ hy
  · intro h τ hτ σ hσ
    have hσ' : Maximal (· ∈ (Φ.restrictToCone τ).cones) σ := by
      simpa only [restrictToCone_cones, Set.mem_ofPred_eq] using hσ
    obtain ⟨m, hmeq, hmlt⟩ := (isStrictlyUpperConvexOnMaximal_iff_forall_maximal.1 (h τ hτ)) σ hσ'
    refine ⟨m, fun x hx ↦ ?_, fun y hyτ hyσ ↦ ?_⟩
    · simpa only [comap_apply, restrictToConeInclusion_realMap, LinearMap.id_apply] using hmeq x hx
    · have hy_supp : y ∈ (Φ.restrictToCone τ).support :=
        (Set.ext_iff.1 (restrictToCone_support_of_isSubdivision hsub hτ) y).2 hyτ
      simpa only [comap_apply, restrictToConeInclusion_realMap, LinearMap.id_apply] using
        hmlt ⟨y, hy_supp⟩ hyσ

/-- Every support function on `Φ` is relatively strictly upper convex for the trivial subdivision
`Φ ⪯ Φ`. -/
theorem isRelativelyStrictlyUpperConvex_refl (Φ : Fan i) (g : SupportFunction Φ) :
    g.IsRelativelyStrictlyUpperConvex (IsSubdivision.refl Φ) := by
  intro τ hτ σ hσ
  have hσ_eq : σ = τ := le_antisymm hσ.prop.2 (hσ.le_of_ge ⟨hτ, le_rfl⟩ hσ.prop.2)
  obtain ⟨m, hm⟩ := g.exists_character σ hσ.prop.1
  simp only [toFun_eq_coe] at hm
  exact ⟨m, hm, fun y hyτ hyσ ↦ (hyσ (hσ_eq.symm ▸ hyτ)).elim⟩

/-- Positive natural multiples preserve relative strict upper convexity. -/
theorem IsRelativelyStrictlyUpperConvex.nsmul {Φ Ψ : Fan i} {hsub : Φ.IsSubdivision Ψ}
    {g : SupportFunction Φ} (hg : g.IsRelativelyStrictlyUpperConvex hsub) (k : ℕ) (hk : 0 < k) :
    (k • g).IsRelativelyStrictlyUpperConvex hsub := by
  intro τ hτ σ hσ
  obtain ⟨m, hmeq, hmlt⟩ := hg τ hτ σ hσ
  refine ⟨k • m, fun x hx ↦ by simp [hmeq x hx], fun y hyτ hyσ ↦ ?_⟩
  simp only [nsmul_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  exact mul_lt_mul_of_pos_left (hmlt y hyτ hyσ) (Nat.cast_pos.2 hk)

/-- Pointwise sums of relatively strictly upper convex support functions remain relatively strictly
upper convex. -/
theorem IsRelativelyStrictlyUpperConvex.add {Φ Ψ : Fan i} {hsub : Φ.IsSubdivision Ψ}
    {g₁ g₂ : SupportFunction Φ} (h₁ : g₁.IsRelativelyStrictlyUpperConvex hsub)
    (h₂ : g₂.IsRelativelyStrictlyUpperConvex hsub) :
    (g₁ + g₂).IsRelativelyStrictlyUpperConvex hsub := by
  intro τ hτ σ hσ
  obtain ⟨m₁, h₁eq, h₁lt⟩ := h₁ τ hτ σ hσ
  obtain ⟨m₂, h₂eq, h₂lt⟩ := h₂ τ hτ σ hσ
  refine ⟨m₁ + m₂, fun x hx ↦ by simp [h₁eq x hx, h₂eq x hx], fun y hyτ hyσ ↦ ?_⟩
  simp only [add_apply, map_add, LinearMap.add_apply]
  exact add_lt_add (h₁lt y hyτ hyσ) (h₂lt y hyτ hyσ)

/-- Adding an upper convex support function preserves relative strict upper convexity. -/
theorem IsRelativelyStrictlyUpperConvex.add_isUpperConvex {Φ Ψ : Fan i} {hsub : Φ.IsSubdivision Ψ}
    {g₁ g₂ : SupportFunction Φ} (h₁ : g₁.IsRelativelyStrictlyUpperConvex hsub)
    (h₂ : g₂.IsUpperConvex) :
    (g₁ + g₂).IsRelativelyStrictlyUpperConvex hsub := by
  intro τ hτ σ hσ
  obtain ⟨m₁, h₁eq, h₁lt⟩ := h₁ τ hτ σ hσ
  obtain ⟨m₂, h₂eq, h₂le⟩ := isUpperConvex_iff.1 h₂ σ hσ.prop.1
  refine ⟨m₁ + m₂, fun x hx ↦ by simp [h₁eq x hx, h₂eq x hx], fun y hyτ hyσ ↦ ?_⟩
  simp only [add_apply, map_add, LinearMap.add_apply]
  exact add_lt_add_of_lt_of_le (h₁lt y hyτ hyσ)
    (h₂le ⟨y, hsub.support_eq ▸ Ψ.subset_support hτ hyτ⟩)

/-- A support function that is relatively strictly upper convex for `Φ ⪯ Ψ` remains relatively
strictly upper convex over any intermediate subdivision `Φ ⪯ A ⪯ Ψ`. -/
theorem IsRelativelyStrictlyUpperConvex.of_subdivision_mid {Φ A Ψ : Fan i}
    (hΦA : Φ.IsSubdivision A) (hAΨ : A.IsSubdivision Ψ) {g : SupportFunction Φ}
    (hg : g.IsRelativelyStrictlyUpperConvex (hΦA.trans hAΨ)) :
    g.IsRelativelyStrictlyUpperConvex hΦA := by
  intro α hα σ hσ
  obtain ⟨τ, hτ, hατ⟩ := hAΨ.exists_cone_le hα
  have hfin : {c : PointedCone ℝ V | c ∈ Φ.cones ∧ c ≤ τ}.Finite :=
    Φ.finite_cones.subset fun _ hc ↦ hc.1
  obtain ⟨σ', hσσ', hσ'max⟩ := hfin.exists_le_maximal ⟨hσ.prop.1, hσ.prop.2.trans hατ⟩
  obtain ⟨α', hα', hσ'α'⟩ := hΦA.exists_cone_le hσ'max.prop.1
  have hface_inf : (σ' ⊓ α).IsFaceOf σ' := by
    have h1 : (α' ⊓ α).IsFaceOf α' := A.inf_isFaceOf_left hα' hα
    have h2 : (σ' ⊓ (α' ⊓ α)).IsFaceOf σ' := h1.inf_of_le hσ'α'
    rwa [← inf_assoc, inf_eq_left.2 hσ'α'] at h2
  have hinf_mem : σ' ⊓ α ∈ Φ.cones := Φ.mem_of_isFaceOf hσ'max.prop.1 hface_inf
  have hσ_le_inf : σ ≤ σ' ⊓ α := le_inf hσσ' hσ.prop.2
  have hinf_eq : σ' ⊓ α = σ :=
    le_antisymm (hσ.le_of_ge ⟨hinf_mem, inf_le_right⟩ hσ_le_inf) hσ_le_inf
  obtain ⟨m, hmeq, hmlt⟩ := hg τ hτ σ' hσ'max
  refine ⟨m, fun x hx ↦ hmeq x (hσσ' hx), fun y hyα hyσ ↦ ?_⟩
  have hyσ' : y ∉ σ' := fun hy' ↦ hyσ (hinf_eq ▸ ⟨hy', hyα⟩)
  exact hmlt y (hατ hyα) hyσ'

/-- Composition of relatively strictly upper convex support functions across `Φ₁ ⪯ Φ₂ ⪯ Φ₃` by
positive-integer scaling of the pulled-back support function. -/
theorem IsRelativelyStrictlyUpperConvex.exists_pos_nsmul_comap_add {Φ₁ Φ₂ Φ₃ : Fan i}
    (h₁₂ : Φ₁.IsSubdivision Φ₂) (h₂₃ : Φ₂.IsSubdivision Φ₃)
    {g₁ : SupportFunction Φ₁} {g₂ : SupportFunction Φ₂}
    (hg₁ : g₁.IsRelativelyStrictlyUpperConvex h₁₂)
    (hg₂ : g₂.IsRelativelyStrictlyUpperConvex h₂₃) :
    ∃ M : ℕ, 0 < M ∧
      (M • SupportFunction.comap h₁₂.toFanHom g₂ + g₁).IsRelativelyStrictlyUpperConvex
        (h₁₂.trans h₂₃) := by
  classical
  let g₂' : SupportFunction Φ₁ := SupportFunction.comap h₁₂.toFanHom g₂
  let h₁₃ : Φ₁.IsSubdivision Φ₃ := h₁₂.trans h₂₃
  have hdata : ∀ p : Φ₃.cones × Φ₁.cones,
      ∃ (σ₂ : PointedCone ℝ V) (m₂ m₁ : N →+ ℤ),
        Maximal (fun c ↦ c ∈ Φ₁.cones ∧ c ≤ p.1.1) p.2.1 →
          p.2.1 ≤ σ₂ ∧ σ₂ ≤ p.1.1 ∧
          (∀ x : Φ₁.support, x.1 ∈ σ₂ → g₂' x = Φ₁.lattice.realCharacter m₂ x.1) ∧
          (∀ y : Φ₁.support, y.1 ∈ p.1.1 → y.1 ∉ σ₂ →
            g₂' y < Φ₁.lattice.realCharacter m₂ y.1) ∧
          (∀ x : Φ₁.support, x.1 ∈ p.2.1 → g₁ x = Φ₁.lattice.realCharacter m₁ x.1) ∧
          (∀ y : Φ₁.support, y.1 ∈ σ₂ → y.1 ∉ p.2.1 →
            g₁ y < Φ₁.lattice.realCharacter m₁ y.1) := fun ⟨⟨τ, hτ⟩, ⟨σ₁, hσ₁⟩⟩ ↦ by
    by_cases hmax : Maximal (fun c ↦ c ∈ Φ₁.cones ∧ c ≤ τ) σ₁
    · obtain ⟨α', hα', hσ₁α'⟩ := h₁₂.exists_cone_le hσ₁
      obtain ⟨τ', hτ', hα'τ'⟩ := h₂₃.exists_cone_le hα'
      have hface_inf : (α' ⊓ τ).IsFaceOf α' := by
        have h1 : (τ' ⊓ τ).IsFaceOf τ' := Φ₃.inf_isFaceOf_left hτ' hτ
        have h2 : (α' ⊓ (τ' ⊓ τ)).IsFaceOf α' := h1.inf_of_le hα'τ'
        rwa [← inf_assoc, inf_eq_left.2 hα'τ'] at h2
      have hinf_mem : α' ⊓ τ ∈ Φ₂.cones := Φ₂.mem_of_isFaceOf hα' hface_inf
      have hfin₂ : {c : PointedCone ℝ V | c ∈ Φ₂.cones ∧ c ≤ τ}.Finite :=
        Φ₂.finite_cones.subset fun _ hc ↦ hc.1
      obtain ⟨σ₂, hinf_le, hσ₂max⟩ := hfin₂.exists_le_maximal ⟨hinf_mem, inf_le_right⟩
      have hσ₁σ₂ : σ₁ ≤ σ₂ := (le_inf hσ₁α' hmax.prop.2).trans hinf_le
      have hσ₁max₂ : Maximal (fun c ↦ c ∈ Φ₁.cones ∧ c ≤ σ₂) σ₁ :=
        ⟨⟨hσ₁, hσ₁σ₂⟩, fun c hc hle ↦ hmax.le_of_ge ⟨hc.1, hc.2.trans hσ₂max.prop.2⟩ hle⟩
      obtain ⟨m₂, hm₂eq, hm₂lt⟩ := hg₂ τ hτ σ₂ hσ₂max
      obtain ⟨m₁, hm₁eq, hm₁lt⟩ := hg₁ σ₂ hσ₂max.prop.1 σ₁ hσ₁max₂
      refine ⟨σ₂, m₂, m₁, fun _ ↦ ⟨hσ₁σ₂, hσ₂max.prop.2, ?_, ?_, ?_, ?_⟩⟩
      · intro x hx
        simpa [g₂', comap_apply_of_isSubdivision] using hm₂eq x.1 hx
      · intro y hy hyσ₂
        simpa [g₂', comap_apply_of_isSubdivision] using hm₂lt y.1 hy hyσ₂
      · intro x hx
        exact hm₁eq x.1 hx
      · intro y hy hyσ₁
        exact hm₁lt y.1 hy hyσ₁
    · exact ⟨⊥, 0, 0, fun h ↦ (hmax h).elim⟩
  choose σ₂ m₂ m₁ hspec using hdata
  let a : (Φ₃.cones × Φ₁.cones) × Φ₁.Ray → ℝ := fun ⟨p, ρ⟩ ↦
    Φ₁.lattice.realCharacter (m₂ p) (i (Φ₁.rayGenerator ρ)) -
      g₂' ⟨i (Φ₁.rayGenerator ρ), Φ₁.rayGenerator_mem_support ρ⟩
  let b : (Φ₃.cones × Φ₁.cones) × Φ₁.Ray → ℝ := fun ⟨p, ρ⟩ ↦
    Φ₁.lattice.realCharacter (m₁ p) (i (Φ₁.rayGenerator ρ)) -
      g₁ ⟨i (Φ₁.rayGenerator ρ), Φ₁.rayGenerator_mem_support ρ⟩
  obtain ⟨M, hMpos, hM⟩ := exists_pos_nat_forall_mul_add_pos a b
  refine ⟨M, hMpos, fun τ hτ σ₁ hσ₁ ↦ ?_⟩
  let p : Φ₃.cones × Φ₁.cones := (⟨τ, hτ⟩, ⟨σ₁, hσ₁.prop.1⟩)
  obtain ⟨hσ₁σ₂, hσ₂τ, hm₂eq, hm₂lt, hm₁eq, hm₁lt⟩ := hspec p hσ₁
  refine ⟨M • m₂ p + m₁ p, fun x hx ↦ ?_, fun y hyτ hyσ₁ ↦ ?_⟩
  · simp only [add_apply, nsmul_apply, map_add, map_nsmul, LinearMap.add_apply,
      LinearMap.smul_apply, nsmul_eq_mul]
    have h2 : g₂' ⟨x, Φ₁.subset_support hσ₁.prop.1 hx⟩ = Φ₁.lattice.realCharacter (m₂ p) x :=
      hm₂eq ⟨x, Φ₁.subset_support hσ₁.prop.1 hx⟩ (hσ₁σ₂ hx)
    have h1 : g₁ ⟨x, Φ₁.subset_support hσ₁.prop.1 hx⟩ = Φ₁.lattice.realCharacter (m₁ p) x :=
      hm₁eq ⟨x, Φ₁.subset_support hσ₁.prop.1 hx⟩ hx
    rw [h2, h1]
  · obtain ⟨σ₁', hσ₁', hσ₁'τ, hyσ₁'⟩ := h₁₃.exists_mem_cone hτ hyτ
    refine lt_realCharacter_of_forall_rayGenerator (ψ := M • g₂' + g₁) (m := M • m₂ p + m₁ p)
      (σ := σ₁) hσ₁' ?_ ?_ hyσ₁' hyσ₁
    · intro ρ hρ
      let r : Φ₁.support := ⟨i (Φ₁.rayGenerator ρ), Φ₁.rayGenerator_mem_support ρ⟩
      have hρτ : r.1 ∈ τ := hσ₁'τ (Φ₁.rayGenerator_mem_of_le hρ)
      simp only [add_apply, nsmul_apply, map_add, map_nsmul, LinearMap.add_apply,
        LinearMap.smul_apply, nsmul_eq_mul]
      by_cases hρσ₂ : r.1 ∈ σ₂ p
      · have h2 := hm₂eq r hρσ₂
        rw [h2]
        by_cases hρσ₁ : r.1 ∈ σ₁
        · rw [hm₁eq r hρσ₁]
        · exact (add_lt_add_of_le_of_lt le_rfl (hm₁lt r hρσ₂ hρσ₁)).le
      · have ha_pos : 0 < a (p, ρ) := sub_pos.2 (hm₂lt r hρτ hρσ₂)
        have hpos := hM (p, ρ) ha_pos
        dsimp only [a, b] at hpos
        linarith
    · intro ρ hρ hρσ₁
      let r : Φ₁.support := ⟨i (Φ₁.rayGenerator ρ), Φ₁.rayGenerator_mem_support ρ⟩
      have hρτ : r.1 ∈ τ := hσ₁'τ (Φ₁.rayGenerator_mem_of_le hρ)
      simp only [add_apply, nsmul_apply, map_add, map_nsmul, LinearMap.add_apply,
        LinearMap.smul_apply, nsmul_eq_mul]
      by_cases hρσ₂ : r.1 ∈ σ₂ p
      · rw [hm₂eq r hρσ₂]
        exact add_lt_add_of_le_of_lt le_rfl (hm₁lt r hρσ₂ hρσ₁)
      · have ha_pos : 0 < a (p, ρ) := sub_pos.2 (hm₂lt r hρτ hρσ₂)
        have hpos := hM (p, ρ) ha_pos
        dsimp only [a, b] at hpos
        linarith

/-- Positive-integer scaling of a maximal strictly upper convex support function on `A` plus a
relatively strictly upper convex support function on a subdivision `Φ ⪯ A` is strictly upper convex
on maximal cones of `Φ`. -/
theorem IsRelativelyStrictlyUpperConvex.exists_pos_nsmul_comap_add_isStrictlyUpperConvexOnMaximal
    {Φ A : Fan i} (hΦA : Φ.IsSubdivision A) {h : SupportFunction A} {g : SupportFunction Φ}
    (hh : h.IsStrictlyUpperConvexOnMaximal) (hg : g.IsRelativelyStrictlyUpperConvex hΦA) :
    ∃ M : ℕ, 0 < M ∧
      (M • SupportFunction.comap hΦA.toFanHom h + g).IsStrictlyUpperConvexOnMaximal := by
  classical
  let h' : SupportFunction Φ := SupportFunction.comap hΦA.toFanHom h
  have hdata : ∀ σ : Φ.cones,
      ∃ (α : PointedCone ℝ V) (mh mg : N →+ ℤ),
        Maximal (· ∈ Φ.cones) σ.1 →
          σ.1 ≤ α ∧
          (∀ x : Φ.support, x.1 ∈ α → h' x = Φ.lattice.realCharacter mh x.1) ∧
          (∀ y : Φ.support, y.1 ∉ α → h' y < Φ.lattice.realCharacter mh y.1) ∧
          (∀ x : Φ.support, x.1 ∈ σ.1 → g x = Φ.lattice.realCharacter mg x.1) ∧
          (∀ y : Φ.support, y.1 ∈ α → y.1 ∉ σ.1 →
            g y < Φ.lattice.realCharacter mg y.1) := by
    intro ⟨σ, hσ⟩
    by_cases hmax : Maximal (· ∈ Φ.cones) σ
    · obtain ⟨α₀, hα₀, hσα₀⟩ := hΦA.exists_cone_le hσ
      obtain ⟨α, hα₀α, hαmax⟩ := A.finite_cones.exists_le_maximal hα₀
      have hσα : σ ≤ α := hσα₀.trans hα₀α
      have hσmax_α : Maximal (fun c ↦ c ∈ Φ.cones ∧ c ≤ α) σ :=
        ⟨⟨hσ, hσα⟩, fun c hc hle ↦ hmax.le_of_ge hc.1 hle⟩
      obtain ⟨mh, hmheq, hmhlt⟩ := (isStrictlyUpperConvexOnMaximal_iff.1 hh).2 α hαmax
      obtain ⟨mg, hmgeq, hmglt⟩ := hg α hαmax.prop σ hσmax_α
      refine ⟨α, mh, mg, fun _ ↦ ⟨hσα, ?_, ?_, ?_, ?_⟩⟩
      · intro x hx
        simpa [h', comap_apply_of_isSubdivision] using hmheq x.1 hx
      · intro y hyα
        simpa [h', comap_apply_of_isSubdivision] using
          hmhlt ⟨y.1, hΦA.support_eq ▸ y.2⟩ hyα
      · intro x hx
        exact hmgeq x.1 hx
      · intro y hyα hyσ
        exact hmglt y.1 hyα hyσ
    · exact ⟨⊥, 0, 0, fun h' ↦ (hmax h').elim⟩
  choose α mh mg hspec using hdata
  let a : Φ.cones × Φ.Ray → ℝ := fun ⟨σ, ρ⟩ ↦
    Φ.lattice.realCharacter (mh σ) (i (Φ.rayGenerator ρ)) -
      h' ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩
  let b : Φ.cones × Φ.Ray → ℝ := fun ⟨σ, ρ⟩ ↦
    Φ.lattice.realCharacter (mg σ) (i (Φ.rayGenerator ρ)) -
      g ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩
  obtain ⟨M, hMpos, hM⟩ := exists_pos_nat_forall_mul_add_pos a b
  refine ⟨M, hMpos, isStrictlyUpperConvexOnMaximal_iff_forall_maximal.2 fun σ hσ ↦ ?_⟩
  let σc : Φ.cones := ⟨σ, hσ.prop⟩
  obtain ⟨hσα, hmheq, hmhlt, hmgeq, hmglt⟩ := hspec σc hσ
  refine ⟨M • mh σc + mg σc, fun x hx ↦ ?_, fun y hyσ ↦ ?_⟩
  · simp only [add_apply, nsmul_apply, map_add, map_nsmul, LinearMap.add_apply,
      LinearMap.smul_apply, nsmul_eq_mul]
    rw [hmheq ⟨x, Φ.subset_support hσ.prop hx⟩ (hσα hx),
      hmgeq ⟨x, Φ.subset_support hσ.prop hx⟩ hx]
  · obtain ⟨σ', hσ', hyσ'⟩ := Φ.mem_support.1 y.2
    refine lt_realCharacter_of_forall_rayGenerator (ψ := M • h' + g) (m := M • mh σc + mg σc)
      (σ := σ) hσ' ?_ ?_ hyσ' hyσ
    · intro ρ _
      let r : Φ.support := ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩
      simp only [add_apply, nsmul_apply, map_add, map_nsmul, LinearMap.add_apply,
        LinearMap.smul_apply, nsmul_eq_mul]
      by_cases hρα : r.1 ∈ α σc
      · rw [hmheq r hρα]
        by_cases hρσ : r.1 ∈ σ
        · rw [hmgeq r hρσ]
        · exact (add_lt_add_of_le_of_lt le_rfl (hmglt r hρα hρσ)).le
      · have ha_pos : 0 < a (σc, ρ) := sub_pos.2 (hmhlt r hρα)
        have hpos := hM (σc, ρ) ha_pos
        dsimp only [a, b] at hpos
        linarith
    · intro ρ _ hρσ
      let r : Φ.support := ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩
      simp only [add_apply, nsmul_apply, map_add, map_nsmul, LinearMap.add_apply,
        LinearMap.smul_apply, nsmul_eq_mul]
      by_cases hρα : r.1 ∈ α σc
      · rw [hmheq r hρα]
        exact add_lt_add_of_le_of_lt le_rfl (hmglt r hρα hρσ)
      · have ha_pos : 0 < a (σc, ρ) := sub_pos.2 (hmhlt r hρα)
        have hpos := hM (σc, ρ) ha_pos
        dsimp only [a, b] at hpos
        linarith

end SupportFunction

/-- A fan `Φ` is *relatively projective* over `Ψ` when `Φ` subdivides `Ψ` and admits an integral
support function that is relatively strictly upper convex for the subdivision. -/
def IsRelativelyProjective (Φ Ψ : Fan i) : Prop :=
  ∃ hsub : Φ.IsSubdivision Ψ, ∃ g : SupportFunction Φ, g.IsRelativelyStrictlyUpperConvex hsub

/-- Definitional unfolding of `Φ.IsRelativelyProjective Ψ`. -/
theorem isRelativelyProjective_def (Φ Ψ : Fan i) :
    Φ.IsRelativelyProjective Ψ =
      (∃ hsub : Φ.IsSubdivision Ψ, ∃ g : SupportFunction Φ,
        g.IsRelativelyStrictlyUpperConvex hsub) := (rfl)

/-- Definitional characterization of `Φ.IsRelativelyProjective Ψ`. -/
@[grind =]
theorem isRelativelyProjective_iff {Φ Ψ : Fan i} :
    Φ.IsRelativelyProjective Ψ ↔
      ∃ hsub : Φ.IsSubdivision Ψ, ∃ g : SupportFunction Φ,
        g.IsRelativelyStrictlyUpperConvex hsub := Iff.rfl

/-- Every relatively projective morphism of fans is a subdivision. -/
theorem IsRelativelyProjective.isSubdivision {Φ Ψ : Fan i} (h : Φ.IsRelativelyProjective Ψ) :
    Φ.IsSubdivision Ψ := h.1

/-- Every fan is relatively projective over itself. -/
theorem IsRelativelyProjective.refl (Φ : Fan i) : Φ.IsRelativelyProjective Φ :=
  ⟨IsSubdivision.refl Φ, 0, SupportFunction.isRelativelyStrictlyUpperConvex_refl Φ 0⟩

/-- Relative projectivity of `Φ ⪯ Ψ` descends to any intermediate fan `Φ ⪯ A ⪯ Ψ`. -/
theorem IsRelativelyProjective.of_subdivision_mid {Φ A Ψ : Fan i}
    (hΦA : Φ.IsSubdivision A) (hAΨ : A.IsSubdivision Ψ) (hΦΨ : Φ.IsRelativelyProjective Ψ) :
    Φ.IsRelativelyProjective A := by
  obtain ⟨_, g, hg⟩ := hΦΨ
  exact ⟨hΦA, g, hg.of_subdivision_mid hΦA hAΨ⟩

/-- Composition of relatively projective subdivisions is relatively projective. -/
theorem IsRelativelyProjective.trans {Φ₁ Φ₂ Φ₃ : Fan i}
    (h₁₂ : Φ₁.IsRelativelyProjective Φ₂) (h₂₃ : Φ₂.IsRelativelyProjective Φ₃) :
    Φ₁.IsRelativelyProjective Φ₃ := by
  obtain ⟨hsub₁₂, g₁, hg₁⟩ := h₁₂
  obtain ⟨hsub₂₃, g₂, hg₂⟩ := h₂₃
  obtain ⟨M, -, hM⟩ := hg₁.exists_pos_nsmul_comap_add hsub₁₂ hsub₂₃ hg₂
  exact ⟨hsub₁₂.trans hsub₂₃, _, hM⟩

/-- A relatively projective subdivision of a projective fan is projective. -/
theorem isProjective_of_isRelativelyProjective {Φ A : Fan i}
    (hΦA : Φ.IsRelativelyProjective A) (hA : A.IsProjective) : Φ.IsProjective := by
  obtain ⟨hsub, g, hg⟩ := hΦA
  obtain ⟨h, hh⟩ := hA.exists_supportFunction
  obtain ⟨M, -, hM⟩ := hg.exists_pos_nsmul_comap_add_isStrictlyUpperConvexOnMaximal hsub hh
  exact ⟨hsub.isComplete_iff.2 hA.isComplete, _, hM⟩

/-- Sandwich projectivity theorem (explicit support-function form): if `Φ ⪯ A ⪯ Ψ`, `A` is
projective, and `g` on `Φ` is relatively strictly upper convex over `Ψ`, then `Φ` is projective. -/
theorem isProjective_of_isSubdivision_of_isRelativelyStrictlyUpperConvex {Φ A Ψ : Fan i}
    (hA : A.IsProjective) (hΦA : Φ.IsSubdivision A) (hAΨ : A.IsSubdivision Ψ)
    {g : SupportFunction Φ} (hg : g.IsRelativelyStrictlyUpperConvex (hΦA.trans hAΨ)) :
    Φ.IsProjective :=
  isProjective_of_isRelativelyProjective ⟨hΦA, g, hg.of_subdivision_mid hΦA hAΨ⟩ hA

/-- Sandwich projectivity theorem: if `Φ ⪯ A ⪯ Ψ`, `A` is projective, and `Φ` is relatively
projective over `Ψ`, then `Φ` is projective. -/
theorem isProjective_of_isSubdivision_of_isRelativelyProjective {Φ A Ψ : Fan i}
    (hA : A.IsProjective) (hΦA : Φ.IsSubdivision A) (hAΨ : A.IsSubdivision Ψ)
    (hΦΨ : Φ.IsRelativelyProjective Ψ) : Φ.IsProjective :=
  isProjective_of_isRelativelyProjective (hΦΨ.of_subdivision_mid hΦA hAΨ) hA

end RelativeProjectivity

section StarSubdivisionProjectivity

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The integral support function associated with `-E_σ`, the negative exceptional prime divisor of
the regular star subdivision `Φ.starSubdivisionAlong hΦ hσ`. It takes value `1` on the barycenter
ray generator and `0` on all other rays. -/
noncomputable def starSubdivisionExceptionalSupport (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    SupportFunction (Φ.starSubdivisionAlong hΦ hσ) :=
  ((Φ.starSubdivisionAlong hΦ hσ).supportFunctionEquivDivisor
    (Φ.isRegular_starSubdivisionAlong hΦ hσ)).symm
    (-(Φ.starSubdivisionAlong hΦ hσ).primeDivisor (Φ.starSubdivisionAlongRay hΦ hσ hσ0))

/-- Definitional unfolding of `Φ.starSubdivisionExceptionalSupport hΦ hσ hσ0`. -/
theorem starSubdivisionExceptionalSupport_def (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    Φ.starSubdivisionExceptionalSupport hΦ hσ hσ0 =
      ((Φ.starSubdivisionAlong hΦ hσ).supportFunctionEquivDivisor
        (Φ.isRegular_starSubdivisionAlong hΦ hσ)).symm
        (-(Φ.starSubdivisionAlong hΦ hσ).primeDivisor (Φ.starSubdivisionAlongRay hΦ hσ hσ0)) :=
  (rfl)

/-- `starSubdivisionExceptionalSupport` takes value `1` on the distinguished barycenter ray. -/
theorem starSubdivisionExceptionalSupport_apply_starSubdivisionAlongRay (Φ : Fan i)
    (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    Φ.starSubdivisionExceptionalSupport hΦ hσ hσ0
      ⟨i ((Φ.starSubdivisionAlong hΦ hσ).rayGenerator (Φ.starSubdivisionAlongRay hΦ hσ hσ0)),
        (Φ.starSubdivisionAlong hΦ hσ).rayGenerator_mem_support _⟩ = 1 := by
  rw [starSubdivisionExceptionalSupport_def, supportFunctionEquivDivisor_symm_apply_rayGenerator]
  simp

/-- `starSubdivisionExceptionalSupport` vanishes on every ray distinct from the distinguished
barycenter ray. -/
theorem starSubdivisionExceptionalSupport_apply_of_ne (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥)
    {ρ' : (Φ.starSubdivisionAlong hΦ hσ).Ray}
    (hρ' : ρ' ≠ Φ.starSubdivisionAlongRay hΦ hσ hσ0) :
    Φ.starSubdivisionExceptionalSupport hΦ hσ hσ0
      ⟨i ((Φ.starSubdivisionAlong hΦ hσ).rayGenerator ρ'),
        (Φ.starSubdivisionAlong hΦ hσ).rayGenerator_mem_support ρ'⟩ = 0 := by
  rw [starSubdivisionExceptionalSupport_def, supportFunctionEquivDivisor_symm_apply_rayGenerator]
  simp [(Φ.starSubdivisionAlong hΦ hσ).primeDivisor_apply_of_ne hρ']

/-- When `σ ≤ τ`, the cones of `Φ.starSubdivisionAlong hΦ hσ` contained in `τ` are precisely the
cones of the local star subdivision of `τ` along the face `σ`. -/
private lemma mem_starSubdivisionAlong_cones_and_le_iff (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ τ C : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hτ : τ ∈ Φ.cones) (hστ : σ ≤ τ) :
    (C ∈ (Φ.starSubdivisionAlong hΦ hσ).cones ∧ C ≤ τ) ↔
      C ∈ (starSubdivision Φ.lattice
        (ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg)
        (Φ.isRegular_iff.1 hΦ τ hτ)).cones := by
  let A := ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg
  let hτreg := Φ.isRegular_iff.1 hΦ τ hτ
  constructor
  · rintro ⟨hCΨ, hCτ⟩
    rcases (Φ.mem_starSubdivisionAlong_cones hΦ hσ).1 hCΨ with
      ⟨hCΦ, hσC⟩ | ⟨τ', hτ', hστ', hCstar⟩
    · have hCface : C.IsFaceOf τ := Φ.isFaceOf_of_le hτ hCΦ hCτ
      refine mem_starSubdivision_cones_of_isFaceOf Φ.lattice A hτreg hCface ?_
      by_contra hall
      push Not at hall
      apply hσC
      rw [← (Φ.isToricCone hσ).hull_primitiveGenerator Φ.lattice]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
      let r' : ToricRay τ := ToricRay.faceEmbedding (Φ.isFaceOf_of_le hτ hσ hστ) r
      have hr'A : r' ∈ A := by
        rw [ToricRay.mem_faceFinset, ToricRay.toPointedCone_faceEmbedding]
        exact r.1.isFaceOf.le
      have hmem : i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r) ∈ r'.toPointedCone := by
        rw [ToricRay.toPointedCone_faceEmbedding]
        exact primitiveGenerator_mem Φ.lattice (Φ.isToricCone hσ) r
      exact hall r' hr'A hmem
    · have hinf_mem : τ ⊓ τ' ∈ Φ.cones := Φ.inf_mem hτ hτ'
      have hface_left : (τ ⊓ τ').IsFaceOf τ := Φ.inf_isFaceOf_left hτ hτ'
      have hface_right : (τ ⊓ τ').IsFaceOf τ' := Φ.inf_isFaceOf_right hτ hτ'
      have hσ_inf : σ ≤ τ ⊓ τ' := le_inf hστ hστ'
      have hC_inf : C ⊓ (τ ⊓ τ') = C := inf_eq_left.2
        (le_inf hCτ (le_of_mem_starSubdivision_cones _ _ _ hCstar))
      let B := ToricRay.faceFinset (Φ.isFaceOf_of_le hinf_mem hσ hσ_inf) (Φ.isToricCone hσ).fg
      have hA_eq : A = B.map (ToricRay.faceEmbedding hface_left) :=
        ToricRay.faceFinset_eq_map hface_left (Φ.isFaceOf_of_le hinf_mem hσ hσ_inf)
          (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg
      have hA'_eq : ToricRay.faceFinset (Φ.isFaceOf_of_le hτ' hσ hστ') (Φ.isToricCone hσ).fg =
          B.map (ToricRay.faceEmbedding hface_right) :=
        ToricRay.faceFinset_eq_map hface_right (Φ.isFaceOf_of_le hinf_mem hσ hσ_inf)
          (Φ.isFaceOf_of_le hτ' hσ hστ') (Φ.isToricCone hσ).fg
      rw [hA'_eq] at hCstar
      have hC_in_B := inf_mem_starSubdivision_cones Φ.lattice (Φ.isRegular_iff.1 hΦ τ' hτ')
        hface_right B hCstar
      rw [hC_inf] at hC_in_B
      change C ∈ (starSubdivision Φ.lattice A hτreg).cones
      rw [hA_eq]
      exact mem_starSubdivision_cones_map_faceEmbedding Φ.lattice hτreg hface_left B hC_in_B
  · intro hCstar
    exact ⟨(Φ.mem_starSubdivisionAlong_cones hΦ hσ).2 (Or.inr ⟨τ, hτ, hστ, hCstar⟩),
      le_of_mem_starSubdivision_cones Φ.lattice A hτreg hCstar⟩

/-- The negative exceptional support function `Φ.starSubdivisionExceptionalSupport hΦ hσ hσ0` is
relatively strictly upper convex for the star subdivision `Φ.starSubdivisionAlong hΦ hσ ⪯ Φ`. -/
theorem isRelativelyStrictlyUpperConvex_starSubdivisionExceptionalSupport (Φ : Fan i)
    (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    (Φ.starSubdivisionExceptionalSupport hΦ hσ hσ0).IsRelativelyStrictlyUpperConvex
      (Φ.starSubdivisionAlong_isSubdivision hΦ hσ hσ0) := by
  classical
  have hcard1 : 1 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} := Φ.one_le_card_rays_le hσ hσ0
  rcases eq_or_lt_of_le hcard1 with h1 | hgt1
  · have hΨ_eq : Φ.starSubdivisionAlong hΦ hσ = Φ :=
      Φ.starSubdivisionAlong_eq_self_of_card_rays_eq_one hΦ hσ h1.symm
    let g := Φ.starSubdivisionExceptionalSupport hΦ hσ hσ0
    intro τ hτ C hC
    have hτΨ : τ ∈ (Φ.starSubdivisionAlong hΦ hσ).cones := hΨ_eq.symm ▸ hτ
    have hC_eq : C = τ := le_antisymm hC.prop.2 (hC.le_of_ge ⟨hτΨ, le_rfl⟩ hC.prop.2)
    obtain ⟨m, hm⟩ := g.exists_character C hC.prop.1
    simp only [SupportFunction.toFun_eq_coe] at hm
    exact ⟨m, hm, fun y hyτ hyC ↦ (hyC (hC_eq.symm ▸ hyτ)).elim⟩
  · have hcard2 : 2 ≤ Nat.card {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} := hgt1
    let Ψ := Φ.starSubdivisionAlong hΦ hσ
    let g := Φ.starSubdivisionExceptionalSupport hΦ hσ hσ0
    let hsub := Φ.starSubdivisionAlong_isSubdivision hΦ hσ hσ0
    intro τ hτ C hC
    by_cases hστ : σ ≤ τ
    · let A := ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg
      let hτreg : IsRegularCone i τ := Φ.isRegular_iff.1 hΦ τ hτ
      have hCstar : C ∈ (starSubdivision Φ.lattice A hτreg).cones :=
        (mem_starSubdivisionAlong_cones_and_le_iff Φ hΦ hσ hτ hστ).1 hC.prop
      obtain ⟨S, ⟨ρ₀, hρ₀A, hρ₀S⟩, hCS⟩ := (mem_starSubdivision_cones _ _ _).1 hCstar
      have hT_mem : starSubdivisionCone Φ.lattice A hτreg.toIsToricCone ({some ρ₀}ᶜ) ∈
          (starSubdivision Φ.lattice A hτreg).cones :=
        (mem_starSubdivision_cones _ _ _).2 ⟨{some ρ₀}ᶜ, ⟨ρ₀, hρ₀A, by simp⟩, rfl⟩
      have hC_le_T : C ≤ starSubdivisionCone Φ.lattice A hτreg.toIsToricCone ({some ρ₀}ᶜ) := by
        rw [← hCS]
        exact starSubdivisionCone_mono _ _ _ fun k hk hkeq ↦ hρ₀S (hkeq ▸ hk)
      have hC_eq : C = starSubdivisionCone Φ.lattice A hτreg.toIsToricCone ({some ρ₀}ᶜ) :=
        le_antisymm hC_le_T (hC.le_of_ge
          ((mem_starSubdivisionAlong_cones_and_le_iff Φ hΦ hσ hτ hστ).2 hT_mem) hC_le_T)
      obtain ⟨l, b, hb⟩ := hτreg.exists_basis_sum
      have hbu : ∀ r : ToricRay τ,
          b (Sum.inl r) = primitiveGenerator Φ.lattice (Φ.isToricCone hτ) r :=
        fun r ↦ (hb r).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hτ)
      let m : N →+ ℤ := (b.coord (Sum.inl ρ₀)).toAddMonoidHom
      have hm_some : ∀ r : ToricRay τ,
          m (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone (some r)) =
            if r = ρ₀ then 1 else 0 := fun r ↦ by
        rw [starSubdivisionGenerator_some, ← hbu r]
        change b.coord (Sum.inl ρ₀) (b (Sum.inl r)) = _
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        simp [eq_comm]
      have hm_none :
          m (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone none) = 1 := by
        rw [starSubdivisionGenerator_none, map_sum]
        have hterm : ∀ r : ToricRay τ,
            m (primitiveGenerator Φ.lattice (Φ.isToricCone hτ) r) =
              if r = ρ₀ then 1 else 0 := fun r ↦ by
          simpa only [starSubdivisionGenerator_some] using hm_some r
        simp [hterm, hρ₀A]
      have hgen_none_eq :
          starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone none =
            Ψ.rayGenerator (Φ.starSubdivisionAlongRay hΦ hσ hσ0) := by
        rw [Φ.rayGenerator_starSubdivisionAlongRay hΦ hσ hσ0, Φ.barycenterVector_def hσ]
        have hA_map : A = (ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ)
            (Φ.isToricCone hσ).fg).map (ToricRay.faceEmbedding (Φ.isFaceOf_of_le hτ hσ hστ)) :=
          ToricRay.faceFinset_eq_map (Φ.isFaceOf_of_le hτ hσ hστ) (PointedCone.IsFaceOf.refl σ)
            (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg
        rw [starSubdivisionGenerator_none, hA_map, Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact primitiveGenerator_faceEmbedding Φ.lattice (Φ.isToricCone hτ)
          (Φ.isFaceOf_of_le hτ hσ hστ) r
      have hg_none : g ⟨i (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone none),
          hsub.support_eq ▸ Φ.subset_support hτ (starSubdivisionGenerator_mem _ _ _ none)⟩ = 1 := by
        convert Φ.starSubdivisionExceptionalSupport_apply_starSubdivisionAlongRay hΦ hσ hσ0 using 2
        exact Subtype.ext (congrArg i hgen_none_eq)
      have hg_some : ∀ r : ToricRay τ,
          g ⟨i (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone (some r)),
            hsub.support_eq ▸ Φ.subset_support hτ (starSubdivisionGenerator_mem _ _ _ (some r))⟩ =
            0 := fun r ↦ by
        let ρ_old : Φ.Ray := Ray.ofToricRay Φ ⟨τ, hτ⟩ r
        let ρ' : Ψ.Ray := Φ.oldRayEmbedding hΦ hσ hcard2 ρ_old
        have hgen_r : starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone (some r) =
            Ψ.rayGenerator ρ' := by
          rw [starSubdivisionGenerator_some, Φ.rayGenerator_oldRayEmbedding hΦ hσ hcard2 ρ_old,
            Φ.rayGenerator_ofToricRay ⟨τ, hτ⟩ r]
        have hne : ρ' ≠ Φ.starSubdivisionAlongRay hΦ hσ hσ0 :=
          Φ.oldRayEmbedding_ne_starSubdivisionAlongRay hΦ hσ hcard2 ρ_old
        convert Φ.starSubdivisionExceptionalSupport_apply_of_ne hΦ hσ hσ0 hne using 2
        exact Subtype.ext (congrArg i hgen_r)
      refine ⟨m, ?_, ?_⟩
      · intro x hxC
        obtain ⟨mC, hmC⟩ := g.exists_character C hC.prop.1
        simp only [SupportFunction.toFun_eq_coe] at hmC
        change g ⟨x, Ψ.subset_support hC.prop.1 hxC⟩ = Φ.lattice.realCharacter m x
        rw [hmC x hxC]
        have hker : i '' (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone ''
            ({some ρ₀}ᶜ : Set (Option (ToricRay τ)))) ⊆
            LinearMap.ker (Φ.lattice.realCharacter mC - Φ.lattice.realCharacter m) := by
          rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
          have hmemC : i (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone k) ∈ C := by
            rw [hC_eq, starSubdivisionCone_def]
            exact PointedCone.subset_hull (R := ℝ) ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          rw [← hmC _ hmemC, Φ.lattice.realCharacter_apply]
          cases k with
          | none => rw [hg_none, hm_none]; norm_num
          | some r =>
            have hrne : r ≠ ρ₀ := fun h ↦ hk (by simp [h])
            simp only [hg_some r, hm_some r, hrne, ↓reduceIte, Int.cast_zero]
        have hx_hull : x ∈ PointedCone.hull ℝ
            (i '' (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone ''
              ({some ρ₀}ᶜ : Set (Option (ToricRay τ))))) := by
          rwa [← starSubdivisionCone_def, ← hC_eq]
        exact sub_eq_zero.1 (Submodule.span_le.2 hker (PointedCone.hull_le_span ℝ _ hx_hull))
      · intro y hyτ hyC
        have _ := ToricRay.finite_of_fg hτreg.fg
        let _ : Fintype (ToricRay τ) := Fintype.ofFinite (ToricRay τ)
        obtain ⟨C', hC'Ψ, hC'τ, hyC'⟩ := hsub.exists_mem_cone hτ hyτ
        have hC'star : C' ∈ (starSubdivision Φ.lattice A hτreg).cones :=
          (mem_starSubdivisionAlong_cones_and_le_iff Φ hΦ hσ hτ hστ).1 ⟨hC'Ψ, hC'τ⟩
        obtain ⟨S', -, hC'S'⟩ := (mem_starSubdivision_cones _ _ _).1 hC'star
        rw [← hC'S'] at hyC'
        obtain ⟨c, hcS', hc0, hcy⟩ := (mem_starSubdivisionCone_iff Φ.lattice A _).1 hyC'
        have hcρ₀_pos : 0 < c (some ρ₀) := by
          refine lt_of_le_of_ne (hc0 (some ρ₀)) fun h0 ↦ hyC ?_
          rw [hC_eq]
          refine (mem_starSubdivisionCone_iff Φ.lattice A _).2 ⟨c, fun k hk ↦ ?_, hc0, hcy⟩
          have hk' : k = some ρ₀ := by simpa using hk
          exact hk' ▸ h0.symm
        obtain ⟨mC', hmC'⟩ := g.exists_character C' hC'Ψ
        simp only [SupportFunction.toFun_eq_coe] at hmC'
        have hdiff : Φ.lattice.realCharacter m y -
            g ⟨y, hsub.support_eq ▸ Φ.subset_support hτ hyτ⟩ = c (some ρ₀) := by
          have hyC'' : y ∈ C' := hC'S' ▸ hyC'
          have hgy : g ⟨y, hsub.support_eq ▸ Φ.subset_support hτ hyτ⟩ =
              Φ.lattice.realCharacter mC' y := by
            convert hmC' y hyC''
          rw [hgy]
          rw [← hcy, map_sum, map_sum, ← Finset.sum_sub_distrib]
          have hterm : ∀ k : Option (ToricRay τ),
              Φ.lattice.realCharacter m
                  (c k • i (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone k)) -
                Φ.lattice.realCharacter mC'
                  (c k • i (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone k)) =
                if k = some ρ₀ then c (some ρ₀) else 0 := fun k ↦ by
            by_cases hkS' : k ∈ S'
            · have hk_mem :
                  i (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone k) ∈ C' := by
                rw [← hC'S', starSubdivisionCone_def]
                exact PointedCone.subset_hull (R := ℝ) ⟨_, ⟨k, hkS', rfl⟩, rfl⟩
              have hgk : g ⟨i (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone k),
                  hsub.support_eq ▸ Φ.subset_support hτ
                    (starSubdivisionGenerator_mem _ _ _ k)⟩ =
                  Φ.lattice.realCharacter mC'
                    (i (starSubdivisionGenerator Φ.lattice A hτreg.toIsToricCone k)) := by
                convert hmC' _ hk_mem
              rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub,
                ← hgk, Φ.lattice.realCharacter_apply]
              cases k with
              | none => rw [hm_none, hg_none]; simp
              | some r =>
                by_cases hr : r = ρ₀
                · subst hr; rw [hm_some, hg_some]; simp
                · rw [hm_some, hg_some]; simp [hr]
            · have hck : c k = 0 := hcS' k hkS'
              by_cases hk0 : k = some ρ₀
              · subst hk0; simp [hck]
              · simp [hck, hk0]
          rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
          simp
        linarith
    · have hτΨ : τ ∈ Ψ.cones := Φ.mem_starSubdivisionAlong_cones_of_not_le hΦ hσ hτ hστ
      have hC_eq : C = τ := le_antisymm hC.prop.2 (hC.le_of_ge ⟨hτΨ, le_rfl⟩ hC.prop.2)
      obtain ⟨m, hm⟩ := g.exists_character C hC.prop.1
      simp only [SupportFunction.toFun_eq_coe] at hm
      exact ⟨m, hm, fun y hyτ hyC ↦ (hyC (hC_eq.symm ▸ hyτ)).elim⟩

/-- Every regular star subdivision along a nonzero cone is relatively projective. -/
theorem isRelativelyProjective_starSubdivisionAlong (Φ : Fan i) (hΦ : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    (Φ.starSubdivisionAlong hΦ hσ).IsRelativelyProjective Φ :=
  ⟨Φ.starSubdivisionAlong_isSubdivision hΦ hσ hσ0,
    Φ.starSubdivisionExceptionalSupport hΦ hσ hσ0,
    Φ.isRelativelyStrictlyUpperConvex_starSubdivisionExceptionalSupport hΦ hσ hσ0⟩

/-- Regular star subdivision along any nonzero cone preserves projectivity. -/
theorem isProjective_starSubdivisionAlong {Φ : Fan i} (hΦ : Φ.IsRegular) (hproj : Φ.IsProjective)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hσ0 : σ ≠ ⊥) :
    (Φ.starSubdivisionAlong hΦ hσ).IsProjective :=
  isProjective_of_isRelativelyProjective
    (Φ.isRelativelyProjective_starSubdivisionAlong hΦ hσ hσ0) hproj

end StarSubdivisionProjectivity

section ConcreteWitnesses

/-- The fan of the projective line `ℙ¹` is projective. -/
theorem isProjective_projectiveLineFan : projectiveLineFan.IsProjective := by
  refine ⟨isComplete_projectiveLineFan, ?_⟩
  let e := projectiveLineFan.supportFunctionEquivDivisor isRegular_projectiveLineFan
  refine ⟨e.symm (projectiveLineFan.primeDivisor projectiveLinePosRay), ?_⟩
  rw [isStrictlyUpperConvexOnMaximal_projectiveLineFan_iff,
    projectiveLineFan.divisorOfSupportFunction_supportFunctionEquivDivisor_symm,
    projectiveLineDegreeHom_apply, projectiveLineFan.primeDivisor_apply_self,
    projectiveLineFan.primeDivisor_apply_of_ne projectiveLinePosRay_ne_negRay.symm]
  omega

/-- Sharpness witness: the zero support function on `ℙ¹` is not strictly upper convex on maximal
cones. -/
theorem not_isStrictlyUpperConvexOnMaximal_zero_projectiveLineFan :
    ¬ (0 : SupportFunction projectiveLineFan).IsStrictlyUpperConvexOnMaximal := by
  rw [isStrictlyUpperConvexOnMaximal_projectiveLineFan_iff, map_zero, map_zero]
  omega

/-- Sharpness witness: the affine plane fan `𝔸²` is not complete, hence not projective. -/
theorem not_isProjective_affinePlaneFan : ¬ affinePlaneFan.IsProjective := by
  intro hproj
  obtain ⟨σ, hσ, hmem⟩ :=
    affinePlaneFan.isComplete_iff.1 hproj.isComplete ((-1 : Fin 1 → ℝ), (-1 : Fin 1 → ℝ))
  have hsupp : ((-1 : Fin 1 → ℝ), (-1 : Fin 1 → ℝ)) ∈ affinePlaneFan.support :=
    affinePlaneFan.subset_support hσ hmem
  rw [support_affinePlaneFan] at hsupp
  have h0 : (0 : ℝ) ≤ (-1 : Fin 1 → ℝ) 0 := (mem_affineRayCone_iff (-1)).1 hsupp.1
  norm_num at h0

/-- The blow-up fan `Bl_0(𝔸²)` of the affine plane at the origin is relatively projective over
`affinePlaneFan`. -/
theorem isRelativelyProjective_affinePlaneBlowUpFan :
    affinePlaneBlowUpFan.IsRelativelyProjective affinePlaneFan := by
  rw [← starSubdivisionAlong_affinePlaneMaxCone_eq]
  exact affinePlaneFan.isRelativelyProjective_starSubdivisionAlong isRegular_affinePlaneFan
    affinePlaneMaxCone.2 affinePlaneMaxCone_ne_bot

end ConcreteWitnesses

end TauCeti.Toric.Fan
