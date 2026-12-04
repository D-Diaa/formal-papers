module

public import PaperLib.Combinatorics.Configuration.DesarguesPlane
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Affine Dilatations, Translations, and Coordinatization Algebra

Develops the group of dilatations of a combinatorial affine plane
(`Configuration.AffineDilatation`), its normal subgroup of translations
(`Configuration.AffineDilatation.translationSubgroup`), the trace-direction theorem, commutativity
of translations under transitivity, rigidity of trace-preserving endomorphisms, and the algebraic
deduction of the skew-field axioms (`Configuration.IsSkewFieldOps`) for geometric line arithmetic
(`Configuration.AffinePlane.lineAdd` and `Configuration.AffinePlane.lineMul`) from existence of
translations and homotheties, under standard Lean axioms.

## Main declarations

- `Configuration.AffineDilatation`: bijections of an affine plane mapping every joining line to a
  parallel line, equipped with `EquivLike` and `Group` instances.
- `Configuration.AffineDilatation.mem_parallelThrough_apply`,
  `Configuration.AffineDilatation.mem_line_of_fix`,
  `Configuration.AffineDilatation.eq_one_of_fix_two`,
  `Configuration.AffineDilatation.eq_of_apply_eq_of_ne`: incidence preservation and two-point
  rigidity for dilatations.
- `Configuration.AffineDilatation.IsTranslation`, `Configuration.AffineDilatation.HasTraceDir`,
  `Configuration.AffineDilatation.hasTraceDir_of_isTranslation_ne`,
  `Configuration.AffineDilatation.exists_hasTraceDir_of_isTranslation`: translations and the trace
  theorem.
- `Configuration.AffineDilatation.translationSubgroup`,
  `Configuration.AffineDilatation.translationSubgroup_normal`,
  `Configuration.AffineDilatation.translation_eq_of_apply_eq`,
  `Configuration.AffineDilatation.translation_comm_of_ne_dir`,
  `Configuration.AffineDilatation.translation_comm_of_transitive`: normal subgroup structure and
  commutativity of translations.
- `Configuration.AffineDilatation.IsTracePreserving`,
  `Configuration.AffineDilatation.isTracePreserving_eq_of_apply_eq`: rigidity of trace-preserving
  endomorphisms of the translation group.
- `Configuration.AffineDilatation.translation_apply_eq_lineAdd`,
  `Configuration.AffineDilatation.homothety_apply_eq_lineMul`,
  `Configuration.AffineDilatation.isSkewFieldOps_of_exists_translation_homothety`: bridges to
  geometric line arithmetic and deduction of `Configuration.IsSkewFieldOps`.
-/

public section

namespace Configuration

/-- A *dilatation* of a combinatorial affine plane `(P, L)` is a bijection `P ≃ P` that maps
every joining line `lineOf L h` to a parallel line. -/
structure AffineDilatation (P L : Type*) [Membership P L] [AffinePlane P L] where
  /-- The underlying bijection on points. -/
  toEquiv : P ≃ P
  /-- Every joining line is mapped to a parallel joining line. -/
  map_line_parallel :
    ∀ {p q : P} (h : p ≠ q), Parallel P (lineOf L (toEquiv.injective.ne h)) (lineOf L h)

namespace AffineDilatation

variable {P L : Type*} [Membership P L] [AffinePlane P L]

instance : EquivLike (AffineDilatation P L) P P where
  coe σ := σ.toEquiv
  inv σ := σ.toEquiv.symm
  left_inv σ := σ.toEquiv.left_inv
  right_inv σ := σ.toEquiv.right_inv
  coe_injective' σ τ h _ := by cases σ; cases τ; congr; exact Equiv.ext (congrFun h)

/-- Two affine dilatations are equal if they agree pointwise. -/
@[ext] lemma ext {σ τ : AffineDilatation P L} (h : ∀ p : P, σ p = τ p) : σ = τ :=
  DFunLike.ext σ τ h

/-- Coercion of `toEquiv` coincides with direct application of the dilatation. -/
@[simp] lemma coe_toEquiv (σ : AffineDilatation P L) : (σ.toEquiv : P → P) = σ := rfl

instance : Group (AffineDilatation P L) where
  one := ⟨Equiv.refl P, fun h ↦ Parallel.refl (lineOf L h)⟩
  mul σ τ :=
    ⟨τ.toEquiv.trans σ.toEquiv, fun h ↦
      (σ.map_line_parallel (τ.toEquiv.injective.ne h)).trans (τ.map_line_parallel h)⟩
  inv σ :=
    ⟨σ.toEquiv.symm, fun h ↦ by
      have h' := σ.toEquiv.symm.injective.ne h
      have hσ := σ.map_line_parallel h'
      have hline : lineOf L (σ.toEquiv.injective.ne h') = lineOf L h := eq_lineOf
        (by simpa only [Equiv.apply_symm_apply] using mem_lineOf_left (L := L) h)
        (by simpa only [Equiv.apply_symm_apply] using mem_lineOf_right (L := L) h)
      rw [hline] at hσ; exact hσ.symm⟩
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel σ := ext fun p ↦ σ.toEquiv.symm_apply_apply p

/-- The identity dilatation fixes every point. -/
@[simp] lemma one_apply (p : P) : (1 : AffineDilatation P L) p = p := rfl

/-- Composition of dilatations acts by function composition. -/
@[simp] lemma mul_apply (σ τ : AffineDilatation P L) (p : P) : (σ * τ) p = σ (τ p) := rfl

/-- Coercion of `toEquiv.symm` coincides with application of the inverse dilatation. -/
@[simp] lemma coe_toEquiv_symm (σ : AffineDilatation P L) : (σ.toEquiv.symm : P → P) = ⇑σ⁻¹ := rfl

/-- Application of the inverse dilatation agrees with `toEquiv.symm`. -/
lemma inv_apply (σ : AffineDilatation P L) (p : P) : σ⁻¹ p = σ.toEquiv.symm p := rfl

/-- Applying a dilatation after its inverse is the identity. -/
@[simp] lemma apply_inv_apply (σ : AffineDilatation P L) (p : P) : σ (σ⁻¹ p) = p :=
  σ.toEquiv.apply_symm_apply p

/-- Applying the inverse of a dilatation after the dilatation is the identity. -/
@[simp] lemma inv_apply_apply (σ : AffineDilatation P L) (p : P) : σ⁻¹ (σ p) = p :=
  σ.toEquiv.symm_apply_apply p

/-- A dilatation maps points on a line `l` through `p` onto the parallel to `l` through `σ p`. -/
lemma mem_parallelThrough_apply (σ : AffineDilatation P L) {l : L} {p q : P}
    (hp : p ∈ l) (hq : q ∈ l) : σ q ∈ parallelThrough (σ p) (directionOf P l) := by
  rcases eq_or_ne p q with rfl | hne
  · exact mem_parallelThrough (σ p) (directionOf P l)
  · have hdir : directionOf P (lineOf L (σ.toEquiv.injective.ne hne)) = directionOf P l := by
      rw [eq_lineOf (h := hne) hp hq]; exact directionOf_eq_iff.mpr (σ.map_line_parallel hne)
    have heq : lineOf L (σ.toEquiv.injective.ne hne) = parallelThrough (σ p) (directionOf P l) :=
      eq_parallelThrough_iff.mpr ⟨mem_lineOf_left (L := L) _, hdir⟩
    exact heq ▸ mem_lineOf_right (L := L) _

/-- If a dilatation maps one point of a line `l` into `l`, it maps every point of `l` into `l`. -/
lemma mem_line_of_mem_apply {σ : AffineDilatation P L} {l : L} {p q : P}
    (hp : p ∈ l) (hq : q ∈ l) (hσp : σ p ∈ l) : σ q ∈ l :=
  (eq_parallelThrough_iff.mpr ⟨hσp, rfl⟩ : l = parallelThrough (σ p) (directionOf P l)) ▸
    σ.mem_parallelThrough_apply hp hq

/-- If a dilatation fixes a point on a line `l`, it preserves `l` setwise. -/
lemma mem_line_of_fix {σ : AffineDilatation P L} {l : L} {p q : P}
    (hp : p ∈ l) (hq : q ∈ l) (hfix : σ p = p) : σ q ∈ l :=
  mem_line_of_mem_apply hp hq (hfix.symm ▸ hp)

private lemma apply_eq_of_fix_two_notMem {σ : AffineDilatation P L} {p q x : P}
    (hne : p ≠ q) (hp : σ p = p) (hq : σ q = q) (hx : x ∉ lineOf L hne) : σ x = x := by
  have hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_left hne)
  have hqx : q ≠ x := fun e ↦ hx (e ▸ mem_lineOf_right hne)
  have h1 : σ x ∈ lineOf L hpx := mem_line_of_fix (mem_lineOf_left hpx) (mem_lineOf_right hpx) hp
  have h2 : σ x ∈ lineOf L hqx := mem_line_of_fix (mem_lineOf_left hqx) (mem_lineOf_right hqx) hq
  rcases PartialLinear.eq_or_eq h1 (mem_lineOf_right hpx) h2 (mem_lineOf_right hqx) with h | hl
  · exact h
  · exact False.elim (hx (eq_lineOf (h := hne) (hl ▸ mem_lineOf_left hpx)
      (mem_lineOf_left hqx) ▸ mem_lineOf_right hqx))

/-- A dilatation fixing two distinct points is the identity. -/
theorem eq_one_of_fix_two {σ : AffineDilatation P L} {p q : P}
    (hne : p ≠ q) (hp : σ p = p) (hq : σ q = q) : σ = 1 := by
  ext x; rw [one_apply]
  by_cases hx : x ∈ lineOf L hne
  · rcases eq_or_ne x p with rfl | hxp
    · exact hp
    · obtain ⟨r, hr⟩ := Nondegenerate.exists_point (P := P) (lineOf L hne)
      have hσr : σ r = r := apply_eq_of_fix_two_notMem hne hp hq hr
      have hpr : p ≠ r := fun e ↦ hr (e ▸ mem_lineOf_left hne)
      have hxpr : x ∉ lineOf L hpr := fun hmem ↦ by
        have hl1 : lineOf L hpr = lineOf L hxp.symm := eq_lineOf (mem_lineOf_left hpr) hmem
        have hl2 : lineOf L hne = lineOf L hxp.symm := eq_lineOf (mem_lineOf_left hne) hx
        exact hr ((hl1.trans hl2.symm) ▸ mem_lineOf_right hpr)
      exact apply_eq_of_fix_two_notMem hpr hp hσr hxpr
  · exact apply_eq_of_fix_two_notMem hne hp hq hx

/-- Two dilatations agreeing on two distinct points are equal. -/
theorem eq_of_apply_eq_of_ne {σ τ : AffineDilatation P L} {p q : P}
    (hne : p ≠ q) (hp : σ p = τ p) (hq : σ q = τ q) : σ = τ :=
  (inv_mul_eq_one.mp (eq_one_of_fix_two hne
    (by rw [mul_apply, hp, inv_apply_apply]) (by rw [mul_apply, hq, inv_apply_apply]))).symm

/-- A dilatation is a *translation* if it is the identity or has no fixed points. -/
def IsTranslation (σ : AffineDilatation P L) : Prop :=
  σ = 1 ∨ ∀ p : P, σ p ≠ p

/-- Definitional unfolding of `Configuration.AffineDilatation.IsTranslation`. -/
lemma isTranslation_def (σ : AffineDilatation P L) :
    σ.IsTranslation = (σ = 1 ∨ ∀ p : P, σ p ≠ p) := by unfold IsTranslation; rfl

/-- The identity dilatation is a translation. -/
lemma isTranslation_one : (1 : AffineDilatation P L).IsTranslation :=
  (isTranslation_def 1).mpr (Or.inl rfl)

/-- A dilatation has *trace direction* `d` if it moves every point `p` along the line through `p`
in direction `d`. -/
def HasTraceDir (σ : AffineDilatation P L) (d : Direction P L) : Prop :=
  ∀ p : P, σ p ∈ parallelThrough p d

/-- Definitional unfolding of `Configuration.AffineDilatation.HasTraceDir`. -/
lemma hasTraceDir_def (σ : AffineDilatation P L) (d : Direction P L) :
    σ.HasTraceDir d = (∀ p : P, σ p ∈ parallelThrough p d) := by unfold HasTraceDir; rfl

/-- The identity dilatation has every direction as a trace direction. -/
lemma hasTraceDir_one (d : Direction P L) : (1 : AffineDilatation P L).HasTraceDir d :=
  (hasTraceDir_def 1 d).mpr fun p ↦ mem_parallelThrough p d

/-- A dilatation having two distinct trace directions is the identity. -/
lemma HasTraceDir.eq_one_of_ne_dir {σ : AffineDilatation P L} {d₁ d₂ : Direction P L}
    (h₁ : σ.HasTraceDir d₁) (h₂ : σ.HasTraceDir d₂) (hne : d₁ ≠ d₂) : σ = 1 := by
  rw [hasTraceDir_def] at h₁ h₂
  ext p; rw [one_apply]
  rcases PartialLinear.eq_or_eq (h₁ p) (mem_parallelThrough p d₁)
      (h₂ p) (mem_parallelThrough p d₂) with h | heq
  · exact h
  · exact False.elim (hne (by
      rw [← directionOf_parallelThrough p d₁, ← directionOf_parallelThrough p d₂, heq]))

/-- Trace directions are preserved under multiplication of dilatations. -/
lemma HasTraceDir.mul {σ τ : AffineDilatation P L} {d : Direction P L}
    (hσ : σ.HasTraceDir d) (hτ : τ.HasTraceDir d) : (σ * τ).HasTraceDir d := by
  rw [hasTraceDir_def] at hσ hτ ⊢
  intro p; rw [mul_apply]
  have hl : parallelThrough p d = parallelThrough (τ p) d :=
    eq_parallelThrough_iff.mpr ⟨hτ p, directionOf_parallelThrough p d⟩
  exact hl.symm ▸ hσ (τ p)

/-- Trace directions are preserved under inversion of dilatations. -/
lemma HasTraceDir.inv {σ : AffineDilatation P L} {d : Direction P L}
    (hσ : σ.HasTraceDir d) : σ⁻¹.HasTraceDir d := by
  rw [hasTraceDir_def] at hσ ⊢
  intro p
  have h1 : p ∈ parallelThrough (σ⁻¹ p) d := by simpa only [apply_inv_apply] using hσ (σ⁻¹ p)
  have hl : parallelThrough (σ⁻¹ p) d = parallelThrough p d :=
    eq_parallelThrough_iff.mpr ⟨h1, directionOf_parallelThrough (σ⁻¹ p) d⟩
  exact hl ▸ mem_parallelThrough (σ⁻¹ p) d

/-- Conjugating a dilatation by any dilatation preserves its trace directions. -/
lemma HasTraceDir.conj (σ : AffineDilatation P L) {τ : AffineDilatation P L} {d : Direction P L}
    (hτ : τ.HasTraceDir d) : (σ * τ * σ⁻¹).HasTraceDir d := by
  rw [hasTraceDir_def] at hτ ⊢
  intro p; rw [mul_apply, mul_apply]
  simpa only [apply_inv_apply, directionOf_parallelThrough] using
    σ.mem_parallelThrough_apply (mem_parallelThrough (σ⁻¹ p) d) (hτ (σ⁻¹ p))

/-- A non-identity translation has trace direction given by the joining line of any point and its
image. -/
lemma hasTraceDir_of_isTranslation_ne {τ : AffineDilatation P L} (hτ : τ.IsTranslation)
    {p : P} (hp : p ≠ τ p) : τ.HasTraceDir (directionOf P (lineOf L hp)) := by
  have hfp : ∀ x : P, τ x ≠ x := ((isTranslation_def τ).mp hτ).resolve_left fun h1 ↦
    hp (by simp [h1])
  rw [hasTraceDir_def]
  intro q
  by_cases hq : q ∈ lineOf L hp
  · have hmem := mem_line_of_mem_apply (mem_lineOf_left hp) hq (mem_lineOf_right hp)
    exact (eq_parallelThrough_iff.mpr ⟨hq, rfl⟩ :
      lineOf L hp = parallelThrough q (directionOf P (lineOf L hp))) ▸ hmem
  · have hqne : q ≠ τ q := (hfp q).symm
    have hpar : Parallel P (lineOf L hqne) (lineOf L hp) := by
      by_contra hnp
      let r := AffinePlane.interPoint hnp
      have hrq := AffinePlane.interPoint_mem_left hnp
      have hrp := AffinePlane.interPoint_mem_right hnp
      have hτrq := mem_line_of_mem_apply (mem_lineOf_left hqne) hrq (mem_lineOf_right hqne)
      have hτrp := mem_line_of_mem_apply (mem_lineOf_left hp) hrp (mem_lineOf_right hp)
      rcases PartialLinear.eq_or_eq hτrq hrq hτrp hrp with hfix | hleq
      · exact hfp r hfix
      · exact hnp (hleq ▸ Parallel.refl _)
    exact (eq_parallelThrough_iff.mpr ⟨mem_lineOf_left hqne, directionOf_eq_iff.mpr hpar⟩ :
      lineOf L hqne = parallelThrough q (directionOf P (lineOf L hp))) ▸ mem_lineOf_right hqne

/-- Trace theorem: every translation of an affine plane has a trace direction. -/
theorem exists_hasTraceDir_of_isTranslation {τ : AffineDilatation P L} (hτ : τ.IsTranslation) :
    ∃ d : Direction P L, τ.HasTraceDir d := by
  rcases (isTranslation_def τ).mp hτ with rfl | hfp
  · obtain ⟨d, _⟩ := AffinePlane.exists_three_directions (P := P) (L := L)
    exact ⟨d, hasTraceDir_one d⟩
  · obtain ⟨p, _⟩ := AffinePlane.nontrivial_points P L
    exact ⟨directionOf P (lineOf L (hfp p).symm),
      hasTraceDir_of_isTranslation_ne hτ (hfp p).symm⟩

private lemma isTranslation_mul {τ₁ τ₂ : AffineDilatation P L}
    (h₁ : τ₁.IsTranslation) (h₂ : τ₂.IsTranslation) : (τ₁ * τ₂).IsTranslation := by
  rcases (isTranslation_def τ₁).mp h₁ with rfl | hfp₁
  · simpa only [one_mul] using h₂
  rcases (isTranslation_def τ₂).mp h₂ with rfl | hfp₂
  · simpa only [mul_one] using h₁
  rw [isTranslation_def]
  by_cases hfix : ∃ p₀ : P, (τ₁ * τ₂) p₀ = p₀
  · left
    obtain ⟨p₀, hp₀⟩ := hfix
    have hpq : p₀ ≠ τ₂ p₀ := (hfp₂ p₀).symm
    have hd₂ := hasTraceDir_of_isTranslation_ne h₂ hpq
    have hqp : τ₂ p₀ ≠ τ₁ (τ₂ p₀) := by change τ₂ p₀ ≠ (τ₁ * τ₂) p₀; rw [hp₀]; exact hpq.symm
    have hleq : lineOf L hqp = lineOf L hpq := by
      have hp₀' : τ₁ (τ₂ p₀) = p₀ := hp₀
      have hmem : p₀ ∈ lineOf L hqp := (congrArg (· ∈ lineOf L hqp) hp₀').mp (mem_lineOf_right hqp)
      exact eq_lineOf (h := hpq) hmem (mem_lineOf_left hqp)
    let d := directionOf P (lineOf L hpq)
    have hd : (τ₁ * τ₂).HasTraceDir d := (hleq ▸ hasTraceDir_of_isTranslation_ne h₁ hqp).mul hd₂
    obtain ⟨r, hr⟩ := Nondegenerate.exists_point (P := P) (parallelThrough p₀ d)
    have hpr : p₀ ≠ r := fun e ↦ hr (e ▸ mem_parallelThrough p₀ d)
    have hmem₁ := mem_line_of_fix (mem_lineOf_left hpr) (mem_lineOf_right hpr) hp₀
    have hmem₂ : (τ₁ * τ₂) r ∈ parallelThrough r d := (hasTraceDir_def _ _).mp hd r
    have hfixr : (τ₁ * τ₂) r = r := by
      rcases PartialLinear.eq_or_eq hmem₁ (mem_lineOf_right hpr)
          hmem₂ (mem_parallelThrough r d) with h | heq
      · exact h
      · have hdir : directionOf P (lineOf L hpr) = d := by rw [heq, directionOf_parallelThrough]
        have hlp : lineOf L hpr = parallelThrough p₀ d :=
          eq_parallelThrough_iff.mpr ⟨mem_lineOf_left hpr, hdir⟩
        exact False.elim (hr (hlp ▸ mem_lineOf_right hpr))
    exact eq_one_of_fix_two hpr hp₀ hfixr
  · right; push Not at hfix; exact hfix

private lemma isTranslation_inv {τ : AffineDilatation P L} (hτ : τ.IsTranslation) :
    τ⁻¹.IsTranslation := by
  rw [isTranslation_def] at hτ ⊢
  rcases hτ with rfl | hfp
  · exact Or.inl inv_one
  · exact Or.inr fun p hp ↦ hfp p (by simpa only [apply_inv_apply] using (congrArg τ hp).symm)

variable (P L) in
/-- The subgroup of translations of an affine plane `(P, L)`. -/
def translationSubgroup : Subgroup (AffineDilatation P L) where
  carrier := {τ | τ.IsTranslation}
  one_mem' := isTranslation_one
  mul_mem' h₁ h₂ := isTranslation_mul h₁ h₂
  inv_mem' h := isTranslation_inv h

/-- Membership in `translationSubgroup` is equivalent to `IsTranslation`. -/
@[simp] lemma mem_translationSubgroup {τ : AffineDilatation P L} :
    τ ∈ translationSubgroup P L ↔ τ.IsTranslation := by unfold translationSubgroup; rfl

/-- The translation subgroup is normal in the dilatation group. -/
instance translationSubgroup_normal : (translationSubgroup P L).Normal where
  conj_mem τ hτ σ := by
    rw [mem_translationSubgroup, isTranslation_def] at hτ ⊢
    rcases hτ with rfl | hfp
    · left; simp
    · right; intro p hp
      exact hfp (σ⁻¹ p) (EquivLike.injective σ (by simpa only [mul_apply,
        apply_inv_apply] using hp))

/-- Two translations agreeing at a single point are equal. -/
theorem translation_eq_of_apply_eq {τ₁ τ₂ : AffineDilatation P L}
    (h₁ : τ₁.IsTranslation) (h₂ : τ₂.IsTranslation) {p : P} (hp : τ₁ p = τ₂ p) :
    τ₁ = τ₂ := by
  have hmem : (τ₂⁻¹ * τ₁).IsTranslation := isTranslation_mul (isTranslation_inv h₂) h₁
  rcases (isTranslation_def _).mp hmem with h1 | hfp
  · exact (inv_mul_eq_one.mp h1).symm
  · exact False.elim (hfp p (by rw [mul_apply, hp, inv_apply_apply]))

/-- Two dilatations (in particular, translations) with distinct trace directions commute. -/
theorem translation_comm_of_ne_dir {τ₁ τ₂ : AffineDilatation P L} {d₁ d₂ : Direction P L}
    (hd₁ : τ₁.HasTraceDir d₁) (hd₂ : τ₂.HasTraceDir d₂) (hne : d₁ ≠ d₂) :
    τ₁ * τ₂ = τ₂ * τ₁ := by
  have hc₁ : (τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹).HasTraceDir d₁ := by
    have heq : τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹ = τ₁ * (τ₂ * τ₁⁻¹ * τ₂⁻¹) := by group
    rw [heq]; exact hd₁.mul (hd₁.inv.conj τ₂)
  have hc₂ : (τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹).HasTraceDir d₂ := (hd₂.conj τ₁).mul hd₂.inv
  have hc : τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹ = 1 := hc₁.eq_one_of_ne_dir hc₂ hne
  exact mul_inv_eq_one.mp (by simpa only [mul_inv_rev, mul_assoc] using hc)

private lemma exists_translation_ne_dir
    (htrans : ∀ p q : P, ∃ τ : AffineDilatation P L, τ.IsTranslation ∧ τ p = q)
    (d₀ : Direction P L) :
    ∃ σ : translationSubgroup P L, ∃ d' : Direction P L, d' ≠ d₀ ∧ σ.1.HasTraceDir d' ∧ σ ≠ 1 := by
  obtain ⟨d₁, d₂, _, h12, _⟩ := AffinePlane.exists_three_directions (P := P) (L := L)
  have ⟨d', hd'⟩ : ∃ d' : Direction P L, d' ≠ d₀ := by
    by_cases h : d₁ = d₀
    · exact ⟨d₂, fun e ↦ h12 (h.trans e.symm)⟩
    · exact ⟨d₁, h⟩
  obtain ⟨p, _⟩ := AffinePlane.nontrivial_points P L
  obtain ⟨x, y, hxy, hx, hy⟩ := AffinePlane.exists_pair_mem_line (parallelThrough p d')
  have ⟨q, hqp, hqmem⟩ : ∃ q : P, p ≠ q ∧ q ∈ parallelThrough p d' := by
    by_cases hpx : p = x
    · exact ⟨y, hpx ▸ hxy, hy⟩
    · exact ⟨x, hpx, hx⟩
  obtain ⟨σ, hσ, hσp⟩ := htrans p q
  have hpσ : p ≠ σ p := hσp.symm ▸ hqp
  have hline : lineOf L hpσ = parallelThrough p d' :=
    (eq_lineOf (mem_parallelThrough p d') (hσp.symm ▸ hqmem)).symm
  have hdir : σ.HasTraceDir d' := by
    have h := hasTraceDir_of_isTranslation_ne hσ hpσ
    rw [hline, directionOf_parallelThrough] at h; exact h
  refine ⟨⟨σ, mem_translationSubgroup.mpr hσ⟩, d', hd', hdir, fun h1 ↦ ?_⟩
  have hσ1 : σ = 1 := congrArg Subtype.val h1
  exact hpσ (by simp [hσ1])

/-- Under transitivity of translations, any two translations commute. -/
theorem translation_comm_of_transitive
    (htrans : ∀ p q : P, ∃ τ : AffineDilatation P L, τ.IsTranslation ∧ τ p = q)
    {τ₁ τ₂ : AffineDilatation P L} (h₁ : τ₁.IsTranslation) (h₂ : τ₂.IsTranslation) :
    τ₁ * τ₂ = τ₂ * τ₁ := by
  obtain ⟨d₁, hd₁⟩ := exists_hasTraceDir_of_isTranslation h₁
  obtain ⟨d₂, hd₂⟩ := exists_hasTraceDir_of_isTranslation h₂
  by_cases hne : d₁ ≠ d₂
  · exact translation_comm_of_ne_dir hd₁ hd₂ hne
  · push Not at hne; subst hne
    obtain ⟨σ, d', hd', hσd', hσne⟩ := exists_translation_ne_dir htrans d₁
    have hσ : σ.1.IsTranslation := mem_translationSubgroup.mp σ.2
    have hcomm₁ := translation_comm_of_ne_dir hd₁ hσd' hd'.symm
    have hτ₂σ : (τ₂ * σ.1).IsTranslation := isTranslation_mul h₂ hσ
    obtain ⟨d₃, hd₃⟩ := exists_hasTraceDir_of_isTranslation hτ₂σ
    have hd₃ne : d₁ ≠ d₃ := by
      rintro rfl
      have hσd₁ : σ.1.HasTraceDir d₁ := by
        have h : σ.1 = τ₂⁻¹ * (τ₂ * σ.1) := by group
        rw [h]; exact hd₂.inv.mul hd₃
      exact hσne (Subtype.ext (hσd'.eq_one_of_ne_dir hσd₁ hd'))
    have hcomm₂ := translation_comm_of_ne_dir hd₁ hd₃ hd₃ne
    exact mul_right_cancel (b := σ.1) (by
      calc τ₁ * τ₂ * σ.1 = τ₁ * (τ₂ * σ.1) := mul_assoc _ _ _
        _ = (τ₂ * σ.1) * τ₁ := hcomm₂
        _ = τ₂ * (σ.1 * τ₁) := mul_assoc _ _ _
        _ = τ₂ * (τ₁ * σ.1) := by rw [hcomm₁]
        _ = τ₂ * τ₁ * σ.1 := (mul_assoc _ _ _).symm)

/-- An endomorphism of the translation subgroup is *trace-preserving* if it preserves every trace
direction of every translation. -/
def IsTracePreserving (φ : translationSubgroup P L →* translationSubgroup P L) : Prop :=
  ∀ (τ : translationSubgroup P L) (d : Direction P L), τ.1.HasTraceDir d → (φ τ).1.HasTraceDir d

/-- Definitional unfolding of `Configuration.AffineDilatation.IsTracePreserving`. -/
lemma isTracePreserving_def (φ : translationSubgroup P L →* translationSubgroup P L) :
    IsTracePreserving φ =
      (∀ (τ : translationSubgroup P L) (d : Direction P L),
        τ.1.HasTraceDir d → (φ τ).1.HasTraceDir d) := by unfold IsTracePreserving; rfl

/-- Under transitivity of translations, two trace-preserving endomorphisms of the translation group
that agree on a single non-identity translation are equal. -/
theorem isTracePreserving_eq_of_apply_eq
    (htrans : ∀ p q : P, ∃ τ : AffineDilatation P L, τ.IsTranslation ∧ τ p = q)
    {φ ψ : translationSubgroup P L →* translationSubgroup P L}
    (hφ : IsTracePreserving φ) (hψ : IsTracePreserving ψ)
    {τ₀ : translationSubgroup P L} (hτ₀ : τ₀ ≠ 1) (heq : φ τ₀ = ψ τ₀) :
    φ = ψ := by
  have hcomm : ∀ a b : translationSubgroup P L, a * b = b * a := fun a b ↦
    Subtype.ext (translation_comm_of_transitive htrans
      (mem_translationSubgroup.mp a.2) (mem_translationSubgroup.mp b.2))
  let γ : translationSubgroup P L →* translationSubgroup P L :=
    { toFun := fun τ ↦ φ τ * (ψ τ)⁻¹
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [map_mul, map_mul, mul_inv_rev, hcomm (ψ b)⁻¹ (ψ a)⁻¹]
        calc φ a * φ b * ((ψ a)⁻¹ * (ψ b)⁻¹)
            = φ a * (φ b * (ψ a)⁻¹) * (ψ b)⁻¹ := by simp only [mul_assoc]
          _ = φ a * ((ψ a)⁻¹ * φ b) * (ψ b)⁻¹ := by rw [hcomm (φ b) (ψ a)⁻¹]
          _ = φ a * (ψ a)⁻¹ * (φ b * (ψ b)⁻¹) := by simp only [mul_assoc] }
  have hγ_tp : IsTracePreserving γ := (isTracePreserving_def γ).mpr fun τ d hd ↦
    ((isTracePreserving_def φ).mp hφ τ d hd).mul ((isTracePreserving_def ψ).mp hψ τ d hd).inv
  have hγτ₀ : γ τ₀ = 1 := by change φ τ₀ * (ψ τ₀)⁻¹ = 1; rw [heq, mul_inv_cancel]
  obtain ⟨d₀, hd₀⟩ := exists_hasTraceDir_of_isTranslation (mem_translationSubgroup.mp τ₀.2)
  have hγ_off : ∀ τ : translationSubgroup P L, ¬ τ.1.HasTraceDir d₀ → γ τ = 1 := by
    intro τ hτnot
    obtain ⟨d, hd⟩ := exists_hasTraceDir_of_isTranslation (mem_translationSubgroup.mp τ.2)
    have hdne : d ≠ d₀ := fun e ↦ hτnot (e ▸ hd)
    obtain ⟨d', hd'⟩ := exists_hasTraceDir_of_isTranslation (mem_translationSubgroup.mp (τ₀ * τ).2)
    have hd'ne : d ≠ d' := by
      rintro rfl
      have hτ₀d : τ₀.1.HasTraceDir d := by
        have h : τ₀.1 = (τ₀ * τ).1 * τ.1⁻¹ := by change τ₀.1 = τ₀.1 * τ.1 * τ.1⁻¹; group
        rw [h]; exact hd'.mul hd.inv
      exact hτ₀ (Subtype.ext (hτ₀d.eq_one_of_ne_dir hd₀ hdne))
    have h1 := (isTracePreserving_def γ).mp hγ_tp τ d hd
    have h2 : (γ τ).1.HasTraceDir d' := by
      have hmul : γ (τ₀ * τ) = γ τ := by rw [map_mul, hγτ₀, one_mul]
      rw [← hmul]; exact (isTracePreserving_def γ).mp hγ_tp (τ₀ * τ) d' hd'
    exact Subtype.ext (h1.eq_one_of_ne_dir h2 hd'ne)
  apply MonoidHom.ext; intro τ
  have hγτ : γ τ = 1 := by
    by_cases hτd₀ : τ.1.HasTraceDir d₀
    · obtain ⟨σ, d', hd', hσd', hσne⟩ := exists_translation_ne_dir htrans d₀
      have hσnot : ¬ σ.1.HasTraceDir d₀ := fun h ↦ hσne (Subtype.ext (hσd'.eq_one_of_ne_dir h hd'))
      have hτσnot : ¬ (τ * σ).1.HasTraceDir d₀ := fun h ↦ hσnot (by
        have heq' : σ.1 = τ.1⁻¹ * (τ * σ).1 := by change σ.1 = τ.1⁻¹ * (τ.1 * σ.1); group
        rw [heq']; exact hτd₀.inv.mul h)
      have h2 := hγ_off (τ * σ) hτσnot
      rwa [map_mul, hγ_off σ hσnot, mul_one] at h2
    · exact hγ_off τ hτd₀
  exact mul_inv_eq_one.mp hγτ

/-- A translation sending `O` to `A` acts on the coordinate line `lineOf L hOI` as geometric
addition `lineAdd hOI hB₁ A`. -/
theorem translation_apply_eq_lineAdd {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {A B : AffinePlane.LinePoint (lineOf L hOI)} {τ : AffineDilatation P L}
    (hτ : τ.IsTranslation) (hτO : τ O = A.1) :
    τ B.1 = (AffinePlane.lineAdd hOI hB₁ A B).1 := by
  have hτB : τ B.1 ∈ lineOf L hOI :=
    mem_line_of_mem_apply (mem_lineOf_left hOI) B.2 (hτO.symm ▸ A.2)
  have hC : (⟨τ B.1, hτB⟩ : AffinePlane.LinePoint (lineOf L hOI)) =
      AffinePlane.lineAdd hOI hB₁ A B := by
    rw [AffinePlane.eq_lineAdd_iff]
    refine ⟨τ B₁, ?_, ?_, ?_⟩
    · rcases eq_or_ne O A.1 with hOA | hOA
      · have hτ1 : τ = 1 := ((isTranslation_def τ).mp hτ).resolve_right fun hfp ↦
          hfp O (hτO.trans hOA.symm)
        rw [hτ1, one_apply]; exact mem_parallelThrough B₁ _
      · have hOτO : O ≠ τ O := hτO.symm ▸ hOA
        have hdir := hasTraceDir_of_isTranslation_ne hτ hOτO
        have hline : lineOf L hOτO = lineOf L hOI :=
          (eq_lineOf (h := hOτO) (mem_lineOf_left hOI) (hτO.symm ▸ A.2)).symm
        rw [hline] at hdir; exact (hasTraceDir_def _ _).mp hdir B₁
    · have h := τ.mem_parallelThrough_apply
        (mem_lineOf_left (L := L) (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)))
        (mem_lineOf_right (L := L) (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)))
      rwa [hτO] at h
    · exact τ.mem_parallelThrough_apply
        (mem_lineOf_right (L := L) (show B.1 ≠ B₁ from fun e ↦ hB₁ (e ▸ B.2)))
        (mem_lineOf_left (L := L) (show B.1 ≠ B₁ from fun e ↦ hB₁ (e ▸ B.2)))
  exact congrArg Subtype.val hC

/-- A dilatation fixing `O` and sending `I` to `A` acts on the coordinate line `lineOf L hOI` as
geometric multiplication `lineMul hOI hB₁ A`. -/
theorem homothety_apply_eq_lineMul {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {A B : AffinePlane.LinePoint (lineOf L hOI)} {δ : AffineDilatation P L}
    (hδO : δ O = O) (hδI : δ I = A.1) :
    δ B.1 = (AffinePlane.lineMul hOI hB₁ A B).1 := by
  have hδB : δ B.1 ∈ lineOf L hOI := mem_line_of_fix (mem_lineOf_left hOI) B.2 hδO
  have hC : (⟨δ B.1, hδB⟩ : AffinePlane.LinePoint (lineOf L hOI)) =
      AffinePlane.lineMul hOI hB₁ A B := by
    rw [AffinePlane.eq_lineMul_iff]
    refine ⟨δ B₁, ?_, ?_, ?_⟩
    · have h := δ.mem_parallelThrough_apply
        (mem_lineOf_left (L := L) (show I ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_right hOI)))
        (mem_lineOf_right (L := L) (show I ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_right hOI)))
      rwa [hδI] at h
    · exact mem_line_of_fix
        (mem_lineOf_left (L := L) (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)))
        (mem_lineOf_right (L := L) (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI))) hδO
    · exact δ.mem_parallelThrough_apply
        (mem_lineOf_right (L := L) (show B.1 ≠ B₁ from fun e ↦ hB₁ (e ▸ B.2)))
        (mem_lineOf_left (L := L) (show B.1 ≠ B₁ from fun e ↦ hB₁ (e ▸ B.2)))
  exact congrArg Subtype.val hC

private lemma lineMul_zero_left {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.lineMul hOI hB₁ (AffinePlane.lineZero L hOI) B = AffinePlane.lineZero L hOI := by
  symm; rw [AffinePlane.eq_lineMul_iff]
  refine ⟨O, ?_, mem_lineOf_left _, ?_⟩
  · rw [AffinePlane.lineZero_def]; exact mem_parallelThrough O _
  · rw [AffinePlane.lineZero_def]; exact mem_parallelThrough O _

private lemma lineMul_zero_right {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.lineMul hOI hB₁ A (AffinePlane.lineZero L hOI) = AffinePlane.lineZero L hOI := by
  symm; rw [AffinePlane.eq_lineMul_iff]
  let P₁ := AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ A)
  refine ⟨P₁, AffinePlane.interPoint_mem_left _, AffinePlane.interPoint_mem_right _, ?_⟩
  have hOB₁ : lineOf L (show (AffinePlane.lineZero L hOI).1 ≠ B₁ from
        fun e ↦ hB₁ (e ▸ (AffinePlane.lineZero L hOI).2)) =
      lineOf L (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)) :=
    eq_lineOf (by rw [AffinePlane.lineZero_def]; exact mem_lineOf_left _) (mem_lineOf_right _)
  have hl : lineOf L (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)) =
      parallelThrough P₁ (directionOf P
        (lineOf L (show (AffinePlane.lineZero L hOI).1 ≠ B₁ from
          fun e ↦ hB₁ (e ▸ (AffinePlane.lineZero L hOI).2)))) :=
    eq_parallelThrough_iff.mpr ⟨AffinePlane.interPoint_mem_right _, by rw [hOB₁]⟩
  rw [← hl, AffinePlane.lineZero_def]; exact mem_lineOf_left _

/-- Artin's coordinatization algebra theorem: if an affine plane admits transitive translations and
homotheties centered at `O` sending `I` to every nonzero point of `lineOf L hOI`, then geometric
addition and multiplication on `lineOf L hOI` satisfy all skew-field axioms. -/
theorem isSkewFieldOps_of_exists_translation_homothety
    {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (htrans : ∀ p q : P, ∃ τ : AffineDilatation P L, τ.IsTranslation ∧ τ p = q)
    (hhom : ∀ A : AffinePlane.LinePoint (lineOf L hOI),
      A ≠ AffinePlane.lineZero L hOI →
      ∃ δ : AffineDilatation P L, δ O = O ∧ δ I = A.1) :
    IsSkewFieldOps (AffinePlane.LinePoint (lineOf L hOI))
      (AffinePlane.lineZero L hOI) (AffinePlane.lineOne L hOI)
      (AffinePlane.lineAdd hOI hB₁) (AffinePlane.lineMul hOI hB₁) := by
  classical
  let α := AffinePlane.LinePoint (lineOf L hOI)
  let zero : α := AffinePlane.lineZero L hOI
  let one : α := AffinePlane.lineOne L hOI
  let add : α → α → α := AffinePlane.lineAdd hOI hB₁
  let mul : α → α → α := AffinePlane.lineMul hOI hB₁
  have hzero_val : zero.1 = O := by simp only [zero, AffinePlane.lineZero_def]
  have hone_val : one.1 = I := by simp only [one, AffinePlane.lineOne_def]
  let τ : α → translationSubgroup P L := fun A ↦
    ⟨(htrans O A.1).choose, mem_translationSubgroup.mpr (htrans O A.1).choose_spec.1⟩
  have hτO : ∀ A : α, (τ A).1 O = A.1 := fun A ↦ (htrans O A.1).choose_spec.2
  have hτ_apply : ∀ A B : α, (τ A).1 B.1 = (add A B).1 := fun A B ↦
    translation_apply_eq_lineAdd hOI hB₁ (mem_translationSubgroup.mp (τ A).2) (hτO A)
  have hτ_inj : ∀ {A B : α}, τ A = τ B → A = B := fun h ↦
    Subtype.ext (by rw [← hτO _, ← hτO _, h])
  have hτ_add : ∀ A B : α, τ (add A B) = τ A * τ B := fun A B ↦
    Subtype.ext (translation_eq_of_apply_eq (mem_translationSubgroup.mp (τ _).2)
      (mem_translationSubgroup.mp (τ A * τ B).2)
      (by rw [hτO, Subgroup.coe_mul, mul_apply, hτO, hτ_apply]))
  have hτ_zero : τ zero = 1 :=
    Subtype.ext (translation_eq_of_apply_eq (mem_translationSubgroup.mp (τ zero).2)
      isTranslation_one (by rw [hτO, hzero_val]; exact (one_apply O).symm))
  have hcomm : ∀ a b : translationSubgroup P L, a * b = b * a := fun a b ↦
    Subtype.ext (translation_comm_of_transitive htrans
      (mem_translationSubgroup.mp a.2) (mem_translationSubgroup.mp b.2))
  have hadd_assoc : ∀ A B C : α, add (add A B) C = add A (add B C) := fun A B C ↦
    hτ_inj (by rw [hτ_add, hτ_add, hτ_add, hτ_add, mul_assoc])
  have hadd_comm : ∀ A B : α, add A B = add B A := fun A B ↦
    hτ_inj (by rw [hτ_add, hτ_add, hcomm])
  have hzero_neg : ∀ A : α, add zero A = A ∧ ∃ B : α, add A B = zero := fun A ↦ by
    refine ⟨hτ_inj (by rw [hτ_add, hτ_zero, one_mul]), ?_⟩
    have h1 : (τ A)⁻¹.1 A.1 = O := by change (τ A).1⁻¹ A.1 = O; rw [← hτO A, inv_apply_apply]
    have hmem : (τ A)⁻¹.1 O ∈ lineOf L hOI :=
      mem_line_of_mem_apply A.2 (mem_lineOf_left hOI) (h1.symm ▸ mem_lineOf_left hOI)
    refine ⟨⟨(τ A)⁻¹.1 O, hmem⟩, Subtype.ext ?_⟩
    rw [← hτ_apply, hzero_val]; exact apply_inv_apply (τ A).1 O
  let δ : ∀ A : α, A ≠ zero → AffineDilatation P L := fun A hA ↦ (hhom A hA).choose
  have hδO : ∀ (A : α) (hA : A ≠ zero), δ A hA O = O := fun A hA ↦ (hhom A hA).choose_spec.1
  have hδI : ∀ (A : α) (hA : A ≠ zero), δ A hA I = A.1 := fun A hA ↦ (hhom A hA).choose_spec.2
  have hδ_apply : ∀ (A : α) (hA : A ≠ zero) (B : α), δ A hA B.1 = (mul A B).1 := fun A hA B ↦
    homothety_apply_eq_lineMul hOI hB₁ (hδO A hA) (hδI A hA)
  have hδinvO : ∀ (A : α) (hA : A ≠ zero), (δ A hA)⁻¹ O = O := fun A hA ↦ by
    have h := congrArg (⇑(δ A hA)⁻¹) (hδO A hA)
    simpa only [inv_apply_apply] using h.symm
  have hmul_zero_l : ∀ B : α, mul zero B = zero := lineMul_zero_left hOI hB₁
  have hmul_zero_r : ∀ A : α, mul A zero = zero := lineMul_zero_right hOI hB₁
  have hmul_assoc : ∀ A B C : α, mul (mul A B) C = mul A (mul B C) := fun A B C ↦ by
    by_cases hA : A = zero; · subst hA; simp only [hmul_zero_l]
    by_cases hB : B = zero; · subst hB; simp only [hmul_zero_l, hmul_zero_r]
    have hAB : mul A B ≠ zero := fun h0 ↦ by
      have h1 : δ A hA B.1 = δ A hA O := by rw [hδ_apply A hA B, h0, hzero_val, hδO A hA]
      exact hB (Subtype.ext ((EquivLike.injective (δ A hA) h1).trans hzero_val.symm))
    have hδ_mul : δ (mul A B) hAB = δ A hA * δ B hB := eq_of_apply_eq_of_ne hOI
      (by rw [hδO _ hAB, mul_apply, hδO _ hB, hδO _ hA])
      (by rw [hδI _ hAB, mul_apply, hδI _ hB, hδ_apply _ hA B])
    exact Subtype.ext (by
      rw [← hδ_apply _ hAB C, hδ_mul, mul_apply, hδ_apply _ hB C, hδ_apply _ hA])
  have hone_mul : ∀ A : α, mul one A = A ∧ mul A one = A := fun A ↦ by
    constructor
    · exact Subtype.ext (by
        have h := homothety_apply_eq_lineMul (δ := (1 : AffineDilatation P L)) hOI hB₁
          (one_apply O) (by rw [one_apply, hone_val]) (B := A)
        simpa only [one_apply] using h.symm)
    · by_cases hA : A = zero
      · subst hA; exact hmul_zero_l one
      · exact Subtype.ext (by rw [← hδ_apply A hA one, hone_val, hδI A hA])
  have hmul_inv : ∀ A : α, A ≠ zero → ∃ B : α, mul A B = one ∧ mul B A = one := fun A hA ↦ by
    have hmem : (δ A hA)⁻¹ I ∈ lineOf L hOI :=
      mem_line_of_fix (mem_lineOf_left hOI) (mem_lineOf_right hOI) (hδinvO A hA)
    let B : α := ⟨(δ A hA)⁻¹ I, hmem⟩
    refine ⟨B, Subtype.ext (by rw [← hδ_apply A hA B, hone_val]; exact apply_inv_apply _ I),
      Subtype.ext ?_⟩
    have h := homothety_apply_eq_lineMul (δ := (δ A hA)⁻¹) (A := B) hOI hB₁
      (hδinvO A hA) rfl (B := A)
    rw [← h, ← hδI A hA, inv_apply_apply, hone_val]
  let φ : α → (translationSubgroup P L →* translationSubgroup P L) := fun X ↦
    if hX : X = zero then 1
    else
      { toFun := fun t ↦
          ⟨δ X hX * t.1 * (δ X hX)⁻¹, translationSubgroup_normal.conj_mem _ t.2 (δ X hX)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hφ_tp : ∀ X : α, IsTracePreserving (φ X) := fun X ↦
    (isTracePreserving_def _).mpr fun t d hd ↦ by
      dsimp only [φ]; split_ifs with hX
      · exact hasTraceDir_one d
      · exact hd.conj (δ X hX)
  have hφ_τ : ∀ X Y : α, φ X (τ Y) = τ (mul X Y) := fun X Y ↦ by
    dsimp only [φ]; split_ifs with hX
    · subst hX; rw [hmul_zero_l, hτ_zero]; rfl
    · refine Subtype.ext (translation_eq_of_apply_eq
        (mem_translationSubgroup.mp (translationSubgroup_normal.conj_mem _ (τ Y).2 (δ X hX)))
        (mem_translationSubgroup.mp (τ (mul X Y)).2) (p := O) ?_)
      change (δ X hX * (τ Y).1 * (δ X hX)⁻¹) O = (τ (mul X Y)).1 O
      rw [mul_apply, mul_apply, hδinvO X hX, hτO, hδ_apply X hX Y, hτO]
  have hdistrib : ∀ A B C : α,
      mul A (add B C) = add (mul A B) (mul A C) ∧
      mul (add A B) C = add (mul A C) (mul B C) := fun A B C ↦ by
    refine ⟨hτ_inj (by rw [← hφ_τ, hτ_add, map_mul, hφ_τ, hφ_τ, hτ_add]), ?_⟩
    let ψ : translationSubgroup P L →* translationSubgroup P L :=
      { toFun := fun t ↦ φ A t * φ B t
        map_one' := by simp
        map_mul' := fun a b ↦ by
          rw [map_mul, map_mul]
          calc φ A a * φ A b * (φ B a * φ B b)
              = φ A a * (φ A b * φ B a) * φ B b := by simp only [mul_assoc]
            _ = φ A a * (φ B a * φ A b) * φ B b := by rw [hcomm (φ A b) (φ B a)]
            _ = φ A a * φ B a * (φ A b * φ B b) := by simp only [mul_assoc] }
    have hψ_tp : IsTracePreserving ψ := (isTracePreserving_def ψ).mpr fun t d hd ↦
      ((isTracePreserving_def _).mp (hφ_tp A) t d hd).mul
        ((isTracePreserving_def _).mp (hφ_tp B) t d hd)
    have hτone_ne : τ one ≠ 1 := fun h1 ↦
      hOI (by have h := congrArg (fun x : translationSubgroup P L ↦ x.1 O) h1
              rw [hτO, hone_val] at h; exact h.symm)
    have heq_one : φ (add A B) (τ one) = ψ (τ one) := by
      change φ (add A B) (τ one) = φ A (τ one) * φ B (τ one)
      rw [hφ_τ, hφ_τ, hφ_τ, (hone_mul _).2, (hone_mul _).2, (hone_mul _).2, hτ_add]
    have hC := DFunLike.congr_fun
      (isTracePreserving_eq_of_apply_eq htrans (hφ_tp (add A B)) hψ_tp hτone_ne heq_one) (τ C)
    change φ (add A B) (τ C) = φ A (τ C) * φ B (τ C) at hC
    rw [hφ_τ, hφ_τ, hφ_τ, ← hτ_add] at hC
    exact hτ_inj hC
  rw [isSkewFieldOps_def]
  exact ⟨hadd_assoc, hadd_comm, hzero_neg, hmul_assoc, hone_mul, hmul_inv, hdistrib⟩

end AffineDilatation

end Configuration

end
