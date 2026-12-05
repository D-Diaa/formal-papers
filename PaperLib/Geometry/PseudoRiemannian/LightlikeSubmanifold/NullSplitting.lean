module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame

/-!
# Radical Distributions, Complementary Screens, and Half-Lightlike Null Splittings

Algebraic theory of degenerate (`r`-lightlike and half-lightlike) subspaces of a real vector space
equipped with a symmetric bilinear form, complementary screen and screen-transversal nondegeneracy,
the Duggal–Bejancu canonical lightlike transversal vector and direct-sum projections for
codimension-`2` half-lightlike subspaces, quasi-orthonormal trace decompositions, screen-change
transformation laws, and explicit `5`-dimensional signature `(-, -, +, +, +)` witnesses.

## Main declarations

- `LinearMap.BilinForm.subspaceRadical`, `LinearMap.BilinForm.IsRLightlikeSubspace`,
  `LinearMap.BilinForm.IsHalfLightlikeSubspace`: radical `W ⊓ B.orthogonal W`, `r`-lightlike
  subspaces, and codimension-`2` half-lightlike subspaces.
- `LinearMap.BilinForm.subspaceRadical_orthogonal_eq`,
  `LinearMap.BilinForm.nondegenerate_restrict_of_sup_subspaceRadical`,
  `LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_sup_subspaceRadical`: equality of the
  radicals of `W` and `B.orthogonal W`, and nondegeneracy of complementary screens and
  screen-transversals.
- `LinearMap.BilinForm.HalfLightlikeSplitting`,
  `LinearMap.BilinForm.HalfLightlikeSplitting.existsUnique_nullTrans`,
  `LinearMap.BilinForm.HalfLightlikeSplitting.nullTrans`: Duggal–Bejancu splitting data and unique
  canonical lightlike transversal vector `N`.
- `LinearMap.BilinForm.HalfLightlikeSplitting.radForm`, `screenProj`, `nullTransCoeff`,
  `screenTransCoeff`, `ambientTanProj`: canonical radical `1`-form, screen projection, transversal
  dual coordinates, and ambient tangential projection with direct-sum uniqueness.
- `LinearMap.BilinForm.HalfLightlikeSplitting.quasiOrthonormalBasis`, `screenInducedBilin`,
  `trace_eq_add_metricTrace`, `trace_eq_add_sum_pseudoOrthonormal`: quasi-orthonormal basis on `W`
  and endomorphism trace decomposition.
- `LinearMap.BilinForm.HalfLightlikeSplitting.changeScreen`, `nullTrans_changeScreen`,
  `nullTrans_changeScreen_eq_self_iff`, `screen_changeScreen_eq_self_iff`: screen-change
  transformation and exact shift formula for `nullTrans`.
- `LinearMap.BilinForm.lightlikeModel5Sign`, `lightlikeModel5Bilin`, `lightlikeModel5Subspace`,
  `lightlikeModel5Screen`, `lightlikeModel5Splitting`, `nullTrans_lightlikeModel5Splitting`:
  explicit `5`-dimensional half-lightlike splitting family of signature `(-1, -1, 1, 1, 1)`.
-/

public section
noncomputable section

namespace LinearMap.BilinForm

/-! ### 1. Radical, `r`-Lightlike, and Half-Lightlike Subspaces -/

section Radical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **radical** `Rad(W) = W ⊓ W⊥` of a subspace `W` with respect to a real bilinear form `B`. -/
def subspaceRadical (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) : Submodule ℝ V :=
  W ⊓ B.orthogonal W

theorem subspaceRadical_def (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) :
    B.subspaceRadical W = W ⊓ B.orthogonal W := by rfl

@[simp, grind =] theorem mem_subspaceRadical_iff {B : LinearMap.BilinForm ℝ V}
    {W : Submodule ℝ V} {v : V} :
    v ∈ B.subspaceRadical W ↔ v ∈ W ∧ ∀ w ∈ W, B w v = 0 := by
  rw [subspaceRadical_def]; exact Submodule.mem_inf.trans (and_congr_right' mem_orthogonal_iff)

/-- Symmetric membership characterization of `LinearMap.BilinForm.subspaceRadical`. -/
theorem IsSymm.mem_subspaceRadical_iff {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {W : Submodule ℝ V} {v : V} :
    v ∈ B.subspaceRadical W ↔ v ∈ W ∧ ∀ w ∈ W, B v w = 0 := by
  rw [BilinForm.mem_subspaceRadical_iff]
  exact and_congr_right' (forall₂_congr fun w _ ↦ by rw [hB.eq w v])

/-- The radical `B.subspaceRadical W` is contained in `W`. -/
theorem subspaceRadical_le_left (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) :
    B.subspaceRadical W ≤ W := by rw [subspaceRadical_def]; exact inf_le_left

/-- The radical `B.subspaceRadical W` is contained in `B.orthogonal W`. -/
theorem subspaceRadical_le_orthogonal (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) :
    B.subspaceRadical W ≤ B.orthogonal W := by rw [subspaceRadical_def]; exact inf_le_right

/-- Pairing any `w ∈ W` on the left against `v ∈ B.subspaceRadical W` vanishes. -/
theorem apply_eq_zero_of_mem_subspaceRadical {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}
    {w v : V} (hw : w ∈ W) (hv : v ∈ B.subspaceRadical W) : B w v = 0 :=
  (mem_subspaceRadical_iff.mp hv).2 w hw

/-- For symmetric `B`, pairing `v ∈ B.subspaceRadical W` on the left against `w ∈ W` vanishes. -/
theorem IsSymm.apply_eq_zero_of_mem_subspaceRadical {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {W : Submodule ℝ V} {v w : V} (hv : v ∈ B.subspaceRadical W) (hw : w ∈ W) : B v w = 0 := by
  rw [hB.eq v w]; exact BilinForm.apply_eq_zero_of_mem_subspaceRadical hw hv

/-- Every vector in `B.subspaceRadical W` is null (`B v v = 0`). -/
theorem apply_self_eq_zero_of_mem_subspaceRadical {B : LinearMap.BilinForm ℝ V}
    {W : Submodule ℝ V} {v : V} (hv : v ∈ B.subspaceRadical W) : B v v = 0 :=
  apply_eq_zero_of_mem_subspaceRadical (subspaceRadical_le_left B W hv) hv

/-- A subspace `W` is **`r`-lightlike** if its radical has positive finite dimension `r`. -/
def IsRLightlikeSubspace (B : LinearMap.BilinForm ℝ V) (r : ℕ) (W : Submodule ℝ V) : Prop :=
  0 < r ∧ Module.finrank ℝ (B.subspaceRadical W) = r

theorem isRLightlikeSubspace_def (B : LinearMap.BilinForm ℝ V) (r : ℕ) (W : Submodule ℝ V) :
    B.IsRLightlikeSubspace r W = (0 < r ∧ Module.finrank ℝ (B.subspaceRadical W) = r) := by rfl

@[simp, grind =] theorem isRLightlikeSubspace_iff {B : LinearMap.BilinForm ℝ V} {r : ℕ}
    {W : Submodule ℝ V} :
    B.IsRLightlikeSubspace r W ↔ 0 < r ∧ Module.finrank ℝ (B.subspaceRadical W) = r := by rfl

/-- A subspace `W` is **half-lightlike** if `finrank (Rad W) = 1` and `finrank W + 2 = finrank V`.
-/
def IsHalfLightlikeSubspace (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) : Prop :=
  Module.finrank ℝ (B.subspaceRadical W) = 1 ∧ Module.finrank ℝ W + 2 = Module.finrank ℝ V

theorem isHalfLightlikeSubspace_def (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) :
    B.IsHalfLightlikeSubspace W =
      (Module.finrank ℝ (B.subspaceRadical W) = 1 ∧
        Module.finrank ℝ W + 2 = Module.finrank ℝ V) := by rfl

@[simp, grind =] theorem isHalfLightlikeSubspace_iff {B : LinearMap.BilinForm ℝ V}
    {W : Submodule ℝ V} :
    B.IsHalfLightlikeSubspace W ↔
      Module.finrank ℝ (B.subspaceRadical W) = 1 ∧
        Module.finrank ℝ W + 2 = Module.finrank ℝ V := by rfl

/-- Every half-lightlike subspace is `1`-lightlike. -/
theorem IsHalfLightlikeSubspace.isRLightlikeSubspace {B : LinearMap.BilinForm ℝ V}
    {W : Submodule ℝ V} (hW : B.IsHalfLightlikeSubspace W) : B.IsRLightlikeSubspace 1 W :=
  ⟨Nat.zero_lt_one, (isHalfLightlikeSubspace_iff.mp hW).1⟩

/-- **Screen nondegeneracy**: if `B` is symmetric and `S ≤ W` is a direct-sum complement to
`B.subspaceRadical W` inside `W`, then `B.restrict S` is nondegenerate. -/
theorem nondegenerate_restrict_of_sup_subspaceRadical {B : LinearMap.BilinForm ℝ V}
    (hSymm : B.IsSymm) {W S : Submodule ℝ V} (hSW : S ≤ W)
    (hsup : B.subspaceRadical W ⊔ S = W) (hdisj : Disjoint (B.subspaceRadical W) S) :
    (B.restrict S).Nondegenerate := by
  refine B.nondegenerate_restrict_of_disjoint_orthogonal hSymm.isRefl ?_
  rw [Submodule.disjoint_def]; intro s hsS hsO
  have hsRad : s ∈ B.subspaceRadical W := by
    refine mem_subspaceRadical_iff.mpr ⟨hSW hsS, fun w hw ↦ ?_⟩
    rw [← hsup] at hw; obtain ⟨r, hr, s', hs', rfl⟩ := Submodule.mem_sup.mp hw
    rw [add_left, hSymm.apply_eq_zero_of_mem_subspaceRadical hr (hSW hsS),
      mem_orthogonal_iff.mp hsO s' hs', add_zero]
  exact hdisj.le_bot ⟨hsRad, hsS⟩

/-- Symmetry and nondegeneracy of `B.restrict S` for any complementary screen `S ≤ W`. -/
theorem isSymm_and_nondegenerate_restrict_of_sup_subspaceRadical {B : LinearMap.BilinForm ℝ V}
    (hSymm : B.IsSymm) {W S : Submodule ℝ V} (hSW : S ≤ W)
    (hsup : B.subspaceRadical W ⊔ S = W) (hdisj : Disjoint (B.subspaceRadical W) S) :
    (B.restrict S).IsSymm ∧ (B.restrict S).Nondegenerate :=
  ⟨hSymm.restrict S, nondegenerate_restrict_of_sup_subspaceRadical hSymm hSW hsup hdisj⟩

end Radical

section FiniteDimRadical
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- For a half-lightlike subspace `W` of a finite-dimensional nondegenerate bilinear space,
`B.orthogonal W` is `2`-dimensional. -/
theorem IsHalfLightlikeSubspace.finrank_orthogonal_eq_two {B : LinearMap.BilinForm ℝ V}
    (hnd : B.Nondegenerate) {W : Submodule ℝ V} (hW : B.IsHalfLightlikeSubspace W) :
    Module.finrank ℝ (B.orthogonal W) = 2 := by
  have horth := B.finrank_orthogonal hnd W
  have hcodim := (isHalfLightlikeSubspace_iff.mp hW).2
  omega

/-- For symmetric nondegenerate `B` in finite dimension, `Rad(W⊥) = Rad(W)`. -/
theorem subspaceRadical_orthogonal_eq {B : LinearMap.BilinForm ℝ V} (hSymm : B.IsSymm)
    (hnd : B.Nondegenerate) (W : Submodule ℝ V) :
    B.subspaceRadical (B.orthogonal W) = B.subspaceRadical W := by
  rw [subspaceRadical_def, subspaceRadical_def, B.orthogonal_orthogonal hnd hSymm.isRefl W,
    inf_comm]

/-- **Screen-transversal nondegeneracy**: any complement `Sperp ≤ B.orthogonal W` to `Rad(W)` in
`B.orthogonal W` has nondegenerate induced form `B.restrict Sperp`. -/
theorem nondegenerate_restrict_orthogonal_of_sup_subspaceRadical {B : LinearMap.BilinForm ℝ V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {W Sperp : Submodule ℝ V}
    (hSperp : Sperp ≤ B.orthogonal W) (hsup : B.subspaceRadical W ⊔ Sperp = B.orthogonal W)
    (hdisj : Disjoint (B.subspaceRadical W) Sperp) :
    (B.restrict Sperp).Nondegenerate := by
  rw [← B.subspaceRadical_orthogonal_eq hSymm hnd W] at hsup hdisj
  exact nondegenerate_restrict_of_sup_subspaceRadical hSymm hSperp hsup hdisj

/-- Symmetry and nondegeneracy of `B.restrict Sperp` for any complementary screen-transversal
`Sperp ≤ B.orthogonal W`. -/
theorem isSymm_and_nondegenerate_restrict_orthogonal_of_sup_subspaceRadical
    {B : LinearMap.BilinForm ℝ V} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    {W Sperp : Submodule ℝ V} (hSperp : Sperp ≤ B.orthogonal W)
    (hsup : B.subspaceRadical W ⊔ Sperp = B.orthogonal W)
    (hdisj : Disjoint (B.subspaceRadical W) Sperp) :
    (B.restrict Sperp).IsSymm ∧ (B.restrict Sperp).Nondegenerate :=
  ⟨hSymm.restrict Sperp,
    nondegenerate_restrict_orthogonal_of_sup_subspaceRadical hSymm hnd hSperp hsup hdisj⟩

end FiniteDimRadical

/-! ### 2. Duggal–Bejancu Half-Lightlike Splitting & Canonical Lightlike Transversal -/

section SplittingDef
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Duggal–Bejancu half-lightlike splitting** of `(V, B)` along a codimension-`2` half-lightlike
subspace `subspace`, bundling a nonzero radical generator `radGen`, a screen `screen`, and a
`1`-dimensional screen-transversal `screenTrans` generated by pseudo-unit `screenTransGen`. -/
@[ext]
structure HalfLightlikeSplitting (B : LinearMap.BilinForm ℝ V) where
  /-- The underlying half-lightlike subspace `W`. -/
  subspace : Submodule ℝ V
  /-- The chosen complementary screen subspace `S ≤ W`. -/
  screen : Submodule ℝ V
  /-- The chosen `1`-dimensional screen-transversal subspace `S⊥ ≤ B.orthogonal W`. -/
  screenTrans : Submodule ℝ V
  /-- Nonzero generator `E` of `B.subspaceRadical W`. -/
  radGen : V
  /-- Pseudo-unit generator `W⊥` of `screenTrans`. -/
  screenTransGen : V
  /-- Symmetry of `B`. -/
  isSymm : B.IsSymm
  /-- Nondegeneracy of `B`. -/
  nondegenerate : B.Nondegenerate
  /-- Nonvanishing of `radGen`. -/
  radGen_ne_zero : radGen ≠ 0
  /-- Identification `B.subspaceRadical subspace = ℝ ∙ radGen`. -/
  subspaceRadical_eq_span : B.subspaceRadical subspace = ℝ ∙ radGen
  /-- Containment `screen ≤ subspace`. -/
  screen_le : screen ≤ subspace
  /-- Direct-sum spanning `(ℝ ∙ radGen) ⊔ screen = subspace`. -/
  sup_screen : (ℝ ∙ radGen) ⊔ screen = subspace
  /-- Trivial intersection of `ℝ ∙ radGen` and `screen`. -/
  disjoint_screen : Disjoint (ℝ ∙ radGen) screen
  /-- Identification `screenTrans = ℝ ∙ screenTransGen`. -/
  screenTrans_eq_span : screenTrans = ℝ ∙ screenTransGen
  /-- Containment `screenTrans ≤ B.orthogonal subspace`. -/
  screenTrans_le_orthogonal : screenTrans ≤ B.orthogonal subspace
  /-- Direct-sum spanning `(ℝ ∙ radGen) ⊔ screenTrans = B.orthogonal subspace`. -/
  sup_screenTrans : (ℝ ∙ radGen) ⊔ screenTrans = B.orthogonal subspace
  /-- Trivial intersection of `ℝ ∙ radGen` and `screenTrans`. -/
  disjoint_screenTrans : Disjoint (ℝ ∙ radGen) screenTrans
  /-- Pseudo-unit normalization `B screenTransGen screenTransGen ^ 2 = 1`. -/
  screenTransSign_sq : B screenTransGen screenTransGen ^ 2 = 1

end SplittingDef

namespace HalfLightlikeSplitting

section AlgebraicProps
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  (H : B.HalfLightlikeSplitting)

/-- `H.radGen` belongs to `B.subspaceRadical H.subspace`. -/
theorem radGen_mem_subspaceRadical : H.radGen ∈ B.subspaceRadical H.subspace :=
  H.subspaceRadical_eq_span ▸ Submodule.mem_span_singleton_self H.radGen

/-- `H.radGen` belongs to `H.subspace`. -/
theorem radGen_mem_subspace : H.radGen ∈ H.subspace :=
  B.subspaceRadical_le_left H.subspace H.radGen_mem_subspaceRadical

/-- `H.radGen` belongs to `B.orthogonal H.subspace`. -/
theorem radGen_mem_orthogonal : H.radGen ∈ B.orthogonal H.subspace :=
  B.subspaceRadical_le_orthogonal H.subspace H.radGen_mem_subspaceRadical

/-- `H.screenTransGen` belongs to `H.screenTrans`. -/
theorem screenTransGen_mem_screenTrans : H.screenTransGen ∈ H.screenTrans :=
  H.screenTrans_eq_span ▸ Submodule.mem_span_singleton_self H.screenTransGen

/-- `H.screenTransGen` belongs to `B.orthogonal H.subspace`. -/
theorem screenTransGen_mem_orthogonal : H.screenTransGen ∈ B.orthogonal H.subspace :=
  H.screenTrans_le_orthogonal H.screenTransGen_mem_screenTrans

/-- `B H.screenTransGen H.screenTransGen ≠ 0`. -/
theorem apply_screenTransGen_self_ne_zero : B H.screenTransGen H.screenTransGen ≠ 0 := by
  intro h0; have hsq := H.screenTransSign_sq; rw [h0] at hsq; norm_num at hsq

/-- `H.screenTransGen` is nonzero. -/
theorem screenTransGen_ne_zero : H.screenTransGen ≠ 0 :=
  ne_zero_of_not_isOrtho_self H.screenTransGen H.apply_screenTransGen_self_ne_zero

@[simp, grind =] theorem apply_radGen_self : B H.radGen H.radGen = 0 :=
  B.apply_self_eq_zero_of_mem_subspaceRadical H.radGen_mem_subspaceRadical

/-- `H.radGen` is `B`-orthogonal on the left to `H.subspace`. -/
theorem apply_radGen_of_mem_subspace {w : V} (hw : w ∈ H.subspace) : B H.radGen w = 0 :=
  H.isSymm.apply_eq_zero_of_mem_subspaceRadical H.radGen_mem_subspaceRadical hw

/-- `H.radGen` is `B`-orthogonal on the right to `H.subspace`. -/
theorem apply_of_mem_subspace_radGen {w : V} (hw : w ∈ H.subspace) : B w H.radGen = 0 :=
  B.apply_eq_zero_of_mem_subspaceRadical hw H.radGen_mem_subspaceRadical

/-- `H.radGen` is `B`-orthogonal on the left to `B.orthogonal H.subspace`. -/
theorem apply_radGen_of_mem_orthogonal {u : V} (hu : u ∈ B.orthogonal H.subspace) :
    B H.radGen u = 0 := mem_orthogonal_iff.mp hu H.radGen H.radGen_mem_subspace

/-- `H.radGen` is `B`-orthogonal on the right to `B.orthogonal H.subspace`. -/
theorem apply_of_mem_orthogonal_radGen {u : V} (hu : u ∈ B.orthogonal H.subspace) :
    B u H.radGen = 0 := H.isSymm.eq u H.radGen ▸ H.apply_radGen_of_mem_orthogonal hu

@[simp, grind =] theorem apply_radGen_screenTransGen : B H.radGen H.screenTransGen = 0 :=
  H.apply_radGen_of_mem_orthogonal H.screenTransGen_mem_orthogonal

@[simp, grind =] theorem apply_screenTransGen_radGen : B H.screenTransGen H.radGen = 0 :=
  H.apply_of_mem_orthogonal_radGen H.screenTransGen_mem_orthogonal

/-- `H.screenTransGen` is `B`-orthogonal on the left to `H.subspace`. -/
theorem apply_screenTransGen_of_mem_subspace {w : V} (hw : w ∈ H.subspace) :
    B H.screenTransGen w = 0 :=
  H.isSymm.eq H.screenTransGen w ▸ mem_orthogonal_iff.mp H.screenTransGen_mem_orthogonal w hw

/-- `H.screenTransGen` is `B`-orthogonal on the right to `H.subspace`. -/
theorem apply_of_mem_subspace_screenTransGen {w : V} (hw : w ∈ H.subspace) :
    B w H.screenTransGen = 0 := mem_orthogonal_iff.mp H.screenTransGen_mem_orthogonal w hw

/-- The induced bilinear form `B.restrict H.screen` on the screen is nondegenerate. -/
theorem nondegenerate_restrict_screen : (B.restrict H.screen).Nondegenerate := by
  refine B.nondegenerate_restrict_of_sup_subspaceRadical H.isSymm H.screen_le ?_ ?_
  · rw [H.subspaceRadical_eq_span]; exact H.sup_screen
  · rw [H.subspaceRadical_eq_span]; exact H.disjoint_screen

/-- The induced bilinear form `B.restrict H.screenTrans` is nondegenerate. -/
theorem nondegenerate_restrict_screenTrans : (B.restrict H.screenTrans).Nondegenerate := by
  refine B.nondegenerate_restrict_of_disjoint_orthogonal H.isSymm.isRefl ?_
  rw [H.screenTrans_eq_span, disjoint_iff]
  exact span_singleton_inf_orthogonal_eq_bot H.apply_screenTransGen_self_ne_zero

/-- The subspace radical of `H.subspace` has dimension `1`. -/
theorem finrank_subspaceRadical : Module.finrank ℝ (B.subspaceRadical H.subspace) = 1 := by
  rw [H.subspaceRadical_eq_span, finrank_span_singleton H.radGen_ne_zero]

/-- The screen-transversal line `H.screenTrans` has dimension `1`. -/
theorem finrank_screenTrans : Module.finrank ℝ H.screenTrans = 1 := by
  rw [H.screenTrans_eq_span, finrank_span_singleton H.screenTransGen_ne_zero]

/-- Linear functional `v ↦ B v H.radGen` extracting the `H.nullTrans` component of `v : V`. -/
def nullTransCoeff : V →ₗ[ℝ] ℝ := B.flip H.radGen

theorem nullTransCoeff_def : H.nullTransCoeff = B.flip H.radGen := by rfl

theorem nullTransCoeff_apply (v : V) : H.nullTransCoeff v = B v H.radGen := by rfl

@[simp, grind =] theorem nullTransCoeff_screenTransGen : H.nullTransCoeff H.screenTransGen = 0 :=
  H.nullTransCoeff_apply _ ▸ H.apply_screenTransGen_radGen

@[simp, grind =] theorem nullTransCoeff_radGen : H.nullTransCoeff H.radGen = 0 :=
  H.nullTransCoeff_apply _ ▸ H.apply_radGen_self

@[simp, grind =] theorem nullTransCoeff_coe_subspace (X : H.subspace) :
    H.nullTransCoeff (X : V) = 0 := H.nullTransCoeff_apply _ ▸ H.apply_of_mem_subspace_radGen X.2

/-- Linear functional `v ↦ B H.screenTransGen H.screenTransGen * B v H.screenTransGen` extracting
the `H.screenTransGen` component of `v : V`. -/
def screenTransCoeff : V →ₗ[ℝ] ℝ :=
  B H.screenTransGen H.screenTransGen • B.flip H.screenTransGen

theorem screenTransCoeff_def :
    H.screenTransCoeff = B H.screenTransGen H.screenTransGen • B.flip H.screenTransGen := by rfl

theorem screenTransCoeff_apply (v : V) :
    H.screenTransCoeff v = B H.screenTransGen H.screenTransGen * B v H.screenTransGen := by rfl

@[simp, grind =] theorem screenTransCoeff_screenTransGen :
    H.screenTransCoeff H.screenTransGen = 1 := by
  simpa only [H.screenTransCoeff_apply, sq] using H.screenTransSign_sq

@[simp, grind =] theorem screenTransCoeff_radGen : H.screenTransCoeff H.radGen = 0 := by
  rw [H.screenTransCoeff_apply, H.apply_radGen_screenTransGen, mul_zero]

@[simp, grind =] theorem screenTransCoeff_coe_subspace (X : H.subspace) :
    H.screenTransCoeff (X : V) = 0 := by
  rw [H.screenTransCoeff_apply, H.apply_of_mem_subspace_screenTransGen X.2, mul_zero]

private theorem disjoint_screen_sup_screenTrans_orthogonal :
    Disjoint (H.screen ⊔ H.screenTrans) (B.orthogonal (H.screen ⊔ H.screenTrans)) := by
  rw [Submodule.disjoint_def]; intro x hxSup hxOrth
  obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.mp hxSup
  have hs0 : s = 0 := congrArg Subtype.val <|
    H.nondegenerate_restrict_screen.2 ⟨s, hs⟩ fun ⟨s', hs'⟩ ↦ by
      have h0 := mem_orthogonal_iff.mp hxOrth s' (Submodule.mem_sup_left hs')
      rwa [add_right, mem_orthogonal_iff.mp (H.screenTrans_le_orthogonal hu) s' (H.screen_le hs'),
        add_zero] at h0
  subst hs0; rw [zero_add] at hxOrth ⊢
  exact congrArg Subtype.val <| H.nondegenerate_restrict_screenTrans.2 ⟨u, hu⟩ fun ⟨u', hu'⟩ ↦
    mem_orthogonal_iff.mp hxOrth u' (Submodule.mem_sup_right hu')

private theorem mem_orthogonal_screen_sup_screenTrans_iff {v : V} :
    v ∈ B.orthogonal (H.screen ⊔ H.screenTrans) ↔
      (∀ s ∈ H.screen, B v s = 0) ∧ B v H.screenTransGen = 0 := by
  rw [mem_orthogonal_iff]
  refine ⟨fun h ↦ ⟨fun s hs ↦ H.isSymm.eq v s ▸ h s (Submodule.mem_sup_left hs),
    H.isSymm.eq v _ ▸ h _ (Submodule.mem_sup_right H.screenTransGen_mem_screenTrans)⟩,
    fun ⟨hs, hw⟩ x hx ↦ ?_⟩
  obtain ⟨s, hsS, u, huT, rfl⟩ := Submodule.mem_sup.mp hx
  rw [H.screenTrans_eq_span] at huT; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huT
  rw [add_left, smul_left, H.isSymm.eq s v, hs s hsS, H.isSymm.eq H.screenTransGen v, hw]; ring

end AlgebraicProps

section FiniteDimSplitting
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V} (H : B.HalfLightlikeSplitting)

/-- The orthogonal complement `B.orthogonal H.subspace` has dimension `2`. -/
theorem finrank_orthogonal_subspace : Module.finrank ℝ (B.orthogonal H.subspace) = 2 := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ H.radGen) H.screenTrans
  rw [H.sup_screenTrans, H.disjoint_screenTrans.eq_bot, finrank_bot ℝ V, add_zero,
    finrank_span_singleton H.radGen_ne_zero, H.finrank_screenTrans] at hsup
  omega

/-- The half-lightlike subspace `H.subspace` has codimension `2` in `V`. -/
theorem finrank_subspace_add_two : Module.finrank ℝ H.subspace + 2 = Module.finrank ℝ V := by
  have horth := B.finrank_add_finrank_orthogonal' H.subspace
  rwa [H.nondegenerate.ker_eq_bot, inf_bot_eq, finrank_bot ℝ V, add_zero,
    H.finrank_orthogonal_subspace] at horth

/-- Every `HalfLightlikeSplitting` has an underlying `IsHalfLightlikeSubspace`. -/
theorem isHalfLightlikeSubspace : B.IsHalfLightlikeSubspace H.subspace :=
  isHalfLightlikeSubspace_iff.mpr ⟨H.finrank_subspaceRadical, H.finrank_subspace_add_two⟩

/-- Every `HalfLightlikeSplitting` has a `1`-lightlike underlying subspace. -/
theorem isRLightlikeSubspace : B.IsRLightlikeSubspace 1 H.subspace :=
  H.isHalfLightlikeSubspace.isRLightlikeSubspace

private theorem finrank_orthogonal_screen_sup_screenTrans :
    Module.finrank ℝ (B.orthogonal (H.screen ⊔ H.screenTrans)) = 2 := by
  have hdisjST : Disjoint H.screen H.screenTrans := Submodule.disjoint_def.mpr fun s hs hu ↦
    congrArg Subtype.val <| H.nondegenerate_restrict_screen.2 ⟨s, hs⟩ fun ⟨s', hs'⟩ ↦
      mem_orthogonal_iff.mp (H.screenTrans_le_orthogonal hu) s' (H.screen_le hs')
  have hdimSub := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ H.radGen) H.screen
  rw [H.sup_screen, H.disjoint_screen.eq_bot, finrank_bot ℝ V, add_zero,
    finrank_span_singleton H.radGen_ne_zero] at hdimSub
  have hdimSup := Submodule.finrank_sup_add_finrank_inf_eq H.screen H.screenTrans
  rw [hdisjST.eq_bot, finrank_bot ℝ V, add_zero, H.finrank_screenTrans] at hdimSup
  have horth := B.finrank_add_finrank_orthogonal' (H.screen ⊔ H.screenTrans)
  rw [H.nondegenerate.ker_eq_bot, inf_bot_eq, finrank_bot ℝ V, add_zero] at horth
  have hcodim := H.finrank_subspace_add_two
  omega

/-- **Duggal–Bejancu Lightlike Transversal Theorem**: for any `HalfLightlikeSplitting`, there
exists a unique vector `N : V` orthogonal to `H.screen` and `H.screenTransGen` satisfying
`B H.radGen N = 1` and `B N N = 0`. -/
theorem existsUnique_nullTrans :
    ∃! N : V, (∀ s ∈ H.screen, B N s = 0) ∧ B N H.screenTransGen = 0 ∧
      B H.radGen N = 1 ∧ B N N = 0 := by
  let P := B.orthogonal (H.screen ⊔ H.screenTrans)
  have hComplPU : IsCompl P (B.orthogonal P) := by
    rw [B.orthogonal_orthogonal H.nondegenerate H.isSymm.isRefl]
    exact ((B.isCompl_orthogonal_iff_disjoint H.isSymm.isRefl).mpr
      H.disjoint_screen_sup_screenTrans_orthogonal).symm
  have hndP : (B.restrict P).Nondegenerate :=
    (B.restrict_nondegenerate_iff_isCompl_orthogonal H.isSymm.isRefl).mpr hComplPU
  have hradP : H.radGen ∈ P := H.mem_orthogonal_screen_sup_screenTrans_iff.mpr
    ⟨fun s hs ↦ H.apply_radGen_of_mem_subspace (H.screen_le hs), H.apply_radGen_screenTransGen⟩
  have heNe : (⟨H.radGen, hradP⟩ : P) ≠ 0 := fun h ↦ H.radGen_ne_zero (congrArg Subtype.val h)
  obtain ⟨z, hz⟩ : ∃ z : P, B.restrict P ⟨H.radGen, hradP⟩ z ≠ 0 := by
    by_contra! hcon; exact heNe (hndP.1 ⟨H.radGen, hradP⟩ hcon)
  let v₀ : P := (B H.radGen z)⁻¹ • z
  have hv₀ : B H.radGen v₀ = 1 := by
    change B H.radGen ((B H.radGen z)⁻¹ • (z : V)) = 1
    have hz' : B H.radGen z ≠ 0 := hz; rw [smul_right, inv_mul_cancel₀ hz']
  let N : V := (v₀ : V) - (B v₀ v₀ / 2) • H.radGen
  have hNP : N ∈ P := P.sub_mem v₀.2 (P.smul_mem _ hradP)
  have hNP_iff := H.mem_orthogonal_screen_sup_screenTrans_iff.mp hNP
  have hEN : B H.radGen N = 1 := by
    simp only [N, sub_right, smul_right, hv₀, H.apply_radGen_self, mul_zero, sub_zero]
  have hNN : B N N = 0 := by
    simp only [N, sub_left, sub_right, smul_left, smul_right, H.isSymm.eq (v₀ : V) H.radGen,
      hv₀, H.apply_radGen_self]; ring
  refine ⟨N, ⟨hNP_iff.1, hNP_iff.2, hEN, hNN⟩, fun N' ⟨hN's, hN'w, hEN', hN'N'⟩ ↦ ?_⟩
  have hN'P : N' ∈ P := H.mem_orthogonal_screen_sup_screenTrans_iff.mpr ⟨hN's, hN'w⟩
  have hli : LinearIndependent ℝ ![(⟨H.radGen, hradP⟩ : P), ⟨N, hNP⟩] := by
    refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ?_
    have hval : a • H.radGen + b • N = 0 := congrArg Subtype.val hab
    have hb0 : b = 0 := by
      have h1 := congrArg (B H.radGen) hval
      simp only [add_right, smul_right, H.apply_radGen_self, hEN, zero_right] at h1; linarith
    subst hb0; refine ⟨?_, rfl⟩
    have h2 := congrArg (fun x ↦ B x N) hval
    simpa only [smul_left, zero_smul, add_zero, hEN, zero_left, mul_one] using h2
  have hrange : Set.range ![(⟨H.radGen, hradP⟩ : P), ⟨N, hNP⟩] =
      ({⟨H.radGen, hradP⟩, ⟨N, hNP⟩} : Set P) := by ext; simp [or_comm]
  have hspan_top : Submodule.span ℝ ({(⟨H.radGen, hradP⟩ : P), ⟨N, hNP⟩} : Set P) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin,
      H.finrank_orthogonal_screen_sup_screenTrans])
  obtain ⟨α, β, hpair⟩ := Submodule.mem_span_pair.mp
    (hspan_top.symm ▸ (Submodule.mem_top : (⟨N', hN'P⟩ : P) ∈ ⊤))
  have hN'eq : N' = α • H.radGen + β • N := (congrArg Subtype.val hpair).symm
  have hβ : β = 1 := by
    have h1 := hEN'
    rw [hN'eq, add_right, smul_right, smul_right, H.apply_radGen_self, hEN] at h1; linarith
  have hα : α = 0 := by
    have h2 := hN'N'; have hNE : B N H.radGen = 1 := H.isSymm.eq N H.radGen ▸ hEN
    rw [hN'eq, hβ, one_smul, add_left, add_right, add_right, smul_left, smul_right, smul_left,
      smul_right, H.apply_radGen_self, hNE, hEN, hNN] at h2; linarith
  rw [hN'eq, hα, hβ, zero_smul, one_smul, zero_add]

/-- The **canonical lightlike transversal vector** `N : V` of a `HalfLightlikeSplitting`. -/
def nullTrans : V := H.existsUnique_nullTrans.choose

theorem nullTrans_def : H.nullTrans = H.existsUnique_nullTrans.choose := by rfl

/-- Defining specification of `HalfLightlikeSplitting.nullTrans`. -/
theorem nullTrans_spec :
    (∀ s ∈ H.screen, B H.nullTrans s = 0) ∧ B H.nullTrans H.screenTransGen = 0 ∧
      B H.radGen H.nullTrans = 1 ∧ B H.nullTrans H.nullTrans = 0 :=
  H.existsUnique_nullTrans.choose_spec.1

/-- Uniqueness of `HalfLightlikeSplitting.nullTrans`. -/
theorem nullTrans_unique {N : V} (hs : ∀ s ∈ H.screen, B N s = 0)
    (hw : B N H.screenTransGen = 0) (he : B H.radGen N = 1) (hnn : B N N = 0) :
    N = H.nullTrans := H.existsUnique_nullTrans.choose_spec.2 N ⟨hs, hw, he, hnn⟩

/-- Equivalence characterization of `HalfLightlikeSplitting.nullTrans`. -/
theorem eq_nullTrans_iff (N : V) :
    N = H.nullTrans ↔
      (∀ s ∈ H.screen, B N s = 0) ∧ B N H.screenTransGen = 0 ∧
        B H.radGen N = 1 ∧ B N N = 0 :=
  ⟨fun h ↦ h ▸ H.nullTrans_spec, fun ⟨hs, hw, he, hnn⟩ ↦ H.nullTrans_unique hs hw he hnn⟩

@[simp, grind =] theorem apply_radGen_nullTrans : B H.radGen H.nullTrans = 1 :=
  H.nullTrans_spec.2.2.1

@[simp, grind =] theorem apply_nullTrans_radGen : B H.nullTrans H.radGen = 1 :=
  H.isSymm.eq H.nullTrans H.radGen ▸ H.apply_radGen_nullTrans

@[simp, grind =] theorem apply_nullTrans_self : B H.nullTrans H.nullTrans = 0 :=
  H.nullTrans_spec.2.2.2

@[simp, grind =] theorem apply_nullTrans_screenTransGen : B H.nullTrans H.screenTransGen = 0 :=
  H.nullTrans_spec.2.1

@[simp, grind =] theorem apply_screenTransGen_nullTrans : B H.screenTransGen H.nullTrans = 0 :=
  H.isSymm.eq H.screenTransGen H.nullTrans ▸ H.apply_nullTrans_screenTransGen

/-- `H.nullTrans` is `B`-orthogonal on the left to `H.screen`. -/
theorem apply_nullTrans_of_mem_screen {s : V} (hs : s ∈ H.screen) : B H.nullTrans s = 0 :=
  H.nullTrans_spec.1 s hs

/-- `H.nullTrans` is `B`-orthogonal on the right to `H.screen`. -/
theorem apply_of_mem_screen_nullTrans {s : V} (hs : s ∈ H.screen) : B s H.nullTrans = 0 :=
  H.isSymm.eq s H.nullTrans ▸ H.apply_nullTrans_of_mem_screen hs

/-- `H.nullTrans` is nonzero. -/
theorem nullTrans_ne_zero : H.nullTrans ≠ 0 := by
  intro h0; have h1 := H.apply_radGen_nullTrans; rw [h0, zero_right] at h1; exact zero_ne_one h1

/-- `H.nullTrans` is transversal (`∉ H.subspace`). -/
theorem nullTrans_notMem_subspace : H.nullTrans ∉ H.subspace := by
  intro hmem; exact one_ne_zero (H.apply_radGen_nullTrans ▸ H.apply_radGen_of_mem_subspace hmem)

/-! ### 3. Direct-Sum Decompositions & Constructive Linear Projections -/

/-- The **radical `1`-form** `λ : H.subspace →ₗ[ℝ] ℝ` sending `X ↦ B X H.nullTrans`. -/
def radForm : H.subspace →ₗ[ℝ] ℝ := (B.flip H.nullTrans).comp H.subspace.subtype

theorem radForm_def : H.radForm = (B.flip H.nullTrans).comp H.subspace.subtype := by rfl

theorem radForm_apply (X : H.subspace) : H.radForm X = B (X : V) H.nullTrans := by rfl

@[simp, grind =] theorem radForm_radGen (h : H.radGen ∈ H.subspace) :
    H.radForm ⟨H.radGen, h⟩ = 1 := H.radForm_apply _ ▸ H.apply_radGen_nullTrans

@[simp, grind =] theorem radForm_inclusion_screen (s : H.screen) :
    H.radForm (Submodule.inclusion H.screen_le s) = 0 :=
  H.radForm_apply _ ▸ H.apply_of_mem_screen_nullTrans s.2

/-- `H.radForm` vanishes on any `X : H.subspace` lying in `H.screen`. -/
theorem radForm_of_mem_screen {X : H.subspace} (hX : (X : V) ∈ H.screen) : H.radForm X = 0 :=
  H.radForm_apply _ ▸ H.apply_of_mem_screen_nullTrans hX

/-- The **screen projection** `P : H.subspace →ₗ[ℝ] H.subspace` onto `H.screen` along `ℝ ∙ E`. -/
def screenProj : H.subspace →ₗ[ℝ] H.subspace :=
  LinearMap.id - H.radForm.smulRight ⟨H.radGen, H.radGen_mem_subspace⟩

theorem screenProj_def :
    H.screenProj = LinearMap.id - H.radForm.smulRight ⟨H.radGen, H.radGen_mem_subspace⟩ := by rfl

theorem screenProj_apply (X : H.subspace) :
    H.screenProj X = X - H.radForm X • ⟨H.radGen, H.radGen_mem_subspace⟩ := by rfl

/-- Every image `H.screenProj X` belongs to `H.screen`. -/
@[simp] theorem coe_screenProj_mem_screen (X : H.subspace) : (H.screenProj X : V) ∈ H.screen := by
  have hx : (X : V) ∈ (ℝ ∙ H.radGen) ⊔ H.screen := by rw [H.sup_screen]; exact X.2
  obtain ⟨u, hu, s, hs, hsum⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hrad : H.radForm X = c := by
    rw [H.radForm_apply, ← hsum, add_left, smul_left, H.apply_radGen_nullTrans,
      H.apply_of_mem_screen_nullTrans hs, mul_one, add_zero]
  have hval : (H.screenProj X : V) = s := by
    rw [H.screenProj_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower, ← hsum, hrad,
      add_sub_cancel_left]
  rwa [hval]

@[simp, grind =] theorem radForm_screenProj (X : H.subspace) :
    H.radForm (H.screenProj X) = 0 := H.radForm_of_mem_screen (H.coe_screenProj_mem_screen X)

@[simp, grind =] theorem screenProj_radGen (h : H.radGen ∈ H.subspace) :
    H.screenProj ⟨H.radGen, h⟩ = 0 := by
  rw [H.screenProj_apply, H.radForm_radGen, one_smul]; exact sub_self _

/-- `H.screenProj` fixes every vector in `H.screen`. -/
theorem screenProj_of_mem_screen {X : H.subspace} (hX : (X : V) ∈ H.screen) :
    H.screenProj X = X := by
  rw [H.screenProj_apply, H.radForm_of_mem_screen hX, zero_smul, sub_zero]

@[simp, grind =] theorem screenProj_inclusion_screen (s : H.screen) :
    H.screenProj (Submodule.inclusion H.screen_le s) = Submodule.inclusion H.screen_le s :=
  H.screenProj_of_mem_screen s.2

@[simp, grind =] theorem screenProj_idem (X : H.subspace) :
    H.screenProj (H.screenProj X) = H.screenProj X :=
  H.screenProj_of_mem_screen (H.coe_screenProj_mem_screen X)

/-- Tangential decomposition `X = H.screenProj X + H.radForm X • ⟨H.radGen, _⟩`. -/
theorem eq_screenProj_add_radForm_smul (X : H.subspace) :
    X = H.screenProj X + H.radForm X • ⟨H.radGen, H.radGen_mem_subspace⟩ := by
  rw [H.screenProj_apply, sub_add_cancel]

/-- Uniqueness of the tangential decomposition along `H.screen` and `ℝ ∙ H.radGen`. -/
theorem eq_screenProj_and_radForm_iff (X S : H.subspace) (hS : (S : V) ∈ H.screen) (c : ℝ) :
    X = S + c • ⟨H.radGen, H.radGen_mem_subspace⟩ ↔ S = H.screenProj X ∧ c = H.radForm X := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, ← H.eq_screenProj_add_radForm_smul]⟩
  have hc : c = H.radForm X := by
    rw [h, map_add, map_smul, H.radForm_of_mem_screen hS, H.radForm_radGen, smul_eq_mul,
      mul_one, zero_add]
  exact ⟨by rw [H.screenProj_apply, ← hc, h, add_sub_cancel_right], hc⟩

private theorem sub_transversal_mem_subspace (v : V) :
    v - H.nullTransCoeff v • H.nullTrans - H.screenTransCoeff v • H.screenTransGen ∈
      H.subspace := by
  rw [← B.orthogonal_orthogonal H.nondegenerate H.isSymm.isRefl H.subspace, mem_orthogonal_iff]
  intro u hu; rw [← H.sup_screenTrans] at hu
  obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hr
  rw [H.screenTrans_eq_span] at hw; obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hE : B H.radGen
      (v - H.nullTransCoeff v • H.nullTrans - H.screenTransCoeff v • H.screenTransGen) = 0 := by
    simp only [sub_right, smul_right, H.nullTransCoeff_apply, H.isSymm.eq H.radGen v,
      H.apply_radGen_nullTrans, H.apply_radGen_screenTransGen, mul_one, mul_zero, sub_self]
  have hW : B H.screenTransGen
      (v - H.nullTransCoeff v • H.nullTrans - H.screenTransCoeff v • H.screenTransGen) = 0 := by
    simp only [sub_right, smul_right, H.screenTransCoeff_apply, H.isSymm.eq H.screenTransGen v,
      H.apply_screenTransGen_nullTrans, mul_zero, sub_zero]
    calc B v H.screenTransGen -
          B H.screenTransGen H.screenTransGen * B v H.screenTransGen *
            B H.screenTransGen H.screenTransGen
        = B v H.screenTransGen * (1 - B H.screenTransGen H.screenTransGen ^ 2) := by ring
      _ = 0 := by rw [H.screenTransSign_sq, sub_self, mul_zero]
  rw [add_left, smul_left, smul_left, hE, hW, mul_zero, mul_zero, add_zero]

/-- The **ambient tangential projection** `V →ₗ[ℝ] H.subspace` along `ℝ ∙ N ⊕ ℝ ∙ W⊥`. -/
def ambientTanProj : V →ₗ[ℝ] H.subspace :=
  LinearMap.codRestrict H.subspace
    (LinearMap.id - H.nullTransCoeff.smulRight H.nullTrans -
      H.screenTransCoeff.smulRight H.screenTransGen) H.sub_transversal_mem_subspace

theorem ambientTanProj_def (v : V) :
    (H.ambientTanProj v : V) =
      v - H.nullTransCoeff v • H.nullTrans - H.screenTransCoeff v • H.screenTransGen := by rfl

theorem coe_ambientTanProj (v : V) :
    (H.ambientTanProj v : V) =
      v - H.nullTransCoeff v • H.nullTrans - H.screenTransCoeff v • H.screenTransGen := by rfl

@[simp, grind =] theorem nullTransCoeff_nullTrans : H.nullTransCoeff H.nullTrans = 1 :=
  H.nullTransCoeff_apply _ ▸ H.apply_nullTrans_radGen

@[simp, grind =] theorem screenTransCoeff_nullTrans : H.screenTransCoeff H.nullTrans = 0 := by
  rw [H.screenTransCoeff_apply, H.apply_nullTrans_screenTransGen, mul_zero]

@[simp, grind =] theorem ambientTanProj_coe_subspace (X : H.subspace) :
    H.ambientTanProj (X : V) = X := by
  ext; rw [H.coe_ambientTanProj, H.nullTransCoeff_coe_subspace, H.screenTransCoeff_coe_subspace,
    zero_smul, zero_smul, sub_zero, sub_zero]

@[simp, grind =] theorem ambientTanProj_nullTrans : H.ambientTanProj H.nullTrans = 0 := by
  ext; rw [H.coe_ambientTanProj, H.nullTransCoeff_nullTrans, H.screenTransCoeff_nullTrans,
    one_smul, zero_smul, sub_self, sub_zero, Submodule.coe_zero]

@[simp, grind =] theorem ambientTanProj_screenTransGen :
    H.ambientTanProj H.screenTransGen = 0 := by
  ext; rw [H.coe_ambientTanProj, H.nullTransCoeff_screenTransGen, H.screenTransCoeff_screenTransGen,
    zero_smul, one_smul, sub_zero, sub_self, Submodule.coe_zero]

/-- **Ambient direct-sum decomposition**: every `v : V` splits into its tangential, `N`, and `W⊥`
parts. -/
theorem eq_ambientTanProj_add_transversal (v : V) :
    v = (H.ambientTanProj v : V) + H.nullTransCoeff v • H.nullTrans +
      H.screenTransCoeff v • H.screenTransGen := by rw [H.coe_ambientTanProj]; abel

/-- **Uniqueness of the ambient decomposition** `V = H.subspace ⊕ ℝ ∙ N ⊕ ℝ ∙ W⊥`. -/
theorem eq_ambientTanProj_and_coeffs_iff (v : V) (X : H.subspace) (a b : ℝ) :
    v = (X : V) + a • H.nullTrans + b • H.screenTransGen ↔
      X = H.ambientTanProj v ∧ a = H.nullTransCoeff v ∧ b = H.screenTransCoeff v := by
  refine ⟨fun hv ↦ ?_, fun ⟨hX, ha, hb⟩ ↦ by
    rw [hX, ha, hb, ← H.eq_ambientTanProj_add_transversal]⟩
  have ha : a = H.nullTransCoeff v := by
    have h1 := congrArg H.nullTransCoeff hv
    simp only [map_add, map_smul, H.nullTransCoeff_coe_subspace, H.nullTransCoeff_nullTrans,
      H.nullTransCoeff_screenTransGen, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero] at h1
    exact h1.symm
  have hb : b = H.screenTransCoeff v := by
    have h2 := congrArg H.screenTransCoeff hv
    simp only [map_add, map_smul, H.screenTransCoeff_coe_subspace, H.screenTransCoeff_nullTrans,
      H.screenTransCoeff_screenTransGen, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h2
    exact h2.symm
  exact ⟨Subtype.ext (by rw [H.coe_ambientTanProj, ← ha, ← hb, hv]; abel), ha, hb⟩

end FiniteDimSplitting

/-! ### 4. Quasi-Orthonormal Basis & Endomorphism Trace Decomposition -/

section QuasiOrthonormal
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  (H : B.HalfLightlikeSplitting)

private def screenSubmodule : Submodule ℝ H.subspace := H.screen.comap H.subspace.subtype

private theorem isCompl_radSpan_screenSubmodule :
    IsCompl (ℝ ∙ (⟨H.radGen, H.radGen_mem_subspace⟩ : H.subspace)) H.screenSubmodule := by
  refine ⟨Submodule.disjoint_def.mpr fun x hxR hxS ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxR
    exact Subtype.ext (H.disjoint_screen.le_bot ⟨Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, hxS⟩)
  · have hx : (x : V) ∈ (ℝ ∙ H.radGen) ⊔ H.screen := by rw [H.sup_screen]; exact x.2
    obtain ⟨r, hr, s, hs, hsum⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hr
    exact Submodule.mem_sup.mpr ⟨c • ⟨H.radGen, H.radGen_mem_subspace⟩,
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, ⟨s, H.screen_le hs⟩, hs, Subtype.ext hsum⟩

private def screenSubmoduleEquiv : H.screen ≃ₗ[ℝ] H.screenSubmodule where
  toFun s := ⟨⟨s.1, H.screen_le s.2⟩, s.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun s := ⟨s.1.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The **quasi-orthonormal basis** of `H.subspace` indexed by `Option ι` adjoining `none ↦ E` to
any basis `some i ↦ b i` of `H.screen`. -/
def quasiOrthonormalBasis {ι : Type*} (b : Module.Basis ι ℝ H.screen) :
    Module.Basis (Option ι) ℝ H.subspace :=
  let heNe : (⟨H.radGen, H.radGen_mem_subspace⟩ : H.subspace) ≠ 0 :=
    fun h ↦ H.radGen_ne_zero (congrArg Subtype.val h)
  let bRad : Module.Basis Unit ℝ (ℝ ∙ (⟨H.radGen, H.radGen_mem_subspace⟩ : H.subspace)) :=
    (Module.Basis.singleton Unit ℝ).map
      (LinearEquiv.toSpanNonzeroSingleton ℝ H.subspace ⟨H.radGen, H.radGen_mem_subspace⟩ heNe)
  (((b.map H.screenSubmoduleEquiv).prod bRad).map
    (Submodule.prodEquivOfIsCompl H.screenSubmodule
      (ℝ ∙ (⟨H.radGen, H.radGen_mem_subspace⟩ : H.subspace))
      H.isCompl_radSpan_screenSubmodule.symm)).reindex (Equiv.optionEquivSumPUnit ι).symm

@[simp, grind =] theorem quasiOrthonormalBasis_none {ι : Type*} (b : Module.Basis ι ℝ H.screen) :
    H.quasiOrthonormalBasis b none = ⟨H.radGen, H.radGen_mem_subspace⟩ := by
  ext; simp [quasiOrthonormalBasis, Equiv.optionEquivSumPUnit]

@[simp, grind =] theorem quasiOrthonormalBasis_some {ι : Type*} (b : Module.Basis ι ℝ H.screen)
    (i : ι) : H.quasiOrthonormalBasis b (some i) = ⟨b i, H.screen_le (b i).2⟩ := by
  ext; simp [quasiOrthonormalBasis, Equiv.optionEquivSumPUnit, screenSubmoduleEquiv]

theorem quasiOrthonormalBasis_def {ι : Type*} (b : Module.Basis ι ℝ H.screen) (o : Option ι) :
    H.quasiOrthonormalBasis b o =
      o.elim ⟨H.radGen, H.radGen_mem_subspace⟩ (fun i ↦ ⟨b i, H.screen_le (b i).2⟩) := by
  cases o <;> simp

/-- The bilinear form on `H.screen` induced by `L : Module.End ℝ H.subspace`, sending
`(s₁, s₂) ↦ B (L ⟨s₁, _⟩ : V) s₂`. -/
def screenInducedBilin (L : Module.End ℝ H.subspace) : LinearMap.BilinForm ℝ H.screen :=
  B.comp (H.subspace.subtype.comp (L.comp (Submodule.inclusion H.screen_le))) H.screen.subtype

theorem screenInducedBilin_def (L : Module.End ℝ H.subspace) :
    H.screenInducedBilin L =
      B.comp (H.subspace.subtype.comp (L.comp (Submodule.inclusion H.screen_le)))
        H.screen.subtype := by rfl

@[simp, grind =] theorem screenInducedBilin_apply (L : Module.End ℝ H.subspace)
    (s₁ s₂ : H.screen) :
    H.screenInducedBilin L s₁ s₂ = B (L ⟨s₁, H.screen_le s₁.2⟩ : V) s₂ := by rfl

end QuasiOrthonormal

section TraceDecomp
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V} (H : B.HalfLightlikeSplitting)

private theorem eq_radForm_smul_add_sum_quasiOrthonormalBasis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ H.screen) (X : H.subspace) :
    X = H.radForm X • H.quasiOrthonormalBasis b none +
      ∑ i : ι, (b.repr ⟨(H.screenProj X : V), H.coe_screenProj_mem_screen X⟩ i) •
        H.quasiOrthonormalBasis b (some i) := by
  let S : H.screen := ⟨(H.screenProj X : V), H.coe_screenProj_mem_screen X⟩
  have hS : H.screenProj X = Submodule.inclusion H.screen_le S := rfl
  have hexp : Submodule.inclusion H.screen_le S =
      ∑ i : ι, (b.repr S i) • H.quasiOrthonormalBasis b (some i) := by
    conv_lhs => rw [← b.sum_repr S]
    simp only [map_sum, map_smul, quasiOrthonormalBasis_some]; rfl
  rw [quasiOrthonormalBasis_none, ← hexp, ← hS, add_comm, ← H.eq_screenProj_add_radForm_smul]

private theorem quasiOrthonormalBasis_repr_none {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ H.screen) (X : H.subspace) :
    (H.quasiOrthonormalBasis b).repr X none = H.radForm X := by
  cases nonempty_fintype ι
  have hsum : ∀ g : ι → Option ι →₀ ℝ, (∑ x : ι, g x) none = ∑ x : ι, g x none :=
    fun g ↦ map_sum (Finsupp.lapply (R := ℝ) (M := ℝ) none) g Finset.univ
  conv_lhs => rw [H.eq_radForm_smul_add_sum_quasiOrthonormalBasis b X]
  simp only [map_add, map_smul, map_sum, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.add_apply, Finsupp.single_eq_same, hsum, Finsupp.single_apply, reduceCtorEq,
    ite_false, Finset.sum_const_zero, add_zero]

private theorem quasiOrthonormalBasis_repr_some {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ H.screen) (X : H.subspace) (i : ι) :
    (H.quasiOrthonormalBasis b).repr X (some i) =
      b.repr ⟨(H.screenProj X : V), H.coe_screenProj_mem_screen X⟩ i := by
  cases nonempty_fintype ι; classical
  have hsum : ∀ g : ι → Option ι →₀ ℝ, (∑ x : ι, g x) (some i) = ∑ x : ι, g x (some i) :=
    fun g ↦ map_sum (Finsupp.lapply (R := ℝ) (M := ℝ) (some i)) g Finset.univ
  conv_lhs => rw [H.eq_radForm_smul_add_sum_quasiOrthonormalBasis b X]
  simp only [map_add, map_smul, map_sum, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.add_apply, hsum, Finsupp.single_apply, reduceCtorEq, ite_false, zero_add,
    Option.some.injEq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Basis-free trace decomposition** of any endomorphism `L : Module.End ℝ H.subspace` into
`B (L E) N` plus the `B.restrict H.screen` metric trace of `H.screenInducedBilin L`. -/
theorem trace_eq_add_metricTrace (L : Module.End ℝ H.subspace) :
    LinearMap.trace ℝ H.subspace L =
      B (L ⟨H.radGen, H.radGen_mem_subspace⟩ : V) H.nullTrans +
        (B.restrict H.screen).metricTrace H.nondegenerate_restrict_screen
          (H.screenInducedBilin L) := by
  classical
  let gS := B.restrict H.screen
  let b := Module.finBasis ℝ H.screen
  let d := gS.dualBasis H.nondegenerate_restrict_screen b
  rw [LinearMap.trace_eq_matrix_trace ℝ (H.quasiOrthonormalBasis b) L, Matrix.trace,
    Fintype.sum_option, Matrix.diag_apply, LinearMap.toMatrix_apply,
    H.quasiOrthonormalBasis_none, H.quasiOrthonormalBasis_repr_none, H.radForm_apply,
    gS.metricTrace_eq_sum_dualBasis_symm (H.isSymm.restrict H.screen)
      H.nondegenerate_restrict_screen (H.screenInducedBilin L) b]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, H.quasiOrthonormalBasis_some,
    H.quasiOrthonormalBasis_repr_some]
  have hdual : gS.dualBasis H.nondegenerate_restrict_screen d = b :=
    dualBasis_dualBasis H.nondegenerate_restrict_screen (H.isSymm.restrict H.screen) b
  let S_i : H.screen :=
    ⟨(H.screenProj (L ⟨b i, H.screen_le (b i).2⟩) : V),
      H.coe_screenProj_mem_screen (L ⟨b i, H.screen_le (b i).2⟩)⟩
  have hrepr : b.repr S_i i = B (S_i : V) (d i : V) := by rw [← hdual, dualBasis_repr_apply]; rfl
  rw [hrepr, H.screenInducedBilin_apply]
  simp only [S_i, H.screenProj_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower, sub_left,
    smul_left, H.apply_radGen_of_mem_subspace (H.screen_le (d i).2), mul_zero, sub_zero]; rfl

/-- **Quasi-orthonormal trace formula**: for any pseudo-orthonormal basis `b` of `H.screen` with
`ε i ^ 2 = 1`, `tr(L) = B (L E) N + ∑ i, ε i * B (L (b i)) (b i)`. -/
theorem trace_eq_add_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Module.End ℝ H.subspace) (b : Module.Basis ι ℝ H.screen) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, B (b i) (b j) = if i = j then ε i else 0) :
    LinearMap.trace ℝ H.subspace L =
      B (L ⟨H.radGen, H.radGen_mem_subspace⟩ : V) H.nullTrans +
        ∑ i, ε i * B (L ⟨b i, H.screen_le (b i).2⟩ : V) (b i) := by
  rw [H.trace_eq_add_metricTrace L,
    (B.restrict H.screen).metricTrace_eq_sum_pseudoOrthonormal H.nondegenerate_restrict_screen
      (H.screenInducedBilin L) b ε hε (fun i j ↦ hb i j)]; rfl

end TraceDecomp

/-! ### 5. Screen-Change Transformation Formulas -/

section ScreenChange
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  (H : B.HalfLightlikeSplitting)

/-- **Screen-change transformation** of `H` along `w ∈ H.screen`, replacing `H.screen` by
`H.screen.map (id - B(·, w) • E)` while preserving `subspace`, `screenTrans`, `radGen`, and `W⊥`.
-/
def changeScreen {w : V} (_hw : w ∈ H.screen) : B.HalfLightlikeSplitting where
  subspace := H.subspace
  screen := H.screen.map (LinearMap.id - (B.flip w).smulRight H.radGen)
  screenTrans := H.screenTrans
  radGen := H.radGen
  screenTransGen := H.screenTransGen
  isSymm := H.isSymm
  nondegenerate := H.nondegenerate
  radGen_ne_zero := H.radGen_ne_zero
  subspaceRadical_eq_span := H.subspaceRadical_eq_span
  screen_le := by
    rintro _ ⟨s, hs, rfl⟩
    exact H.subspace.sub_mem (H.screen_le hs) (H.subspace.smul_mem _ H.radGen_mem_subspace)
  sup_screen := by
    have hrad_le : ℝ ∙ H.radGen ≤ H.subspace :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr H.radGen_mem_subspace)
    refine le_antisymm (sup_le hrad_le fun x hx ↦ ?_) ?_
    · obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hx
      exact H.subspace.sub_mem (H.screen_le hs) (H.subspace.smul_mem _ H.radGen_mem_subspace)
    rw [← H.sup_screen]; refine sup_le le_sup_left fun s hs ↦ ?_
    have h1 : B s w • H.radGen ∈ ℝ ∙ H.radGen := Submodule.mem_span_singleton.mpr ⟨B s w, rfl⟩
    have h2 : s - B s w • H.radGen ∈
        H.screen.map (LinearMap.id - (B.flip w).smulRight H.radGen) := ⟨s, hs, rfl⟩
    simpa only [add_sub_cancel] using Submodule.add_mem_sup h1 h2
  disjoint_screen := by
    rw [Submodule.disjoint_def]; rintro x hxR ⟨s, hs, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxR
    have hsE : s ∈ ℝ ∙ H.radGen := Submodule.mem_span_singleton.mpr ⟨c + B s w, by
      calc (c + B s w) • H.radGen = c • H.radGen + B s w • H.radGen := add_smul c (B s w) H.radGen
        _ = (s - B s w • H.radGen) + B s w • H.radGen := by rw [hc]; rfl
        _ = s := sub_add_cancel s _⟩
    have hs0 : s = 0 := H.disjoint_screen.le_bot ⟨hsE, hs⟩; subst hs0; simp
  screenTrans_eq_span := H.screenTrans_eq_span
  screenTrans_le_orthogonal := H.screenTrans_le_orthogonal
  sup_screenTrans := H.sup_screenTrans
  disjoint_screenTrans := H.disjoint_screenTrans
  screenTransSign_sq := H.screenTransSign_sq

theorem changeScreen_def {w : V} (hw : w ∈ H.screen) :
    (H.changeScreen hw).screen =
      H.screen.map (LinearMap.id - (B.flip w).smulRight H.radGen) := by rfl

@[simp, grind =] theorem changeScreen_subspace {w : V} (hw : w ∈ H.screen) :
    (H.changeScreen hw).subspace = H.subspace := by rfl

@[simp, grind =] theorem changeScreen_screen {w : V} (hw : w ∈ H.screen) :
    (H.changeScreen hw).screen =
      H.screen.map (LinearMap.id - (B.flip w).smulRight H.radGen) := by rfl

@[simp, grind =] theorem changeScreen_screenTrans {w : V} (hw : w ∈ H.screen) :
    (H.changeScreen hw).screenTrans = H.screenTrans := by rfl

@[simp, grind =] theorem changeScreen_radGen {w : V} (hw : w ∈ H.screen) :
    (H.changeScreen hw).radGen = H.radGen := by rfl

@[simp, grind =] theorem changeScreen_screenTransGen {w : V} (hw : w ∈ H.screen) :
    (H.changeScreen hw).screenTransGen = H.screenTransGen := by rfl

/-- `(H.changeScreen hw).screen = H.screen` if and only if `w = 0`. -/
@[grind =] theorem screen_changeScreen_eq_self_iff {w : V} (hw : w ∈ H.screen) :
    (H.changeScreen hw).screen = H.screen ↔ w = 0 := by
  refine ⟨fun hEq ↦ ?_, fun hw0 ↦ by subst hw0; simp [changeScreen_screen]⟩
  have hortho : ∀ s ∈ H.screen, B s w = 0 := fun s hs ↦ by
    have hmap : s - B s w • H.radGen ∈ H.screen := by
      rw [← hEq, H.changeScreen_screen]; exact ⟨s, hs, rfl⟩
    have hdiff : B s w • H.radGen ∈ H.screen := by
      simpa only [sub_sub_cancel] using H.screen.sub_mem hs hmap
    have h0 : B s w • H.radGen = 0 :=
      H.disjoint_screen.le_bot ⟨Submodule.mem_span_singleton.mpr ⟨B s w, rfl⟩, hdiff⟩
    exact (smul_eq_zero.mp h0).resolve_right H.radGen_ne_zero
  exact congrArg Subtype.val <|
    H.nondegenerate_restrict_screen.2 ⟨w, hw⟩ fun ⟨s, hs⟩ ↦ hortho s hs

/-- **Duggal–Bejancu screen-change formula for `nullTrans`**:
`(H.changeScreen hw).nullTrans = H.nullTrans - (1 / 2 * B w w) • H.radGen + w`. -/
theorem nullTrans_changeScreen [FiniteDimensional ℝ V] {w : V} (hw : w ∈ H.screen) :
    (H.changeScreen hw).nullTrans = H.nullTrans - (1 / 2 * B w w) • H.radGen + w := by
  symm; refine (H.changeScreen hw).nullTrans_unique ?_ ?_ ?_ ?_
  · rw [H.changeScreen_screen]; rintro _ ⟨s, hs, rfl⟩
    change B (H.nullTrans - (1 / 2 * B w w) • H.radGen + w) (s - B s w • H.radGen) = 0
    simp only [add_left, sub_left, sub_right, smul_left, smul_right,
      H.apply_nullTrans_of_mem_screen hs, H.apply_nullTrans_radGen,
      H.apply_radGen_of_mem_subspace (H.screen_le hs), H.apply_radGen_self,
      H.apply_of_mem_subspace_radGen (H.screen_le hw), H.isSymm.eq w s]; ring
  · rw [H.changeScreen_screenTransGen]
    simp only [add_left, sub_left, smul_left, H.apply_nullTrans_screenTransGen,
      H.apply_radGen_screenTransGen, H.apply_of_mem_subspace_screenTransGen (H.screen_le hw)]; ring
  · rw [H.changeScreen_radGen]
    simp only [add_right, sub_right, smul_right, H.apply_radGen_nullTrans, H.apply_radGen_self,
      H.apply_radGen_of_mem_subspace (H.screen_le hw)]; ring
  · simp only [add_left, add_right, sub_left, sub_right, smul_left, smul_right,
      H.apply_nullTrans_self, H.apply_nullTrans_radGen, H.apply_radGen_nullTrans,
      H.apply_radGen_self, H.apply_nullTrans_of_mem_screen hw, H.apply_of_mem_screen_nullTrans hw,
      H.apply_radGen_of_mem_subspace (H.screen_le hw),
      H.apply_of_mem_subspace_radGen (H.screen_le hw)]; ring

/-- `(H.changeScreen hw).nullTrans = H.nullTrans` if and only if `w = 0`. -/
@[simp, grind =] theorem nullTrans_changeScreen_eq_self_iff [FiniteDimensional ℝ V] {w : V}
    (hw : w ∈ H.screen) :
    (H.changeScreen hw).nullTrans = H.nullTrans ↔ w = 0 := by
  rw [H.nullTrans_changeScreen hw]
  refine ⟨fun hEq ↦ ?_, fun hw0 ↦ by subst hw0; simp⟩
  have hwE : w = (1 / 2 * B w w) • H.radGen := by
    calc w = (H.nullTrans - (1 / 2 * B w w) • H.radGen + w) - H.nullTrans +
          (1 / 2 * B w w) • H.radGen := by abel
      _ = (1 / 2 * B w w) • H.radGen := by rw [hEq, sub_self, zero_add]
  exact H.disjoint_screen.le_bot ⟨Submodule.mem_span_singleton.mpr ⟨1 / 2 * B w w, hwE.symm⟩, hw⟩

/-- Any nonzero screen-change vector `w ∈ H.screen` strictly alters `nullTrans`. -/
theorem nullTrans_changeScreen_ne_self_of_ne_zero [FiniteDimensional ℝ V] {w : V}
    (hw : w ∈ H.screen) (hw0 : w ≠ 0) : (H.changeScreen hw).nullTrans ≠ H.nullTrans :=
  mt (H.nullTrans_changeScreen_eq_self_iff hw).mp hw0

end ScreenChange

end HalfLightlikeSplitting

/-! ### 6. Concrete `5`-Dimensional Signature `(-1, -1, 1, 1, 1)` Witnesses -/

section Model5Witness

/-- Causal sign vector `![-1, -1, 1, 1, 1]` of signature `(2, 3)` on `Fin 5 → ℝ`. -/
def lightlikeModel5Sign : Fin 5 → ℝ := ![-1, -1, 1, 1, 1]

theorem lightlikeModel5Sign_def : lightlikeModel5Sign = ![-1, -1, 1, 1, 1] := by rfl

/-- `lightlikeModel5Sign` is a causal sign vector. -/
theorem isCausalSignVec_lightlikeModel5Sign :
    PseudoEuclidean.IsCausalSignVec lightlikeModel5Sign := by
  rw [PseudoEuclidean.isCausalSignVec_iff]
  intro i; fin_cases i <;> norm_num [lightlikeModel5Sign_def]

/-- Indefinite symmetric nondegenerate bilinear form of signature `(-1, -1, 1, 1, 1)`. -/
def lightlikeModel5Bilin : LinearMap.BilinForm ℝ (Fin 5 → ℝ) :=
  PseudoEuclidean.signedBilinForm lightlikeModel5Sign

theorem lightlikeModel5Bilin_def :
    lightlikeModel5Bilin = PseudoEuclidean.signedBilinForm lightlikeModel5Sign := by rfl

@[simp, grind =] theorem lightlikeModel5Bilin_apply (u v : Fin 5 → ℝ) :
    lightlikeModel5Bilin u v =
      -u 0 * v 0 - u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 := by
  rw [lightlikeModel5Bilin_def, PseudoEuclidean.signedBilinForm_apply, Fin.sum_univ_five]
  simp only [lightlikeModel5Sign_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]; ring

/-- Symmetry of `lightlikeModel5Bilin`. -/
theorem isSymm_lightlikeModel5Bilin : lightlikeModel5Bilin.IsSymm :=
  lightlikeModel5Bilin_def ▸ PseudoEuclidean.isSymm_signedBilinForm lightlikeModel5Sign

/-- Nondegeneracy of `lightlikeModel5Bilin`. -/
theorem nondegenerate_lightlikeModel5Bilin : lightlikeModel5Bilin.Nondegenerate :=
  lightlikeModel5Bilin_def ▸
    PseudoEuclidean.nondegenerate_signedBilinForm isCausalSignVec_lightlikeModel5Sign

/-- Canonical `3`-dimensional half-lightlike subspace `{v : Fin 5 → ℝ | v 0 = v 2 ∧ v 1 = 0}`. -/
def lightlikeModel5Subspace : Submodule ℝ (Fin 5 → ℝ) where
  carrier := {v | v 0 = v 2 ∧ v 1 = 0}
  add_mem' := fun ⟨h0, h1⟩ ⟨k0, k1⟩ ↦ ⟨by simp [h0, k0], by simp [h1, k1]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c _ ⟨h0, h1⟩ ↦ ⟨by simp [h0], by simp [h1]⟩

theorem lightlikeModel5Subspace_def (v : Fin 5 → ℝ) :
    v ∈ lightlikeModel5Subspace ↔ v 0 = v 2 ∧ v 1 = 0 := by rfl

@[simp, grind =] theorem mem_lightlikeModel5Subspace_iff {v : Fin 5 → ℝ} :
    v ∈ lightlikeModel5Subspace ↔ v 0 = v 2 ∧ v 1 = 0 := by rfl

private theorem mem_orthogonal_lightlikeModel5Subspace_iff {v : Fin 5 → ℝ} :
    v ∈ lightlikeModel5Bilin.orthogonal lightlikeModel5Subspace ↔
      v 0 = v 2 ∧ v 3 = 0 ∧ v 4 = 0 := by
  rw [mem_orthogonal_iff]
  refine ⟨fun hv ↦ ?_, fun ⟨h02, h3, h4⟩ w hw ↦ ?_⟩
  · have hE := hv ![1, 0, 1, 0, 0] (by simp)
    have hS1 := hv ![0, 0, 0, 1, 0] (by simp)
    have hS2 := hv ![0, 0, 0, 0, 1] (by simp)
    simp only [lightlikeModel5Bilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons] at hE hS1 hS2
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨hw02, hw1⟩ := mem_lightlikeModel5Subspace_iff.mp hw
    rw [lightlikeModel5Bilin_apply, hw02, hw1, h02, h3, h4]; ring

/-- Family of `2`-dimensional screens `span{(0, 0, 0, 1, 0), (-a, 0, -a, 0, 1)}`. -/
def lightlikeModel5Screen (a : ℝ) : Submodule ℝ (Fin 5 → ℝ) :=
  Submodule.span ℝ ({![0, 0, 0, 1, 0], ![-a, 0, -a, 0, 1]} : Set (Fin 5 → ℝ))

theorem lightlikeModel5Screen_def (a : ℝ) :
    lightlikeModel5Screen a =
      Submodule.span ℝ ({![0, 0, 0, 1, 0], ![-a, 0, -a, 0, 1]} : Set (Fin 5 → ℝ)) := by rfl

private theorem mem_lightlikeModel5Screen_iff {a : ℝ} {v : Fin 5 → ℝ} :
    v ∈ lightlikeModel5Screen a ↔ v 0 = -a * v 4 ∧ v 1 = 0 ∧ v 2 = -a * v 4 := by
  rw [lightlikeModel5Screen_def]
  refine ⟨fun hv ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro x (rfl | rfl) <;> simp
    · simp
    · rintro x y _ _ ⟨hx0, hx1, hx2⟩ ⟨hy0, hy1, hy2⟩
      simp only [Pi.add_apply, hx0, hx1, hx2, hy0, hy1, hy2]; exact ⟨by ring, by ring, by ring⟩
    · rintro c x _ ⟨hx0, hx1, hx2⟩
      simp only [Pi.smul_apply, smul_eq_mul, hx0, hx1, hx2]; exact ⟨by ring, by ring, by ring⟩
  · have hv_eq : v = v 3 • ![0, 0, 0, 1, 0] + v 4 • ![-a, 0, -a, 0, 1] := by
      ext i; fin_cases i <;> simp [h0, h1, h2, mul_comm]
    rw [hv_eq]; exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Explicit `1`-parameter family of `HalfLightlikeSplitting`s on `(Fin 5 → ℝ, (-1,-1,1,1,1))`. -/
def lightlikeModel5Splitting (a : ℝ) : lightlikeModel5Bilin.HalfLightlikeSplitting where
  subspace := lightlikeModel5Subspace
  screen := lightlikeModel5Screen a
  screenTrans := ℝ ∙ (![0, 1, 0, 0, 0] : Fin 5 → ℝ)
  radGen := ![1, 0, 1, 0, 0]
  screenTransGen := ![0, 1, 0, 0, 0]
  isSymm := isSymm_lightlikeModel5Bilin
  nondegenerate := nondegenerate_lightlikeModel5Bilin
  radGen_ne_zero := fun h0 ↦ by have hval := congrFun h0 0; norm_num at hval
  subspaceRadical_eq_span := by
    ext v; rw [subspaceRadical_def, Submodule.mem_inf, mem_lightlikeModel5Subspace_iff,
      mem_orthogonal_lightlikeModel5Subspace_iff, Submodule.mem_span_singleton]
    refine ⟨fun ⟨⟨h02, h1⟩, ⟨_, h3, h4⟩⟩ ↦ ⟨v 0, ?_⟩, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
    ext i; fin_cases i <;> simp [h02, h1, h3, h4]
  screen_le := fun _ hv ↦ by
    obtain ⟨h0, h1, h2⟩ := mem_lightlikeModel5Screen_iff.mp hv
    exact ⟨h0.trans h2.symm, h1⟩
  sup_screen := by
    refine le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by simp)))
      fun _ hv ↦ ?_) fun v ⟨h02, h1⟩ ↦ ?_
    · obtain ⟨h0, h1, h2⟩ := mem_lightlikeModel5Screen_iff.mp hv; exact ⟨h0.trans h2.symm, h1⟩
    · refine Submodule.mem_sup.mpr ⟨(v 0 + a * v 4) • ![1, 0, 1, 0, 0],
        Submodule.mem_span_singleton.mpr ⟨v 0 + a * v 4, rfl⟩,
        v 3 • ![0, 0, 0, 1, 0] + v 4 • ![-a, 0, -a, 0, 1],
        mem_lightlikeModel5Screen_iff.mpr (by simp [mul_comm]), ?_⟩
      ext i; fin_cases i <;> simp [h02, h1] <;> ring
  disjoint_screen := by
    rw [Submodule.disjoint_def]; intro v hvR hvS
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvR
    obtain ⟨h0, _, _⟩ := mem_lightlikeModel5Screen_iff.mp hvS
    have hc0 : c = 0 := by
      simpa only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons, smul_eq_mul, mul_one, mul_zero] using h0
    rw [hc0, zero_smul]
  screenTrans_eq_span := rfl
  screenTrans_le_orthogonal := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (mem_orthogonal_lightlikeModel5Subspace_iff.mpr (by simp)))
  sup_screenTrans := by
    ext v; rw [mem_orthogonal_lightlikeModel5Subspace_iff]
    refine ⟨fun hv ↦ ?_, fun ⟨h02, h3, h4⟩ ↦ ?_⟩
    · obtain ⟨r, hr, u, hu, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hr
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hu; simp
    · refine Submodule.mem_sup.mpr ⟨v 0 • ![1, 0, 1, 0, 0],
        Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩,
        v 1 • ![0, 1, 0, 0, 0], Submodule.mem_span_singleton.mpr ⟨v 1, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [h02, h3, h4]
  disjoint_screenTrans := by
    rw [Submodule.disjoint_def]; intro v hvR hvT
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvR
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hvT
    have hc0 : c = 0 := by simpa using (congrFun hd 0).symm
    rw [hc0, zero_smul]
  screenTransSign_sq := by rw [lightlikeModel5Bilin_apply]; norm_num

@[simp, grind =] theorem lightlikeModel5Splitting_subspace (a : ℝ) :
    (lightlikeModel5Splitting a).subspace = lightlikeModel5Subspace := by rfl

@[simp, grind =] theorem lightlikeModel5Splitting_screen (a : ℝ) :
    (lightlikeModel5Splitting a).screen = lightlikeModel5Screen a := by rfl

@[simp, grind =] theorem lightlikeModel5Splitting_screenTrans (a : ℝ) :
    (lightlikeModel5Splitting a).screenTrans = ℝ ∙ (![0, 1, 0, 0, 0] : Fin 5 → ℝ) := by rfl

@[simp, grind =] theorem lightlikeModel5Splitting_radGen (a : ℝ) :
    (lightlikeModel5Splitting a).radGen = ![1, 0, 1, 0, 0] := by rfl

@[simp, grind =] theorem lightlikeModel5Splitting_screenTransGen (a : ℝ) :
    (lightlikeModel5Splitting a).screenTransGen = ![0, 1, 0, 0, 0] := by rfl

/-- `lightlikeModel5Subspace` is a genuine half-lightlike subspace of `(Fin 5 → ℝ, (-1,-1,1,1,1))`.
-/
theorem isHalfLightlikeSubspace_lightlikeModel5Subspace :
    lightlikeModel5Bilin.IsHalfLightlikeSubspace lightlikeModel5Subspace :=
  (lightlikeModel5Splitting 0).isHalfLightlikeSubspace

/-- Explicit coordinate formula for `(lightlikeModel5Splitting a).nullTrans`. -/
@[simp, grind =] theorem nullTrans_lightlikeModel5Splitting (a : ℝ) :
    (lightlikeModel5Splitting a).nullTrans =
      ![-(1 + a ^ 2) / 2, 0, (1 - a ^ 2) / 2, 0, a] := by
  symm; refine (lightlikeModel5Splitting a).nullTrans_unique ?_ ?_ ?_ ?_
  · rw [lightlikeModel5Splitting_screen]; intro s hs
    obtain ⟨h0, h1, h2⟩ := mem_lightlikeModel5Screen_iff.mp hs
    simp [lightlikeModel5Bilin_apply, h0, h1, h2]; ring
  · simp [lightlikeModel5Splitting_screenTransGen, lightlikeModel5Bilin_apply]
  · simp [lightlikeModel5Splitting_radGen, lightlikeModel5Bilin_apply]; ring
  · simp [lightlikeModel5Bilin_apply]; ring

/-- Screen-change witness on `(Fin 5 → ℝ, (-1,-1,1,1,1))`: shifting `lightlikeModel5Splitting 0`
along `w = ![0, 0, 0, 0, a]` produces `(lightlikeModel5Splitting a).nullTrans`, which differs from
`(lightlikeModel5Splitting 0).nullTrans` whenever `a ≠ 0`. -/
theorem nullTrans_changeScreen_lightlikeModel5Splitting_zero (a : ℝ) :
    ∃ hw : (![0, 0, 0, 0, a] : Fin 5 → ℝ) ∈ (lightlikeModel5Splitting 0).screen,
      ((lightlikeModel5Splitting 0).changeScreen hw).nullTrans =
        (lightlikeModel5Splitting a).nullTrans ∧
        (a ≠ 0 →
          ((lightlikeModel5Splitting 0).changeScreen hw).nullTrans ≠
            (lightlikeModel5Splitting 0).nullTrans) := by
  have hw : (![0, 0, 0, 0, a] : Fin 5 → ℝ) ∈ (lightlikeModel5Splitting 0).screen := by
    rw [lightlikeModel5Splitting_screen]; exact mem_lightlikeModel5Screen_iff.mpr (by simp)
  refine ⟨hw, ?_, fun ha ↦ (lightlikeModel5Splitting 0).nullTrans_changeScreen_ne_self_of_ne_zero
    hw fun h0 ↦ ha (by simpa using congrFun h0 4)⟩
  rw [(lightlikeModel5Splitting 0).nullTrans_changeScreen hw, nullTrans_lightlikeModel5Splitting,
    nullTrans_lightlikeModel5Splitting, lightlikeModel5Splitting_radGen]
  ext i; fin_cases i <;> simp [lightlikeModel5Bilin_apply] <;> ring

end Model5Witness

end LinearMap.BilinForm
