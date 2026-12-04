module

public import PaperLib.Analysis.OperatorTheory.EquivariantOperator.Basic

/-!
# Group Equivariant Operators, GENEOs, Natural Pseudodistance, and Operator Metric

Group equivariant operators (GEOs) and group equivariant non-expansive operators (GENEOs)
between perception pairs, their algebraic and pointwise lattice closure, contraction of the
natural pseudodistance under GENEOs, the operator extended metric `geneoEDist`, and the bundled
extended metric space `Geneo P Q T`.

## Main declarations

- Group equivariant operators and GENEOs (`IsGEO`, `IsGENEO`):
  `IsGEO`, `isGEO_def`, `isGEO_iff`, `IsGEO.map_precomp`, `IsGEO.coe_map_precomp`, `IsGENEO`,
  `isGENEO_def`, `isGENEO_iff`, `IsGENEO.isGEO`, `IsGENEO.lipschitzWith`, `IsGENEO.norm_sub_le`,
  `IsGENEO.dist_le`, `IsGENEO.edist_le`, `isGENEO_iff_norm_sub_le`.
- Restriction helpers (`PerceptionPair.restrictOp`, `PerceptionPair.restrictFullOp`):
  `PerceptionPair.restrictOp`, `PerceptionPair.coe_restrictOp`, `isGEO_restrictOp_iff`,
  `isGENEO_restrictOp_iff`, `PerceptionPair.restrictFullOp`, `PerceptionPair.coe_restrictFullOp`,
  `isGEO_restrictFullOp_iff`, `isGENEO_restrictFullOp_iff`.
- Categorical, convex, and lattice closure:
  `isGEO_id`, `isGENEO_id`, `IsGEO.comp`, `IsGENEO.comp`, `IsGEO.convexComb`,
  `IsGENEO.convexComb`, `IsGEO.pointwiseSup`, `IsGENEO.pointwiseSup`, `IsGEO.pointwiseInf`,
  `IsGENEO.pointwiseInf`.
- Natural pseudodistance (`naturalDist`):
  `naturalDist`, `naturalDist_def`, `naturalDist_nonneg`, `naturalDist_le_dist_precomp`,
  `naturalDist_le_dist`, `naturalDist_self`, `naturalDist_comm`, `naturalDist_triangle`,
  `naturalDist_precomp_left`, `naturalDist_precomp_right`, `IsGENEO.naturalDist_le`.
- Operator extended metric `geneoEDist` and bundled `Geneo`:
  `geneoEDist`, `geneoEDist_def`, `geneoEDist_self`, `geneoEDist_comm`, `geneoEDist_triangle`,
  `edist_apply_le_geneoEDist`, `geneoEDist_eq_zero_iff`, `geneoEDist_comp_le`,
  `geneoEDist_lt_top_of_bddAbove_target`, `geneoEDist_lt_top_of_bddAbove_source`,
  `geneoEDist_id_zero_eq_top_of_nonempty`, `Geneo`, `Geneo.instFunLike`, `Geneo.coe_mk`,
  `Geneo.isGENEO`, `Geneo.isGEO`, `Geneo.id`, `Geneo.coe_id`, `Geneo.id_apply`, `Geneo.comp`,
  `Geneo.coe_comp`, `Geneo.comp_apply`, `Geneo.instEMetricSpace`, `Geneo.edist_def`,
  `Geneo.edist_comp_le`.
-/

public section

open scoped ENNReal NNReal

namespace PaperLib.EquivariantOperator

/-! ### Group Equivariant Operators and GENEOs -/

section EquivarianceAndNonExpansiveness

/-- A map `F : P.obs → Q.obs` is a group equivariant operator (GEO) from `P` to `Q` with respect
to a group homomorphism `T : P.group →* Q.group` if `F (P.precomp g φ) = Q.precomp (T g) (F φ)`
for all `φ : P.obs` and `g : P.group`. -/
@[expose]
def IsGEO {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (T : P.group →* Q.group) (F : P.obs → Q.obs) : Prop :=
  ∀ (φ : P.obs) (g : P.group), F (P.precomp g φ) = Q.precomp (T g) (F φ)

theorem isGEO_def {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (T : P.group →* Q.group) (F : P.obs → Q.obs) :
    IsGEO P Q T F =
      ∀ (φ : P.obs) (g : P.group), F (P.precomp g φ) = Q.precomp (T g) (F φ) :=
  rfl

theorem isGEO_iff {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (T : P.group →* Q.group) (F : P.obs → Q.obs) :
    IsGEO P Q T F ↔
      ∀ (φ : P.obs) (g : P.group), F (P.precomp g φ) = Q.precomp (T g) (F φ) :=
  Iff.rfl

theorem IsGEO.map_precomp {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : P.obs → Q.obs} (hF : IsGEO P Q T F)
    (φ : P.obs) (g : P.group) :
    F (P.precomp g φ) = Q.precomp (T g) (F φ) :=
  hF φ g

theorem IsGEO.coe_map_precomp {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : P.obs → Q.obs} (hF : IsGEO P Q T F)
    (φ : P.obs) (g : P.group) :
    (F (P.precomp g φ) : BoundedFunction Y) =
      BoundedFunction.precomp (T g).1 (F φ).1 := by
  rw [hF.map_precomp φ g, PerceptionPair.coe_precomp]

/-- A map `F : P.obs → Q.obs` is a group equivariant non-expansive operator (GENEO) from `P` to
`Q` with respect to `T : P.group →* Q.group` if `F` is a GEO with respect to `T` and
`1`-Lipschitz (non-expansive). -/
@[expose]
def IsGENEO {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (T : P.group →* Q.group) (F : P.obs → Q.obs) : Prop :=
  IsGEO P Q T F ∧ LipschitzWith 1 F

theorem isGENEO_def {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (T : P.group →* Q.group) (F : P.obs → Q.obs) :
    IsGENEO P Q T F = (IsGEO P Q T F ∧ LipschitzWith 1 F) :=
  rfl

theorem isGENEO_iff {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (T : P.group →* Q.group) (F : P.obs → Q.obs) :
    IsGENEO P Q T F ↔ IsGEO P Q T F ∧ LipschitzWith 1 F :=
  Iff.rfl

theorem IsGENEO.isGEO {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : P.obs → Q.obs} (hF : IsGENEO P Q T F) :
    IsGEO P Q T F :=
  hF.1

theorem IsGENEO.lipschitzWith {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : P.obs → Q.obs} (hF : IsGENEO P Q T F) :
    LipschitzWith 1 F :=
  hF.2

theorem IsGENEO.dist_le {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : P.obs → Q.obs} (hF : IsGENEO P Q T F)
    (φ₁ φ₂ : P.obs) :
    dist (F φ₁) (F φ₂) ≤ dist φ₁ φ₂ := by
  simpa using hF.lipschitzWith.dist_le_mul φ₁ φ₂

theorem IsGENEO.norm_sub_le {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : P.obs → Q.obs} (hF : IsGENEO P Q T F)
    (φ₁ φ₂ : P.obs) :
    ‖(F φ₁ : BoundedFunction Y) - (F φ₂ : BoundedFunction Y)‖ ≤
      ‖(φ₁ : BoundedFunction X) - (φ₂ : BoundedFunction X)‖ := by
  simpa only [Subtype.dist_eq, dist_eq_norm] using hF.dist_le φ₁ φ₂

theorem IsGENEO.edist_le {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : P.obs → Q.obs} (hF : IsGENEO P Q T F)
    (φ₁ φ₂ : P.obs) :
    edist (F φ₁) (F φ₂) ≤ edist φ₁ φ₂ := by
  simpa using hF.lipschitzWith.edist_le_mul φ₁ φ₂

/-- Characterization of `IsGENEO` in terms of `IsGEO` and the uniform-norm non-expansiveness
inequality on `P.obs`. -/
theorem isGENEO_iff_norm_sub_le {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : P.obs → Q.obs} :
    IsGENEO P Q T F ↔
      IsGEO P Q T F ∧
        ∀ φ₁ φ₂ : P.obs,
          ‖(F φ₁ : BoundedFunction Y) - (F φ₂ : BoundedFunction Y)‖ ≤
            ‖(φ₁ : BoundedFunction X) - (φ₂ : BoundedFunction X)‖ := by
  rw [isGENEO_iff, lipschitzWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm]

end EquivarianceAndNonExpansiveness

section Restriction

/-- Restrict a map `F : BoundedFunction X → BoundedFunction Y` carrying `P.obs` into `Q.obs`
to a map `P.obs → Q.obs`. -/
@[expose] def PerceptionPair.restrictOp {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (F : BoundedFunction X → BoundedFunction Y) (hF : Set.MapsTo F P.obs Q.obs) :
    P.obs → Q.obs :=
  fun φ ↦ ⟨F φ.1, hF φ.2⟩

@[simp, grind =]
theorem PerceptionPair.coe_restrictOp {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (F : BoundedFunction X → BoundedFunction Y) (hF : Set.MapsTo F P.obs Q.obs) (φ : P.obs) :
    (P.restrictOp Q F hF φ : BoundedFunction Y) = F φ.1 :=
  rfl

/-- Characterization of `IsGEO` for a restricted operator `P.restrictOp Q F hF`. -/
theorem isGEO_restrictOp_iff {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : BoundedFunction X → BoundedFunction Y}
    (hF : Set.MapsTo F P.obs Q.obs) :
    IsGEO P Q T (P.restrictOp Q F hF) ↔
      ∀ φ ∈ P.obs, ∀ g : P.group,
        F (BoundedFunction.precomp g.1 φ) = BoundedFunction.precomp (T g).1 (F φ) := by
  rw [isGEO_iff]
  constructor
  · intro h φ hφ g
    simpa only [PerceptionPair.coe_restrictOp, PerceptionPair.coe_precomp] using
      congrArg Subtype.val (h ⟨φ, hφ⟩ g)
  · intro h φ g
    ext1
    simpa only [PerceptionPair.coe_restrictOp, PerceptionPair.coe_precomp] using h φ.1 φ.2 g

/-- Characterization of `IsGENEO` for a restricted operator `P.restrictOp Q F hF`. -/
theorem isGENEO_restrictOp_iff {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : BoundedFunction X → BoundedFunction Y}
    (hF : Set.MapsTo F P.obs Q.obs) :
    IsGENEO P Q T (P.restrictOp Q F hF) ↔
      (∀ φ ∈ P.obs, ∀ g : P.group,
        F (BoundedFunction.precomp g.1 φ) = BoundedFunction.precomp (T g).1 (F φ)) ∧
      LipschitzOnWith 1 F P.obs := by
  rw [isGENEO_iff, isGEO_restrictOp_iff hF]
  exact and_congr_right fun _ ↦ (hF.lipschitzOnWith_iff_restrict (K := 1)).symm

/-- Restrict a map `F : BoundedFunction X → BoundedFunction Y` to the full-observable perception
pairs `PerceptionPair.ofSubgroup X G` and `PerceptionPair.ofSubgroup Y K`. -/
@[expose] def PerceptionPair.restrictFullOp {X Y : Type*}
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y))
    (F : BoundedFunction X → BoundedFunction Y) :
    (PerceptionPair.ofSubgroup X G).obs → (PerceptionPair.ofSubgroup Y K).obs :=
  (PerceptionPair.ofSubgroup X G).restrictOp (PerceptionPair.ofSubgroup Y K) F
    (fun _ _ ↦ Set.mem_univ _)

@[simp, grind =]
theorem PerceptionPair.coe_restrictFullOp {X Y : Type*}
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y))
    (F : BoundedFunction X → BoundedFunction Y)
    (φ : (PerceptionPair.ofSubgroup X G).obs) :
    (PerceptionPair.restrictFullOp G K F φ : BoundedFunction Y) = F φ.1 :=
  rfl

/-- Characterization of `IsGEO` for `PerceptionPair.restrictFullOp G K F`. -/
theorem isGEO_restrictFullOp_iff {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : (PerceptionPair.ofSubgroup X G).group →* (PerceptionPair.ofSubgroup Y K).group}
    {F : BoundedFunction X → BoundedFunction Y} :
    IsGEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup Y K) T
        (PerceptionPair.restrictFullOp G K F) ↔
      ∀ (φ : BoundedFunction X) (g : (PerceptionPair.ofSubgroup X G).group),
        F (BoundedFunction.precomp g.1 φ) = BoundedFunction.precomp (T g).1 (F φ) := by
  rw [PerceptionPair.restrictFullOp]
  simpa [PerceptionPair.ofSubgroup_obs] using
    isGEO_restrictOp_iff (P := PerceptionPair.ofSubgroup X G)
      (Q := PerceptionPair.ofSubgroup Y K) (T := T) (F := F) (fun _ _ ↦ Set.mem_univ _)

/-- Characterization of `IsGENEO` for `PerceptionPair.restrictFullOp G K F`. -/
theorem isGENEO_restrictFullOp_iff {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : (PerceptionPair.ofSubgroup X G).group →* (PerceptionPair.ofSubgroup Y K).group}
    {F : BoundedFunction X → BoundedFunction Y} :
    IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup Y K) T
        (PerceptionPair.restrictFullOp G K F) ↔
      (∀ (φ : BoundedFunction X) (g : (PerceptionPair.ofSubgroup X G).group),
        F (BoundedFunction.precomp g.1 φ) = BoundedFunction.precomp (T g).1 (F φ)) ∧
      LipschitzWith 1 F := by
  rw [PerceptionPair.restrictFullOp]
  simpa [PerceptionPair.ofSubgroup_obs] using
    isGENEO_restrictOp_iff (P := PerceptionPair.ofSubgroup X G)
      (Q := PerceptionPair.ofSubgroup Y K) (T := T) (F := F) (fun _ _ ↦ Set.mem_univ _)

end Restriction

/-! ### Calculus, Convexity, and Pointwise Lattice Closure -/

section Calculus

/-- The identity map on `P.obs` is a GEO for `(P, P)` with respect to `MonoidHom.id P.group`. -/
@[simp]
theorem isGEO_id {X : Type*} (P : PerceptionPair X) :
    IsGEO P P (MonoidHom.id P.group) id :=
  fun _ _ ↦ rfl

/-- The identity map on `P.obs` is a GENEO for `(P, P)` with respect to `MonoidHom.id P.group`. -/
@[simp]
theorem isGENEO_id {X : Type*} (P : PerceptionPair X) :
    IsGENEO P P (MonoidHom.id P.group) id :=
  ⟨isGEO_id P, LipschitzWith.id⟩

/-- Composition of GEOs is a GEO with respect to the composed group homomorphism. -/
theorem IsGEO.comp {X Y Z : Type*}
    {P : PerceptionPair X} {Q : PerceptionPair Y} {R : PerceptionPair Z}
    {T₁ : P.group →* Q.group} {T₂ : Q.group →* R.group}
    {F₁ : P.obs → Q.obs} {F₂ : Q.obs → R.obs}
    (hF₂ : IsGEO Q R T₂ F₂) (hF₁ : IsGEO P Q T₁ F₁) :
    IsGEO P R (T₂.comp T₁) (F₂ ∘ F₁) := by
  intro φ g
  simp only [Function.comp_apply, MonoidHom.comp_apply]
  rw [hF₁.map_precomp, hF₂.map_precomp]

/-- Composition of GENEOs is a GENEO with respect to the composed group homomorphism. -/
theorem IsGENEO.comp {X Y Z : Type*}
    {P : PerceptionPair X} {Q : PerceptionPair Y} {R : PerceptionPair Z}
    {T₁ : P.group →* Q.group} {T₂ : Q.group →* R.group}
    {F₁ : P.obs → Q.obs} {F₂ : Q.obs → R.obs}
    (hF₂ : IsGENEO Q R T₂ F₂) (hF₁ : IsGENEO P Q T₁ F₁) :
    IsGENEO P R (T₂.comp T₁) (F₂ ∘ F₁) :=
  ⟨hF₂.isGEO.comp hF₁.isGEO, by simpa using hF₂.lipschitzWith.comp hF₁.lipschitzWith⟩

/-- Affine combinations `(1 - t) • F₁ + t • F₂` of GEOs remain GEOs whenever their values lie in
`Q.obs`. -/
theorem IsGEO.convexComb {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F₁ F₂ : P.obs → Q.obs}
    (hF₁ : IsGEO P Q T F₁) (hF₂ : IsGEO P Q T F₂) (t : ℝ)
    (hmem : ∀ φ : P.obs, (1 - t) • (F₁ φ).1 + t • (F₂ φ).1 ∈ Q.obs) :
    IsGEO P Q T fun φ ↦ ⟨(1 - t) • (F₁ φ).1 + t • (F₂ φ).1, hmem φ⟩ := by
  intro φ g
  ext1
  simp only [PerceptionPair.coe_precomp, BoundedFunction.precomp_add,
    BoundedFunction.precomp_smul, ← hF₁.coe_map_precomp, ← hF₂.coe_map_precomp]

/-- Convex combinations `(1 - t) • F₁ + t • F₂` (`0 ≤ t ≤ 1`) of GENEOs remain GENEOs whenever
their values lie in `Q.obs`. -/
theorem IsGENEO.convexComb {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F₁ F₂ : P.obs → Q.obs}
    (hF₁ : IsGENEO P Q T F₁) (hF₂ : IsGENEO P Q T F₂) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmem : ∀ φ : P.obs, (1 - t) • (F₁ φ).1 + t • (F₂ φ).1 ∈ Q.obs) :
    IsGENEO P Q T fun φ ↦ ⟨(1 - t) • (F₁ φ).1 + t • (F₂ φ).1, hmem φ⟩ := by
  refine ⟨hF₁.isGEO.convexComb hF₂.isGEO t hmem, lipschitzWith_iff_dist_le_mul.mpr fun φ₁ φ₂ ↦ ?_⟩
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  calc
    ‖((1 - t) • (F₁ φ₁).1 + t • (F₂ φ₁).1) - ((1 - t) • (F₁ φ₂).1 + t • (F₂ φ₂).1)‖
      = ‖(1 - t) • ((F₁ φ₁).1 - (F₁ φ₂).1) + t • ((F₂ φ₁).1 - (F₂ φ₂).1)‖ := by
        congr 1; module
    _ ≤ ‖(1 - t) • ((F₁ φ₁).1 - (F₁ φ₂).1)‖ + ‖t • ((F₂ φ₁).1 - (F₂ φ₂).1)‖ :=
        norm_add_le _ _
    _ = (1 - t) * ‖(F₁ φ₁).1 - (F₁ φ₂).1‖ + t * ‖(F₂ φ₁).1 - (F₂ φ₂).1‖ := by
        simp [norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * ‖(φ₁ : BoundedFunction X) - (φ₂ : BoundedFunction X)‖ +
          t * ‖(φ₁ : BoundedFunction X) - (φ₂ : BoundedFunction X)‖ := by
        gcongr
        · exact hF₁.norm_sub_le φ₁ φ₂
        · exact hF₂.norm_sub_le φ₁ φ₂
    _ = ‖(φ₁ : BoundedFunction X) - (φ₂ : BoundedFunction X)‖ := by ring

/-- Pointwise suprema of GEOs remain GEOs whenever their values lie in `Q.obs`. -/
theorem IsGEO.pointwiseSup {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F₁ F₂ : P.obs → Q.obs}
    (hF₁ : IsGEO P Q T F₁) (hF₂ : IsGEO P Q T F₂)
    (hmem : ∀ φ : P.obs, BoundedFunction.pointwiseSup (F₁ φ).1 (F₂ φ).1 ∈ Q.obs) :
    IsGEO P Q T fun φ ↦ ⟨BoundedFunction.pointwiseSup (F₁ φ).1 (F₂ φ).1, hmem φ⟩ := by
  intro φ g
  ext1
  simp only [PerceptionPair.coe_precomp, BoundedFunction.precomp_pointwiseSup,
    ← hF₁.coe_map_precomp, ← hF₂.coe_map_precomp]

/-- Pointwise suprema of GENEOs remain GENEOs whenever their values lie in `Q.obs`. -/
theorem IsGENEO.pointwiseSup {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F₁ F₂ : P.obs → Q.obs}
    (hF₁ : IsGENEO P Q T F₁) (hF₂ : IsGENEO P Q T F₂)
    (hmem : ∀ φ : P.obs, BoundedFunction.pointwiseSup (F₁ φ).1 (F₂ φ).1 ∈ Q.obs) :
    IsGENEO P Q T fun φ ↦ ⟨BoundedFunction.pointwiseSup (F₁ φ).1 (F₂ φ).1, hmem φ⟩ := by
  refine ⟨hF₁.isGEO.pointwiseSup hF₂.isGEO hmem, lipschitzWith_iff_dist_le_mul.mpr fun φ₁ φ₂ ↦ ?_⟩
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact (BoundedFunction.norm_pointwiseSup_sub_le _ _ _ _).trans
    (max_le (hF₁.norm_sub_le φ₁ φ₂) (hF₂.norm_sub_le φ₁ φ₂))

/-- Pointwise infima of GEOs remain GEOs whenever their values lie in `Q.obs`. -/
theorem IsGEO.pointwiseInf {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F₁ F₂ : P.obs → Q.obs}
    (hF₁ : IsGEO P Q T F₁) (hF₂ : IsGEO P Q T F₂)
    (hmem : ∀ φ : P.obs, BoundedFunction.pointwiseInf (F₁ φ).1 (F₂ φ).1 ∈ Q.obs) :
    IsGEO P Q T fun φ ↦ ⟨BoundedFunction.pointwiseInf (F₁ φ).1 (F₂ φ).1, hmem φ⟩ := by
  intro φ g
  ext1
  simp only [PerceptionPair.coe_precomp, BoundedFunction.precomp_pointwiseInf,
    ← hF₁.coe_map_precomp, ← hF₂.coe_map_precomp]

/-- Pointwise infima of GENEOs remain GENEOs whenever their values lie in `Q.obs`. -/
theorem IsGENEO.pointwiseInf {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F₁ F₂ : P.obs → Q.obs}
    (hF₁ : IsGENEO P Q T F₁) (hF₂ : IsGENEO P Q T F₂)
    (hmem : ∀ φ : P.obs, BoundedFunction.pointwiseInf (F₁ φ).1 (F₂ φ).1 ∈ Q.obs) :
    IsGENEO P Q T fun φ ↦ ⟨BoundedFunction.pointwiseInf (F₁ φ).1 (F₂ φ).1, hmem φ⟩ := by
  refine ⟨hF₁.isGEO.pointwiseInf hF₂.isGEO hmem, lipschitzWith_iff_dist_le_mul.mpr fun φ₁ φ₂ ↦ ?_⟩
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact (BoundedFunction.norm_pointwiseInf_sub_le _ _ _ _).trans
    (max_le (hF₁.norm_sub_le φ₁ φ₂) (hF₂.norm_sub_le φ₁ φ₂))

end Calculus

/-! ### Natural Pseudodistance -/

section NaturalDist

/-- The natural pseudodistance `d_G(φ₁, φ₂) = inf_{g ∈ P.group} dist φ₁ (P.precomp g φ₂)` on
observables `P.obs` of a perception pair `P`. -/
@[expose]
noncomputable def naturalDist {X : Type*} (P : PerceptionPair X) (φ₁ φ₂ : P.obs) : ℝ :=
  sInf (Set.range fun g : P.group ↦ dist φ₁ (P.precomp g φ₂))

theorem naturalDist_def {X : Type*} (P : PerceptionPair X) (φ₁ φ₂ : P.obs) :
    naturalDist P φ₁ φ₂ = sInf (Set.range fun g : P.group ↦ dist φ₁ (P.precomp g φ₂)) :=
  rfl

private lemma naturalDist_nonempty {X : Type*} (P : PerceptionPair X) (φ₁ φ₂ : P.obs) :
    (Set.range fun g : P.group ↦ dist φ₁ (P.precomp g φ₂)).Nonempty :=
  ⟨_, 1, rfl⟩

private lemma naturalDist_bddBelow {X : Type*} (P : PerceptionPair X) (φ₁ φ₂ : P.obs) :
    BddBelow (Set.range fun g : P.group ↦ dist φ₁ (P.precomp g φ₂)) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩

/-- The natural pseudodistance is always nonnegative. -/
theorem naturalDist_nonneg {X : Type*} (P : PerceptionPair X) (φ₁ φ₂ : P.obs) :
    0 ≤ naturalDist P φ₁ φ₂ :=
  le_csInf (naturalDist_nonempty P φ₁ φ₂) (by rintro _ ⟨g, rfl⟩; exact dist_nonneg)

theorem naturalDist_le_dist_precomp {X : Type*} (P : PerceptionPair X) (g : P.group)
    (φ₁ φ₂ : P.obs) :
    naturalDist P φ₁ φ₂ ≤ dist φ₁ (P.precomp g φ₂) :=
  csInf_le (naturalDist_bddBelow P φ₁ φ₂) ⟨g, rfl⟩

/-- The natural pseudodistance is bounded above by the uniform metric on `P.obs`. -/
theorem naturalDist_le_dist {X : Type*} (P : PerceptionPair X) (φ₁ φ₂ : P.obs) :
    naturalDist P φ₁ φ₂ ≤ dist φ₁ φ₂ := by
  simpa using naturalDist_le_dist_precomp P 1 φ₁ φ₂

@[simp]
theorem naturalDist_self {X : Type*} (P : PerceptionPair X) (φ : P.obs) :
    naturalDist P φ φ = 0 :=
  le_antisymm ((naturalDist_le_dist P φ φ).trans_eq (dist_self φ)) (naturalDist_nonneg P φ φ)

private lemma naturalDist_le_comm {X : Type*} (P : PerceptionPair X) (φ₁ φ₂ : P.obs) :
    naturalDist P φ₁ φ₂ ≤ naturalDist P φ₂ φ₁ := by
  refine le_csInf (naturalDist_nonempty P φ₂ φ₁) ?_
  rintro _ ⟨g, rfl⟩
  calc
    naturalDist P φ₁ φ₂ ≤ dist φ₁ (P.precomp g⁻¹ φ₂) :=
      naturalDist_le_dist_precomp P g⁻¹ φ₁ φ₂
    _ = dist (P.precomp g φ₁) (P.precomp g (P.precomp g⁻¹ φ₂)) :=
      ((P.isometry_precomp g).dist_eq φ₁ (P.precomp g⁻¹ φ₂)).symm
    _ = dist (P.precomp g φ₁) φ₂ := by rw [PerceptionPair.precomp_precomp_inv]
    _ = dist φ₂ (P.precomp g φ₁) := dist_comm _ _

/-- Symmetry of the natural pseudodistance `naturalDist P`. -/
theorem naturalDist_comm {X : Type*} (P : PerceptionPair X) (φ₁ φ₂ : P.obs) :
    naturalDist P φ₁ φ₂ = naturalDist P φ₂ φ₁ :=
  le_antisymm (naturalDist_le_comm P φ₁ φ₂) (naturalDist_le_comm P φ₂ φ₁)

/-- Triangle inequality for the natural pseudodistance `naturalDist P`. -/
theorem naturalDist_triangle {X : Type*} (P : PerceptionPair X) (φ₁ φ₂ φ₃ : P.obs) :
    naturalDist P φ₁ φ₃ ≤ naturalDist P φ₁ φ₂ + naturalDist P φ₂ φ₃ := by
  have hbound : ∀ g₁ g₂ : P.group,
      naturalDist P φ₁ φ₃ ≤ dist φ₁ (P.precomp g₁ φ₂) + dist φ₂ (P.precomp g₂ φ₃) := by
    intro g₁ g₂
    calc
      naturalDist P φ₁ φ₃ ≤ dist φ₁ (P.precomp (g₂ * g₁) φ₃) :=
        naturalDist_le_dist_precomp P (g₂ * g₁) φ₁ φ₃
      _ ≤ dist φ₁ (P.precomp g₁ φ₂) + dist (P.precomp g₁ φ₂) (P.precomp (g₂ * g₁) φ₃) :=
        dist_triangle _ _ _
      _ = dist φ₁ (P.precomp g₁ φ₂) + dist (P.precomp g₁ φ₂) (P.precomp g₁ (P.precomp g₂ φ₃)) := by
        rw [PerceptionPair.precomp_mul]
      _ = dist φ₁ (P.precomp g₁ φ₂) + dist φ₂ (P.precomp g₂ φ₃) := by
        rw [(P.isometry_precomp g₁).dist_eq]
  have h1 : ∀ g₁ : P.group,
      naturalDist P φ₁ φ₃ - naturalDist P φ₂ φ₃ ≤ dist φ₁ (P.precomp g₁ φ₂) := by
    intro g₁
    refine sub_le_iff_le_add.mpr ?_
    rw [add_comm]
    refine sub_le_iff_le_add.mp (le_csInf (naturalDist_nonempty P φ₂ φ₃) ?_)
    rintro _ ⟨g₂, rfl⟩
    exact sub_le_iff_le_add'.mpr (hbound g₁ g₂)
  refine sub_le_iff_le_add.mp (le_csInf (naturalDist_nonempty P φ₁ φ₂) ?_)
  rintro _ ⟨g₁, rfl⟩
  exact h1 g₁

/-- Right `P.group`-invariance of `naturalDist P` in the second argument. -/
@[simp]
theorem naturalDist_precomp_right {X : Type*} (P : PerceptionPair X) (g : P.group)
    (φ₁ φ₂ : P.obs) :
    naturalDist P φ₁ (P.precomp g φ₂) = naturalDist P φ₁ φ₂ := by
  refine congrArg sInf ?_
  ext r
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨g * h, by dsimp only; rw [PerceptionPair.precomp_mul]⟩
  · rintro ⟨h, rfl⟩
    refine ⟨g⁻¹ * h, ?_⟩
    dsimp only
    rw [PerceptionPair.precomp_mul, PerceptionPair.precomp_inv_precomp]

/-- Right `P.group`-invariance of `naturalDist P` in the first argument. -/
@[simp]
theorem naturalDist_precomp_left {X : Type*} (P : PerceptionPair X) (g : P.group)
    (φ₁ φ₂ : P.obs) :
    naturalDist P (P.precomp g φ₁) φ₂ = naturalDist P φ₁ φ₂ := by
  rw [naturalDist_comm, naturalDist_precomp_right, naturalDist_comm]

/-- Every GENEO `F` contracts the natural pseudodistance:
`naturalDist Q (F φ₁) (F φ₂) ≤ naturalDist P φ₁ φ₂`. -/
theorem IsGENEO.naturalDist_le {X Y : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y}
    {T : P.group →* Q.group} {F : P.obs → Q.obs} (hF : IsGENEO P Q T F)
    (φ₁ φ₂ : P.obs) :
    naturalDist Q (F φ₁) (F φ₂) ≤ naturalDist P φ₁ φ₂ := by
  refine le_csInf (naturalDist_nonempty P φ₁ φ₂) ?_
  rintro _ ⟨g, rfl⟩
  calc
    naturalDist Q (F φ₁) (F φ₂) ≤ dist (F φ₁) (Q.precomp (T g) (F φ₂)) :=
      naturalDist_le_dist_precomp Q (T g) (F φ₁) (F φ₂)
    _ = dist (F φ₁) (F (P.precomp g φ₂)) := by rw [hF.isGEO.map_precomp]
    _ ≤ dist φ₁ (P.precomp g φ₂) := hF.dist_le φ₁ (P.precomp g φ₂)

end NaturalDist

/-! ### Operator Extended Metric `geneoEDist` and Bundled `Geneo` -/

section GeneoEDist

/-- The GENEO extended metric `D_GENEO(F₁, F₂) = ⨆ φ : P.obs, edist (F₁ φ) (F₂ φ)` on maps
`P.obs → Q.obs`. -/
@[expose]
noncomputable def geneoEDist {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (F₁ F₂ : P.obs → Q.obs) : ℝ≥0∞ :=
  ⨆ φ : P.obs, edist (F₁ φ) (F₂ φ)

theorem geneoEDist_def {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (F₁ F₂ : P.obs → Q.obs) :
    geneoEDist P Q F₁ F₂ = ⨆ φ : P.obs, edist (F₁ φ) (F₂ φ) :=
  rfl

@[simp]
theorem geneoEDist_self {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (F : P.obs → Q.obs) :
    geneoEDist P Q F F = 0 := by
  simp [geneoEDist]

/-- Symmetry of `geneoEDist P Q`. -/
theorem geneoEDist_comm {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (F₁ F₂ : P.obs → Q.obs) :
    geneoEDist P Q F₁ F₂ = geneoEDist P Q F₂ F₁ := by
  simp only [geneoEDist, edist_comm]

/-- Triangle inequality for `geneoEDist P Q`. -/
theorem geneoEDist_triangle {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (F₁ F₂ F₃ : P.obs → Q.obs) :
    geneoEDist P Q F₁ F₃ ≤ geneoEDist P Q F₁ F₂ + geneoEDist P Q F₂ F₃ := by
  refine iSup_le fun φ ↦ ?_
  exact (edist_triangle (F₁ φ) (F₂ φ) (F₃ φ)).trans
    (add_le_add
      (le_iSup (fun ψ : P.obs ↦ edist (F₁ ψ) (F₂ ψ)) φ)
      (le_iSup (fun ψ : P.obs ↦ edist (F₂ ψ) (F₃ ψ)) φ))

theorem edist_apply_le_geneoEDist {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (F₁ F₂ : P.obs → Q.obs) (φ : P.obs) :
    edist (F₁ φ) (F₂ φ) ≤ geneoEDist P Q F₁ F₂ :=
  le_iSup (fun ψ : P.obs ↦ edist (F₁ ψ) (F₂ ψ)) φ

/-- Point separation for `geneoEDist P Q`: distance is zero if and only if the maps agree. -/
theorem geneoEDist_eq_zero_iff {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (F₁ F₂ : P.obs → Q.obs) :
    geneoEDist P Q F₁ F₂ = 0 ↔ F₁ = F₂ := by
  simp [geneoEDist, ENNReal.iSup_eq_zero, edist_eq_zero, funext_iff]

/-- Composition subadditivity for `geneoEDist` when `F₂'` is `1`-Lipschitz. -/
theorem geneoEDist_comp_le {X Y Z : Type*}
    (P : PerceptionPair X) (Q : PerceptionPair Y) (R : PerceptionPair Z)
    (F₁ F₁' : P.obs → Q.obs) (F₂ F₂' : Q.obs → R.obs) (hF₂' : LipschitzWith 1 F₂') :
    geneoEDist P R (F₂ ∘ F₁) (F₂' ∘ F₁') ≤
      geneoEDist Q R F₂ F₂' + geneoEDist P Q F₁ F₁' := by
  refine iSup_le fun φ ↦ ?_
  calc
    edist (F₂ (F₁ φ)) (F₂' (F₁' φ))
      ≤ edist (F₂ (F₁ φ)) (F₂' (F₁ φ)) + edist (F₂' (F₁ φ)) (F₂' (F₁' φ)) :=
        edist_triangle _ _ _
    _ ≤ geneoEDist Q R F₂ F₂' + edist (F₁ φ) (F₁' φ) := by
        gcongr
        · exact edist_apply_le_geneoEDist Q R F₂ F₂' (F₁ φ)
        · simpa using hF₂'.edist_le_mul (F₁ φ) (F₁' φ)
    _ ≤ geneoEDist Q R F₂ F₂' + geneoEDist P Q F₁ F₁' := by
        gcongr
        exact edist_apply_le_geneoEDist P Q F₁ F₁' φ

/-- If the target observable set `Q.obs` is uniformly norm-bounded, then `geneoEDist P Q F₁ F₂` is
finite for all maps `F₁ F₂ : P.obs → Q.obs`. -/
theorem geneoEDist_lt_top_of_bddAbove_target {X Y : Type*}
    (P : PerceptionPair X) (Q : PerceptionPair Y)
    (hQ : BddAbove (norm '' Q.obs)) (F₁ F₂ : P.obs → Q.obs) :
    geneoEDist P Q F₁ F₂ < ⊤ := by
  obtain ⟨C, hC⟩ := hQ
  refine (iSup_le fun φ ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := 2 * C))
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖(F₁ φ).1‖ ≤ C := hC ⟨(F₁ φ).1, (F₁ φ).2, rfl⟩
  have h2 : ‖(F₂ φ).1‖ ≤ C := hC ⟨(F₂ φ).1, (F₂ φ).2, rfl⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith)

/-- If the source observable set `P.obs` is uniformly norm-bounded, then `geneoEDist P Q F₁ F₂` is
finite for any `1`-Lipschitz maps `F₁ F₂ : P.obs → Q.obs`. -/
theorem geneoEDist_lt_top_of_bddAbove_source {X Y : Type*}
    (P : PerceptionPair X) (Q : PerceptionPair Y)
    (hP : BddAbove (norm '' P.obs)) {F₁ F₂ : P.obs → Q.obs}
    (hF₁ : LipschitzWith 1 F₁) (hF₂ : LipschitzWith 1 F₂) :
    geneoEDist P Q F₁ F₂ < ⊤ := by
  rcases isEmpty_or_nonempty P.obs with hE | hNE
  · simp [geneoEDist]
  · obtain ⟨φ₀⟩ := hNE
    obtain ⟨R, hR⟩ := hP
    refine (iSup_le fun φ ↦ ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := dist (F₁ φ₀) (F₂ φ₀) + 4 * R))
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hφ : ‖φ.1‖ ≤ R := hR ⟨φ.1, φ.2, rfl⟩
    have hφ₀ : ‖φ₀.1‖ ≤ R := hR ⟨φ₀.1, φ₀.2, rfl⟩
    have hd1 : dist (F₁ φ) (F₁ φ₀) ≤ 2 * R := by
      calc dist (F₁ φ) (F₁ φ₀) ≤ dist φ φ₀ := by simpa using hF₁.dist_le_mul φ φ₀
        _ = ‖φ.1 - φ₀.1‖ := by rw [Subtype.dist_eq, dist_eq_norm]
        _ ≤ ‖φ.1‖ + ‖φ₀.1‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    have hd2 : dist (F₂ φ₀) (F₂ φ) ≤ 2 * R := by
      calc dist (F₂ φ₀) (F₂ φ) ≤ dist φ₀ φ := by simpa using hF₂.dist_le_mul φ₀ φ
        _ = ‖φ₀.1 - φ.1‖ := by rw [Subtype.dist_eq, dist_eq_norm]
        _ ≤ ‖φ₀.1‖ + ‖φ.1‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    calc dist (F₁ φ) (F₂ φ)
        ≤ dist (F₁ φ) (F₁ φ₀) + dist (F₁ φ₀) (F₂ φ) := dist_triangle _ _ _
      _ ≤ dist (F₁ φ) (F₁ φ₀) + (dist (F₁ φ₀) (F₂ φ₀) + dist (F₂ φ₀) (F₂ φ)) := by
          gcongr; exact dist_triangle _ _ _
      _ ≤ dist (F₁ φ₀) (F₂ φ₀) + 4 * R := by linarith

/-- When `X` is nonempty, on `P = PerceptionPair.ofSubgroup X G`, both `id` and the zero operator
are GENEOs for `(P, P)` at infinite distance `⊤` from each other. -/
theorem geneoEDist_id_zero_eq_top_of_nonempty (X : Type*) [Nonempty X]
    (G : Subgroup (Equiv.Perm X)) :
    IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
        (MonoidHom.id (PerceptionPair.ofSubgroup X G).group) id ∧
      IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
        (MonoidHom.id (PerceptionPair.ofSubgroup X G).group)
        (fun _ ↦ ⟨0, Set.mem_univ _⟩) ∧
      geneoEDist (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
        id (fun _ ↦ ⟨0, Set.mem_univ _⟩) = ⊤ := by
  refine ⟨isGENEO_id _, ⟨fun φ g ↦ ?_, LipschitzWith.const' _⟩, ?_⟩
  · ext1
    rw [PerceptionPair.coe_precomp]
    simp
  · rw [geneoEDist_def, iSup_eq_top]
    intro b hb
    let r : ℝ := b.toReal + 1
    have hr : 0 < r := by positivity
    refine ⟨⟨BoundedFunction.const r, Set.mem_univ _⟩, ?_⟩
    rw [id_eq, edist_dist, Subtype.dist_eq, dist_eq_norm, sub_zero,
      BoundedFunction.norm_const_of_nonempty, abs_of_pos hr,
      ← ENNReal.ofReal_toReal hb.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (lt_add_one b.toReal)

end GeneoEDist

/-! ### Bundled GENEO Space -/

/-- A bundled group equivariant non-expansive operator (GENEO) from `P` to `Q` with respect to
`T : P.group →* Q.group`. -/
@[ext]
structure Geneo {X Y : Type*} (P : PerceptionPair X) (Q : PerceptionPair Y)
    (T : P.group →* Q.group) where
  /-- The underlying map between observable spaces. -/
  toFun : P.obs → Q.obs
  /-- Witness that `toFun` is a GENEO with respect to `T`. -/
  isGENEO' : IsGENEO P Q T toFun

namespace Geneo

section Basic

variable {X Y Z : Type*} {P : PerceptionPair X} {Q : PerceptionPair Y} {R : PerceptionPair Z}
  {T : P.group →* Q.group}

/-- Coercion of bundled `Geneo`s to maps `P.obs → Q.obs`. -/
instance instFunLike : FunLike (Geneo P Q T) P.obs Q.obs where
  coe := Geneo.toFun
  coe_injective F₁ F₂ h := by
    cases F₁
    cases F₂
    congr

@[simp]
theorem coe_mk (f : P.obs → Q.obs) (hf : IsGENEO P Q T f) :
    ((⟨f, hf⟩ : Geneo P Q T) : P.obs → Q.obs) = f :=
  rfl

/-- Every bundled `Geneo P Q T` satisfies `IsGENEO P Q T`. -/
protected theorem isGENEO (F : Geneo P Q T) : IsGENEO P Q T F :=
  F.isGENEO'

/-- Every bundled `Geneo P Q T` satisfies `IsGEO P Q T`. -/
protected theorem isGEO (F : Geneo P Q T) : IsGEO P Q T F :=
  F.isGENEO'.isGEO

/-- The identity GENEO on a perception pair `P`. -/
@[expose] protected def id (P : PerceptionPair X) : Geneo P P (MonoidHom.id P.group) where
  toFun := id
  isGENEO' := isGENEO_id P

@[simp]
theorem coe_id (P : PerceptionPair X) :
    ((Geneo.id P : Geneo P P (MonoidHom.id P.group)) : P.obs → P.obs) = id :=
  rfl

theorem id_apply (P : PerceptionPair X) (φ : P.obs) : Geneo.id P φ = φ :=
  rfl

/-- Composition of bundled GENEOs. -/
@[expose] protected def comp {T₁ : P.group →* Q.group} {T₂ : Q.group →* R.group}
    (F₂ : Geneo Q R T₂) (F₁ : Geneo P Q T₁) : Geneo P R (T₂.comp T₁) where
  toFun := F₂ ∘ F₁
  isGENEO' := F₂.isGENEO.comp F₁.isGENEO

@[simp]
theorem coe_comp {T₁ : P.group →* Q.group} {T₂ : Q.group →* R.group}
    (F₂ : Geneo Q R T₂) (F₁ : Geneo P Q T₁) :
    ((F₂.comp F₁ : Geneo P R (T₂.comp T₁)) : P.obs → R.obs) = F₂ ∘ F₁ :=
  rfl

theorem comp_apply {T₁ : P.group →* Q.group} {T₂ : Q.group →* R.group}
    (F₂ : Geneo Q R T₂) (F₁ : Geneo P Q T₁) (φ : P.obs) :
    F₂.comp F₁ φ = F₂ (F₁ φ) :=
  rfl

/-- The extended metric space structure on `Geneo P Q T` induced by `geneoEDist P Q`. -/
noncomputable instance instEMetricSpace (P : PerceptionPair X) (Q : PerceptionPair Y)
    (T : P.group →* Q.group) : EMetricSpace (Geneo P Q T) where
  edist F₁ F₂ := geneoEDist P Q F₁ F₂
  edist_self F := geneoEDist_self P Q F
  edist_comm F₁ F₂ := geneoEDist_comm P Q F₁ F₂
  edist_triangle F₁ F₂ F₃ := geneoEDist_triangle P Q F₁ F₂ F₃
  eq_of_edist_eq_zero {F₁ F₂} h :=
    DFunLike.ext' ((geneoEDist_eq_zero_iff P Q F₁ F₂).mp h)

theorem edist_def (F₁ F₂ : Geneo P Q T) :
    edist F₁ F₂ = geneoEDist P Q F₁ F₂ :=
  rfl

/-- Composition subadditivity on bundled `Geneo`s. -/
theorem edist_comp_le {T₁ : P.group →* Q.group} {T₂ : Q.group →* R.group}
    (F₁ F₁' : Geneo P Q T₁) (F₂ F₂' : Geneo Q R T₂) :
    edist (F₂.comp F₁) (F₂'.comp F₁') ≤ edist F₂ F₂' + edist F₁ F₁' :=
  geneoEDist_comp_le P Q R F₁ F₁' F₂ F₂' F₂'.isGENEO.lipschitzWith

end Basic

end Geneo

end PaperLib.EquivariantOperator
