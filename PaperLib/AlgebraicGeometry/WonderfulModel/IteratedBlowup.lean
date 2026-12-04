module

public import PaperLib.AlgebraicGeometry.WonderfulModel.Basic
public import PaperLib.AlgebraicGeometry.Blowup.StrictTransform.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.BlowupProjectivity
public import Mathlib.Topology.Homotopy.Equiv

import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Iterated Blowup Towers for Permutohedral and Wonderful Models

For a commutative ring `R` and integers `n, k : ℕ`, this module constructs both:

1. **The projective permutohedral iterated blowup tower `permutohedralBlowup R n k`** (`𝒳_k`),
   starting from `projectiveSpace R (n - 1)` and blowing up the scheme-theoretic unions of
   strict transforms of coordinate subspaces of dimension `0, 1, …, k - 1` (`I.card = m - r`
   for `r < m = n - 1`). We prove unconditional separatedness of `permutohedralBlowupToProj R n k`,
   local Noetherianity and relative/global projectivity over `[IsNoetherianRing R]`, compactness
   and Hausdorffness of complex/proper-field analytifications, and nonemptiness over every
   nontrivial commutative ring `R`.
2. **The affine De Concini–Procesi coordinate wonderful model `wonderfulCoordModel R n k`** (`Y_k`),
   starting from `𝔸ⁿ_R = Spec (.of (MvPolynomial (Fin n) R))` and blowing up `0, 1, …, k`-dim
   coordinate subspace unions (`d < n`, `I.card = n - d`). We identify
   `wonderfulCoordModel R n 0 ≅ originBlowup R (n - 1)` for `0 < n`, prove unconditional
   separatedness, projectivity over `[IsNoetherianRing R]`, Hausdorffness of analytifications over
   `ℂ` (and topological fields), and nonemptiness over every nontrivial commutative ring `R`.
3. **Explicit `k = 0` homotopy equivalence (`ℂ`)**: using the incidence closed immersion
   `originBlowupIncidenceHom ℂ m` into `ℂ^{m+1} × (projectiveSpace ℂ m).Analytification ℂ` and
   radial scaling `(t, (x, q)) ↦ (t • x, q)` verified on the standard blowup charts
   `originBlowupChartι ℂ m i`, we construct a `ContinuousMap.HomotopyEquiv` from
   `(originBlowup ℂ m).Analytification ℂ` to `(projectiveSpace ℂ m).Analytification ℂ`, and
   deduce `Nonempty (ContinuousMap.HomotopyEquiv ((wonderfulCoordModel ℂ n 0).Analytification ℂ)
   ((permutohedralBlowup ℂ n 0).Analytification ℂ))` for `0 < n`.

## Main declarations

* `AlgebraicGeometry.ProjBlowupStage`, `AlgebraicGeometry.permutohedralCenter`,
  `AlgebraicGeometry.permutohedralStage`, `AlgebraicGeometry.permutohedralStepProj`,
  `AlgebraicGeometry.permutohedralBlowup`, `AlgebraicGeometry.permutohedralBlowupToProj`.
* `AlgebraicGeometry.isSeparated_permutohedralBlowupToProj`,
  `AlgebraicGeometry.instIsLocallyNoetherianPermutohedralStage`,
  `AlgebraicGeometry.isProjective_permutohedralBlowupToProj`,
  `AlgebraicGeometry.instIsProjectiveOverPermutohedralBlowup`,
  `AlgebraicGeometry.instCompactSpaceAnalytificationPermutohedralBlowup`,
  `AlgebraicGeometry.t2Space_analytification_permutohedralBlowup`,
  `AlgebraicGeometry.nonempty_permutohedralBlowup`.
* `AlgebraicGeometry.AffineBlowupStage`, `AlgebraicGeometry.wonderfulCenter`,
  `AlgebraicGeometry.wonderfulStage`, `AlgebraicGeometry.wonderfulStepProj`,
  `AlgebraicGeometry.wonderfulCoordModel`, `AlgebraicGeometry.wonderfulCoordToAffine`,
  `AlgebraicGeometry.wonderfulCoordModelZeroIsoOriginBlowup`.
* `AlgebraicGeometry.isSeparated_wonderfulCoordToAffine`,
  `AlgebraicGeometry.isProjective_wonderfulCoordToAffine`,
  `AlgebraicGeometry.t2Space_analytification_wonderfulCoordModel`,
  `AlgebraicGeometry.nonempty_wonderfulCoordModel`.
* `AlgebraicGeometry.originBlowupAnalytificationHomotopyEquiv`,
  `AlgebraicGeometry.wonderfulCoordModel_zero_homotopyEquiv_permutohedralBlowup`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open HomogeneousLocalization TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

section SharedLiftHelper

private lemma comap_finset_inf_eq_top_of_forall {R : Type u} [CommRing R] {X : Scheme.{u}}
    {α : Type*} (s : Finset α) (J : α → X.IdealSheafData) (f : Spec (.of R) ⟶ X)
    (hJ : ∀ a ∈ s, (J a).comap f = ⊤) :
    (s.inf J).comap f = ⊤ := by
  classical
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap, eq_bot_iff]
  intro q hq
  change f q ∈ ((s.inf J).support : Set X) at hq
  rw [Scheme.IdealSheafData.support_finset_inf] at hq
  have hmem : ∃ a ∈ s, f q ∈ ((J a).support : Set X) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty, Closeds.coe_bot, Set.mem_empty_iff_false] at hq
    | insert a s ha ih =>
      rw [Finset.sup_insert, Closeds.coe_sup, Set.mem_union] at hq
      rcases hq with hqa | hqs
      · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
      · obtain ⟨b, hbs, hqb⟩ := ih (fun x hx ↦ hJ x (Finset.mem_insert_of_mem hx)) hqs
        exact ⟨b, Finset.mem_insert_of_mem hbs, hqb⟩
  obtain ⟨a, has, hqa⟩ := hmem
  have hq' : q ∈ ((J a).comap f).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hqa
  rw [hJ a has, Scheme.IdealSheafData.support_top] at hq'
  exact hq'

private lemma lift_spec_avoiding_step {R : Type u} [CommRing R] {X : Scheme.{u}} {α : Type*}
    (c : X.IdealSheafData) (J : α → X.IdealSheafData) (p : α → Prop)
    (f : Spec (.of R) ⟶ X) (hc : c.comap f = ⊤)
    (hJ : ∀ a, p a → (J a).comap f = ⊤) :
    ∃ f' : Spec (.of R) ⟶ c.blowup,
      f' ≫ c.blowupToBase = f ∧
      ∀ a, p a → (c.strictTransformAlong c.blowupToBase (J a)).comap f' = ⊤ := by
  have hcart : (c.comap f).IsEffectiveCartier := by
    rw [hc]
    exact Scheme.IdealSheafData.isEffectiveCartier_top _
  let f' : Spec (.of R) ⟶ c.blowup := IsBlowupAlong.lift c c.blowupToBase f hcart
  have hcomp : f' ≫ c.blowupToBase = f := IsBlowupAlong.lift_comp c c.blowupToBase f hcart
  refine ⟨f', hcomp, fun a ha ↦ ?_⟩
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap, eq_bot_iff]
  intro q hq
  change f' q ∈ ((c.strictTransformAlong c.blowupToBase (J a)).support : Set c.blowup) at hq
  rw [Scheme.IdealSheafData.support_strictTransformAlong] at hq
  let F : Set c.blowup := c.blowupToBase ⁻¹' ((J a).support : Set X)
  have hF_closed : IsClosed F := (J a).support.isClosed.preimage c.blowupToBase.continuous
  have hsub : c.blowupToBase ⁻¹' (((J a).support : Set X) \ (c.support : Set X)) ⊆ F :=
    fun _ hx ↦ hx.1
  have hfq : f' q ∈ F := closure_minimal hsub hF_closed hq
  have hfq' : f q ∈ ((J a).support : Set X) := by
    have : c.blowupToBase (f' q) = f q := Scheme.Hom.comp_apply f' c.blowupToBase q ▸
      congrArg (fun g : Spec (.of R) ⟶ X ↦ g q) hcomp
    rwa [← this]
  have hq_mem : q ∈ ((J a).comap f).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hfq'
  rw [hJ a ha, Scheme.IdealSheafData.support_top] at hq_mem
  exact hq_mem

end SharedLiftHelper

/-! ### 1. Projective permutohedral iterated blowup tower `𝒳_k` -/

section PermutohedralBlowup

/-- Intermediate stage in an iterated blowup tower over `projectiveSpace R m`, bundling the ambient
scheme, its structural projection to `projectiveSpace R m`, and the strict-transform ideal sheaves
indexed by coordinate subsets `I : Finset (Fin (m + 1))`. -/
structure ProjBlowupStage (R : Type u) [CommRing R] (m : ℕ) where
  /-- The underlying scheme at this blowup stage. -/
  scheme : Scheme.{u}
  /-- The composite projection to `projectiveSpace R m`. -/
  toProj : scheme ⟶ projectiveSpace R m
  /-- Strict-transform coordinate subspace ideal sheaves at this stage. -/
  subspaceSheaf : Finset (Fin (m + 1)) → scheme.IdealSheafData

/-- The blowup center at stage `r` of the permutohedral tower on `projectiveSpace R m`: when
`r < m`, the scheme-theoretic union (infimum of ideal sheaves) of the `r`-dimensional coordinate
subspaces (`I.card = m - r`); otherwise the unit ideal sheaf `⊤`. -/
noncomputable def permutohedralCenter (R : Type u) [CommRing R] (m r : ℕ)
    (st : ProjBlowupStage R m) : st.scheme.IdealSheafData :=
  if r < m then
    (Finset.univ.filter fun I : Finset (Fin (m + 1)) ↦ I.card = m - r).inf st.subspaceSheaf
  else ⊤

/-- Definitional expansion of `permutohedralCenter`. -/
theorem permutohedralCenter_def (R : Type u) [CommRing R] (m r : ℕ)
    (st : ProjBlowupStage R m) :
    permutohedralCenter R m r st =
      if r < m then
        (Finset.univ.filter fun I : Finset (Fin (m + 1)) ↦ I.card = m - r).inf st.subspaceSheaf
      else ⊤ :=
  rfl

/-- Evaluation of `permutohedralCenter` for `r < m`. -/
@[simp, grind =]
theorem permutohedralCenter_of_lt (R : Type u) [CommRing R] {m r : ℕ} (hr : r < m)
    (st : ProjBlowupStage R m) :
    permutohedralCenter R m r st =
      (Finset.univ.filter fun I : Finset (Fin (m + 1)) ↦ I.card = m - r).inf st.subspaceSheaf := by
  simp [permutohedralCenter_def, hr]

/-- Evaluation of `permutohedralCenter` for `m ≤ r`. -/
@[simp, grind =]
theorem permutohedralCenter_of_not_lt (R : Type u) [CommRing R] {m r : ℕ} (hr : ¬ r < m)
    (st : ProjBlowupStage R m) :
    permutohedralCenter R m r st = ⊤ := by
  simp [permutohedralCenter_def, hr]

/-- Recursive construction of stage `r` in the permutohedral iterated blowup tower of
`projectiveSpace R m`. -/
noncomputable def permutohedralStage (R : Type u) [CommRing R] (m : ℕ) :
    ℕ → ProjBlowupStage R m
  | 0 =>
    { scheme := projectiveSpace R m
      toProj := 𝟙 (projectiveSpace R m)
      subspaceSheaf := projCoordSubspaceIdealSheaf R m }
  | r + 1 =>
    let st := permutohedralStage R m r
    let center := permutohedralCenter R m r st
    { scheme := center.blowup
      toProj := center.blowupToBase ≫ st.toProj
      subspaceSheaf := fun I ↦
        center.strictTransformAlong center.blowupToBase (st.subspaceSheaf I) }

/-- Definitional expansion of `permutohedralStage` at stage `0`. -/
@[simp, grind =]
theorem permutohedralStage_zero (R : Type u) [CommRing R] (m : ℕ) :
    permutohedralStage R m 0 =
      { scheme := projectiveSpace R m
        toProj := 𝟙 (projectiveSpace R m)
        subspaceSheaf := projCoordSubspaceIdealSheaf R m } :=
  rfl

/-- Scheme at stage `r + 1` of `permutohedralStage`. -/
@[simp, grind =]
theorem permutohedralStage_succ_scheme (R : Type u) [CommRing R] (m r : ℕ) :
    (permutohedralStage R m (r + 1)).scheme =
      (permutohedralCenter R m r (permutohedralStage R m r)).blowup :=
  rfl

/-- Projection to `projectiveSpace R m` at stage `r + 1` of `permutohedralStage`. -/
@[simp, grind =]
theorem permutohedralStage_succ_toProj (R : Type u) [CommRing R] (m r : ℕ) :
    (permutohedralStage R m (r + 1)).toProj =
      (permutohedralCenter R m r (permutohedralStage R m r)).blowupToBase ≫
        (permutohedralStage R m r).toProj :=
  rfl

/-- Strict-transform coordinate subspace ideal sheaf at stage `r + 1` of `permutohedralStage`. -/
@[simp, grind =]
theorem permutohedralStage_succ_subspaceSheaf (R : Type u) [CommRing R] (m r : ℕ)
    (I : Finset (Fin (m + 1))) :
    (permutohedralStage R m (r + 1)).subspaceSheaf I =
      (permutohedralCenter R m r (permutohedralStage R m r)).strictTransformAlong
        (permutohedralCenter R m r (permutohedralStage R m r)).blowupToBase
        ((permutohedralStage R m r).subspaceSheaf I) :=
  rfl

/-- The single-step blowup morphism from stage `r + 1` to stage `r` in the permutohedral tower. -/
noncomputable def permutohedralStepProj (R : Type u) [CommRing R] (m r : ℕ) :
    (permutohedralStage R m (r + 1)).scheme ⟶ (permutohedralStage R m r).scheme :=
  (permutohedralCenter R m r (permutohedralStage R m r)).blowupToBase

/-- Definitional expansion of `permutohedralStepProj`. -/
theorem permutohedralStepProj_def (R : Type u) [CommRing R] (m r : ℕ) :
    permutohedralStepProj R m r =
      (permutohedralCenter R m r (permutohedralStage R m r)).blowupToBase :=
  rfl

/-- Compatibility of `permutohedralStepProj` with the projections to `projectiveSpace R m`. -/
@[reassoc (attr := simp), grind =]
theorem permutohedralStepProj_toProj (R : Type u) [CommRing R] (m r : ℕ) :
    permutohedralStepProj R m r ≫ (permutohedralStage R m r).toProj =
      (permutohedralStage R m (r + 1)).toProj :=
  rfl

/-- Each step morphism `permutohedralStepProj R m r` satisfies the universal property of the blowup
along `permutohedralCenter R m r (permutohedralStage R m r)`. -/
instance instIsBlowupAlongPermutohedralStepProj (R : Type u) [CommRing R] (m r : ℕ) :
    IsBlowupAlong (permutohedralCenter R m r (permutohedralStage R m r))
      (permutohedralStepProj R m r) :=
  Scheme.IdealSheafData.instIsBlowupAlongBlowupToBase _

/-- Every stage `permutohedralStage R m r` is a scheme over `Spec (.of R)`. -/
noncomputable instance instOverPermutohedralStage (R : Type u) [CommRing R] (m r : ℕ) :
    (permutohedralStage R m r).scheme.Over (Spec (.of R)) where
  hom := (permutohedralStage R m r).toProj ≫ (projectiveSpace R m ↘ Spec (.of R))

/-- The `k`-th projective permutohedral iterated blowup `𝒳_k` of `ℙ^{n-1}_R`. -/
noncomputable def permutohedralBlowup (R : Type u) [CommRing R] (n k : ℕ) : Scheme.{u} :=
  (permutohedralStage R (n - 1) k).scheme

/-- Definitional expansion of `permutohedralBlowup`. -/
theorem permutohedralBlowup_def (R : Type u) [CommRing R] (n k : ℕ) :
    permutohedralBlowup R n k = (permutohedralStage R (n - 1) k).scheme :=
  rfl

/-- At `k = 0`, `permutohedralBlowup R n 0` equals `projectiveSpace R (n - 1)`. -/
@[simp, grind =]
theorem permutohedralBlowup_zero (R : Type u) [CommRing R] (n : ℕ) :
    permutohedralBlowup R n 0 = projectiveSpace R (n - 1) :=
  rfl

/-- Alias for `permutohedralBlowup_zero`. -/
theorem permutohedralBlowup_zero_def (R : Type u) [CommRing R] (n : ℕ) :
    permutohedralBlowup R n 0 = projectiveSpace R (n - 1) :=
  rfl

/-- Composite projection from `permutohedralBlowup R n k` to `projectiveSpace R (n - 1)`. -/
noncomputable def permutohedralBlowupToProj (R : Type u) [CommRing R] (n k : ℕ) :
    permutohedralBlowup R n k ⟶ projectiveSpace R (n - 1) :=
  (permutohedralStage R (n - 1) k).toProj

/-- Definitional expansion of `permutohedralBlowupToProj`. -/
theorem permutohedralBlowupToProj_def (R : Type u) [CommRing R] (n k : ℕ) :
    permutohedralBlowupToProj R n k = (permutohedralStage R (n - 1) k).toProj :=
  rfl

/-- Canonical `Scheme.Over (Spec (.of R))` instance on `permutohedralBlowup R n k`. -/
noncomputable instance instOverPermutohedralBlowup (R : Type u) [CommRing R] (n k : ℕ) :
    (permutohedralBlowup R n k).Over (Spec (.of R)) where
  hom := permutohedralBlowupToProj R n k ≫ (projectiveSpace R (n - 1) ↘ Spec (.of R))

/-- The projection `permutohedralBlowupToProj R n k` is a morphism over `Spec (.of R)`. -/
instance instIsOverPermutohedralBlowupToProj (R : Type u) [CommRing R] (n k : ℕ) :
    (permutohedralBlowupToProj R n k).IsOver (Spec (.of R)) where
  comp_over := rfl

/-- Canonical `Spec R`-isomorphism `permutohedralBlowup R n 0 ≅ projectiveSpace R (n - 1)`. -/
noncomputable def permutohedralBlowupZeroIso (R : Type u) [CommRing R] (n : ℕ) :
    permutohedralBlowup R n 0 ≅ projectiveSpace R (n - 1) :=
  eqToIso (permutohedralBlowup_zero R n)

/-- The `k = 0` identification `permutohedralBlowupZeroIso R n` is a morphism over `Spec R`. -/
instance instIsOverPermutohedralBlowupZeroIsoHom (R : Type u) [CommRing R] (n : ℕ) :
    (permutohedralBlowupZeroIso R n).hom.IsOver (Spec (.of R)) where
  comp_over := by
    change eqToHom (permutohedralBlowup_zero R n) ≫ (projectiveSpace R (n - 1) ↘ Spec (.of R)) =
      permutohedralBlowupToProj R n 0 ≫ (projectiveSpace R (n - 1) ↘ Spec (.of R))
    have h0 : permutohedralBlowupToProj R n 0 =
        eqToHom (permutohedralBlowup_zero R n) ≫ 𝟙 (projectiveSpace R (n - 1)) := rfl
    rw [h0, Category.comp_id]

private theorem isSeparated_permutohedralStage_toProj (R : Type u) [CommRing R] (m : ℕ) :
    ∀ r : ℕ, IsSeparated (permutohedralStage R m r).toProj
  | 0 => inferInstanceAs (IsSeparated (𝟙 (projectiveSpace R m)))
  | r + 1 => by
    have ih := isSeparated_permutohedralStage_toProj R m r
    rw [permutohedralStage_succ_toProj]
    exact MorphismProperty.comp_mem @IsSeparated _ _ (CommMon.isSeparated_relativeProjToBase _) ih

/-- Unconditionally over any commutative ring `R`, `permutohedralBlowupToProj R n k` is
separated. -/
@[instance]
theorem isSeparated_permutohedralBlowupToProj (R : Type u) [CommRing R] (n k : ℕ) :
    IsSeparated (permutohedralBlowupToProj R n k) :=
  isSeparated_permutohedralStage_toProj R (n - 1) k

/-- Over any Noetherian ring `R`, every stage `(permutohedralStage R m r).scheme` is locally
Noetherian. -/
instance instIsLocallyNoetherianPermutohedralStage (R : Type u) [CommRing R] [IsNoetherianRing R]
    (m : ℕ) : ∀ r : ℕ, IsLocallyNoetherian (permutohedralStage R m r).scheme
  | 0 => inferInstanceAs (IsLocallyNoetherian (projectiveSpace R m))
  | r + 1 => by
    have ih := instIsLocallyNoetherianPermutohedralStage R m r
    rw [permutohedralStage_succ_scheme]
    exact LocallyOfFiniteType.isLocallyNoetherian
      (permutohedralCenter R m r (permutohedralStage R m r)).blowupToBase

private theorem isProjective_permutohedralStage_over (R : Type u) [CommRing R] [IsNoetherianRing R]
    (m : ℕ) : ∀ r : ℕ, IsProjective ((permutohedralStage R m r).scheme ↘ Spec (.of R))
  | 0 => by
    change IsProjective (𝟙 (projectiveSpace R m) ≫ (projectiveSpace R m ↘ Spec (.of R)))
    rw [Category.id_comp]
    infer_instance
  | r + 1 => by
    have ih := isProjective_permutohedralStage_over R m r
    have hcomp := IsProjective.comp_blowupToBase (R := R)
      (X := (permutohedralStage R m r).scheme)
      (permutohedralCenter R m r (permutohedralStage R m r))
    change IsProjective ((permutohedralCenter R m r (permutohedralStage R m r)).blowupToBase ≫
      (permutohedralStage R m r).toProj ≫ (projectiveSpace R m ↘ Spec (.of R))) at hcomp
    rwa [← Category.assoc] at hcomp

/-- Over a Noetherian ring `R`, `permutohedralBlowupToProj R n k` is a projective morphism. -/
@[instance]
theorem isProjective_permutohedralBlowupToProj (R : Type u) [CommRing R] [IsNoetherianRing R]
    (n k : ℕ) : IsProjective (permutohedralBlowupToProj R n k) := by
  have hproj : IsProjective ((permutohedralBlowup R n k) ↘ Spec (.of R)) :=
    isProjective_permutohedralStage_over R (n - 1) k
  exact IsProjective.of_comp_spec (R := R) (permutohedralBlowupToProj R n k)

/-- Over a Noetherian ring `R`, `permutohedralBlowup R n k` is projective over `R`. -/
instance instIsProjectiveOverPermutohedralBlowup (R : Type u) [CommRing R] [IsNoetherianRing R]
    (n k : ℕ) : (permutohedralBlowup R n k).IsProjectiveOver R :=
  have : IsProjective (permutohedralBlowup R n k ↘ Spec (.of R)) :=
    isProjective_permutohedralStage_over R (n - 1) k
  IsProjective.isProjectiveOver R (permutohedralBlowup R n k)

/-- Over any proper nontrivially normed field `K`, the analytification
`(permutohedralBlowup K n k).Analytification K` is compact. -/
instance instCompactSpaceAnalytificationPermutohedralBlowup (K : Type u)
    [NontriviallyNormedField K] [ProperSpace K] (n k : ℕ) :
    CompactSpace ((permutohedralBlowup K n k).Analytification K) :=
  Scheme.Analytification.instCompactSpaceOfIsProjectiveOver

/-- Over any `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion (in particular `K = ℂ`), `(permutohedralBlowup K n k).Analytification K` is Hausdorff
(`T₂`). -/
@[instance]
theorem t2Space_analytification_permutohedralBlowup (K : Type u) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] (n k : ℕ) :
    T2Space ((permutohedralBlowup K n k).Analytification K) :=
  Scheme.Analytification.t2Space_of_isProjectiveOver

private theorem exists_spec_point_permutohedralStage (R : Type u) [CommRing R] (m : ℕ) :
    ∀ r : ℕ, ∃ f : Spec (.of R) ⟶ (permutohedralStage R m r).scheme,
      ∀ I : Finset (Fin (m + 1)), I.Nonempty →
        ((permutohedralStage R m r).subspaceSheaf I).comap f = ⊤
  | 0 => ⟨projAllOnesPoint R m, fun _ hI ↦ comap_projCoordSubspaceIdealSheaf_allOnes R m hI⟩
  | r + 1 => by
    obtain ⟨f, hf⟩ := exists_spec_point_permutohedralStage R m r
    have hc : (permutohedralCenter R m r (permutohedralStage R m r)).comap f = ⊤ := by
      by_cases hr : r < m
      · rw [permutohedralCenter_of_lt R hr]
        refine comap_finset_inf_eq_top_of_forall _ _ f fun I hI ↦ hf I ?_
        have hcard := (Finset.mem_filter.mp hI).2
        exact Finset.card_pos.mp (by omega)
      · rw [permutohedralCenter_of_not_lt R hr, Scheme.IdealSheafData.comap_top]
    obtain ⟨f', -, hf'⟩ := lift_spec_avoiding_step
      (permutohedralCenter R m r (permutohedralStage R m r))
      (permutohedralStage R m r).subspaceSheaf Finset.Nonempty f hc hf
    exact ⟨f', hf'⟩

/-- Over any nontrivial commutative ring `R`, the projective permutohedral blowup
`permutohedralBlowup R n k` is nonempty. -/
@[instance]
theorem nonempty_permutohedralBlowup (R : Type u) [CommRing R] [Nontrivial R] (n k : ℕ) :
    Nonempty (permutohedralBlowup R n k) := by
  obtain ⟨f, -⟩ := exists_spec_point_permutohedralStage R (n - 1) k
  obtain ⟨q⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mpr ‹_›
  exact ⟨f q⟩

end PermutohedralBlowup

/-! ### 2. Affine De Concini–Procesi wonderful model `Y_k` -/

section WonderfulModel

/-- Intermediate stage in an iterated blowup tower over `Spec (.of (MvPolynomial (Fin n) R))`,
bundling the ambient scheme, its projection to `𝔸ⁿ_R`, and strict-transform ideal sheaves indexed
by `I : Finset (Fin n)`. -/
structure AffineBlowupStage (R : Type u) [CommRing R] (n : ℕ) where
  /-- The underlying scheme at this blowup stage. -/
  scheme : Scheme.{u}
  /-- The composite projection to `Spec (.of (MvPolynomial (Fin n) R))`. -/
  toAffine : scheme ⟶ Spec (.of (MvPolynomial (Fin n) R))
  /-- Strict-transform coordinate subspace ideal sheaves at this stage. -/
  subspaceSheaf : Finset (Fin n) → scheme.IdealSheafData

/-- The blowup center at stage `d` of the affine wonderful tower on `𝔸ⁿ_R`: when `d < n`, the
infimum of strict-transform ideal sheaves of coordinate subspaces of codimension `n - d`
(`I.card = n - d`); otherwise `⊤`. -/
noncomputable def wonderfulCenter (R : Type u) [CommRing R] (n d : ℕ)
    (st : AffineBlowupStage R n) : st.scheme.IdealSheafData :=
  if d < n then
    (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = n - d).inf st.subspaceSheaf
  else ⊤

/-- Definitional expansion of `wonderfulCenter`. -/
theorem wonderfulCenter_def (R : Type u) [CommRing R] (n d : ℕ) (st : AffineBlowupStage R n) :
    wonderfulCenter R n d st =
      if d < n then
        (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = n - d).inf st.subspaceSheaf
      else ⊤ :=
  rfl

/-- Evaluation of `wonderfulCenter` for `d < n`. -/
@[simp, grind =]
theorem wonderfulCenter_of_lt (R : Type u) [CommRing R] {n d : ℕ} (hd : d < n)
    (st : AffineBlowupStage R n) :
    wonderfulCenter R n d st =
      (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = n - d).inf st.subspaceSheaf := by
  simp [wonderfulCenter_def, hd]

/-- Evaluation of `wonderfulCenter` for `n ≤ d`. -/
@[simp, grind =]
theorem wonderfulCenter_of_not_lt (R : Type u) [CommRing R] {n d : ℕ} (hd : ¬ d < n)
    (st : AffineBlowupStage R n) :
    wonderfulCenter R n d st = ⊤ := by
  simp [wonderfulCenter_def, hd]

/-- Recursive construction of stage `d` in the De Concini–Procesi wonderful blowup tower of
`𝔸ⁿ_R`. -/
noncomputable def wonderfulStage (R : Type u) [CommRing R] (n : ℕ) :
    ℕ → AffineBlowupStage R n
  | 0 =>
    { scheme := Spec (.of (MvPolynomial (Fin n) R))
      toAffine := 𝟙 (Spec (.of (MvPolynomial (Fin n) R)))
      subspaceSheaf := affineCoordSubspaceIdealSheaf R n }
  | d + 1 =>
    let st := wonderfulStage R n d
    let center := wonderfulCenter R n d st
    { scheme := center.blowup
      toAffine := center.blowupToBase ≫ st.toAffine
      subspaceSheaf := fun I ↦
        center.strictTransformAlong center.blowupToBase (st.subspaceSheaf I) }

/-- Definitional expansion of `wonderfulStage` at stage `0`. -/
@[simp, grind =]
theorem wonderfulStage_zero (R : Type u) [CommRing R] (n : ℕ) :
    wonderfulStage R n 0 =
      { scheme := Spec (.of (MvPolynomial (Fin n) R))
        toAffine := 𝟙 (Spec (.of (MvPolynomial (Fin n) R)))
        subspaceSheaf := affineCoordSubspaceIdealSheaf R n } :=
  rfl

/-- Scheme at stage `d + 1` of `wonderfulStage`. -/
@[simp, grind =]
theorem wonderfulStage_succ_scheme (R : Type u) [CommRing R] (n d : ℕ) :
    (wonderfulStage R n (d + 1)).scheme =
      (wonderfulCenter R n d (wonderfulStage R n d)).blowup :=
  rfl

/-- Projection to `𝔸ⁿ_R` at stage `d + 1` of `wonderfulStage`. -/
@[simp, grind =]
theorem wonderfulStage_succ_toAffine (R : Type u) [CommRing R] (n d : ℕ) :
    (wonderfulStage R n (d + 1)).toAffine =
      (wonderfulCenter R n d (wonderfulStage R n d)).blowupToBase ≫
        (wonderfulStage R n d).toAffine :=
  rfl

/-- Strict-transform coordinate subspace ideal sheaf at stage `d + 1` of `wonderfulStage`. -/
@[simp, grind =]
theorem wonderfulStage_succ_subspaceSheaf (R : Type u) [CommRing R] (n d : ℕ)
    (I : Finset (Fin n)) :
    (wonderfulStage R n (d + 1)).subspaceSheaf I =
      (wonderfulCenter R n d (wonderfulStage R n d)).strictTransformAlong
        (wonderfulCenter R n d (wonderfulStage R n d)).blowupToBase
        ((wonderfulStage R n d).subspaceSheaf I) :=
  rfl

/-- Single-step blowup morphism from stage `d + 1` to stage `d` in the wonderful tower. -/
noncomputable def wonderfulStepProj (R : Type u) [CommRing R] (n d : ℕ) :
    (wonderfulStage R n (d + 1)).scheme ⟶ (wonderfulStage R n d).scheme :=
  (wonderfulCenter R n d (wonderfulStage R n d)).blowupToBase

/-- Definitional expansion of `wonderfulStepProj`. -/
theorem wonderfulStepProj_def (R : Type u) [CommRing R] (n d : ℕ) :
    wonderfulStepProj R n d = (wonderfulCenter R n d (wonderfulStage R n d)).blowupToBase :=
  rfl

/-- Compatibility of `wonderfulStepProj` with the projections to `𝔸ⁿ_R`. -/
@[reassoc (attr := simp), grind =]
theorem wonderfulStepProj_toAffine (R : Type u) [CommRing R] (n d : ℕ) :
    wonderfulStepProj R n d ≫ (wonderfulStage R n d).toAffine =
      (wonderfulStage R n (d + 1)).toAffine :=
  rfl

/-- Every stage `wonderfulStage R n d` is a scheme over `Spec (.of R)`. -/
noncomputable instance instOverWonderfulStage (R : Type u) [CommRing R] (n d : ℕ) :
    (wonderfulStage R n d).scheme.Over (Spec (.of R)) where
  hom := (wonderfulStage R n d).toAffine ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R)))

/-- The affine De Concini–Procesi wonderful model `Y_k` at truncation level `k`, obtained after
`k + 1` blowups (`d = 0, …, k`) of `𝔸ⁿ_R`. -/
noncomputable def wonderfulCoordModel (R : Type u) [CommRing R] (n k : ℕ) : Scheme.{u} :=
  (wonderfulStage R n (k + 1)).scheme

/-- Definitional expansion of `wonderfulCoordModel`. -/
theorem wonderfulCoordModel_def (R : Type u) [CommRing R] (n k : ℕ) :
    wonderfulCoordModel R n k = (wonderfulStage R n (k + 1)).scheme :=
  rfl

/-- Composite projection `wonderfulCoordModel R n k ⟶ Spec (.of (MvPolynomial (Fin n) R))`. -/
noncomputable def wonderfulCoordToAffine (R : Type u) [CommRing R] (n k : ℕ) :
    wonderfulCoordModel R n k ⟶ Spec (.of (MvPolynomial (Fin n) R)) :=
  (wonderfulStage R n (k + 1)).toAffine

/-- Definitional expansion of `wonderfulCoordToAffine`. -/
theorem wonderfulCoordToAffine_def (R : Type u) [CommRing R] (n k : ℕ) :
    wonderfulCoordToAffine R n k = (wonderfulStage R n (k + 1)).toAffine :=
  rfl

/-- Canonical `Scheme.Over (Spec (.of R))` instance on `wonderfulCoordModel R n k`. -/
noncomputable instance instOverWonderfulCoordModel (R : Type u) [CommRing R] (n k : ℕ) :
    (wonderfulCoordModel R n k).Over (Spec (.of R)) where
  hom := wonderfulCoordToAffine R n k ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R)))

/-- Canonical `Scheme.Over (Spec (.of R))` instance on `originBlowup R m` via
`originBlowupToSpec R m`. -/
noncomputable instance instOverOriginBlowup (R : Type u) [CommRing R] (m : ℕ) :
    (originBlowup R m).Over (Spec (.of R)) where
  hom := originBlowupToSpec R m

private lemma wonderfulCenter_zero_eq_univ (R : Type u) [CommRing R] {n : ℕ} (hn : 0 < n) :
    wonderfulCenter R n 0 (wonderfulStage R n 0) =
      affineCoordSubspaceIdealSheaf R n Finset.univ := by
  rw [wonderfulCenter_of_lt R hn]
  change (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = n - 0).inf
      (affineCoordSubspaceIdealSheaf R n) = affineCoordSubspaceIdealSheaf R n Finset.univ
  have hfilt : (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = n - 0) =
      ({Finset.univ} : Finset (Finset (Fin n))) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card I (h.trans (Fintype.card_fin n).symm),
      fun h ↦ by subst h; exact Fintype.card_fin n⟩
  rw [hfilt, Finset.inf_singleton]

private lemma affineFinIsoSucc_comap_univ (R : Type u) [CommRing R] {n : ℕ} (hn : 0 < n) :
    let eSpec := specRingEquivIso
      (MvPolynomial.renameEquiv R (finCongr (Nat.succ_pred_eq_of_pos hn).symm)).symm.toRingEquiv
    (affineCoordSubspaceIdealSheaf R ((n - 1) + 1) Finset.univ).comap eSpec.hom =
      affineCoordSubspaceIdealSheaf R n Finset.univ := by
  intro eSpec
  have hmap : (originIdeal R (n - 1)).map
      ((MvPolynomial.renameEquiv R
        (finCongr (Nat.succ_pred_eq_of_pos hn).symm)).symm.toRingHom) =
      affineCoordSubspaceIdeal R (Finset.univ : Finset (Fin n)) := by
    rw [originIdeal_def, Ideal.map_span, affineCoordSubspaceIdeal_def, Finset.coe_univ,
      Set.image_univ]
    congr 1
    ext p
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨(finCongr (Nat.succ_pred_eq_of_pos hn).symm).symm j,
        by simpa [MvPolynomial.renameEquiv] using hj⟩,
      fun ⟨i, hi⟩ ↦ ⟨finCongr (Nat.succ_pred_eq_of_pos hn).symm i,
        by simpa [MvPolynomial.renameEquiv] using hi⟩⟩
  rw [affineCoordSubspaceIdealSheaf_univ, affineCoordSubspaceIdealSheaf_def,
    show eSpec.hom = Spec.map (CommRingCat.ofHom
      (MvPolynomial.renameEquiv R
        (finCongr (Nat.succ_pred_eq_of_pos hn).symm)).symm.toRingHom) from rfl,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom, hmap]

private lemma isBlowupAlong_wonderfulCenter_zero (R : Type u) [CommRing R] {n : ℕ} (hn : 0 < n) :
    let eSpec := specRingEquivIso
      (MvPolynomial.renameEquiv R (finCongr (Nat.succ_pred_eq_of_pos hn).symm)).symm.toRingEquiv
    IsBlowupAlong (wonderfulCenter R n 0 (wonderfulStage R n 0))
      (originBlowupToAffineSpace R (n - 1) ≫ eSpec.inv) := by
  intro eSpec
  have hblowOrigin : IsBlowupAlong (affineCoordSubspaceIdealSheaf R ((n - 1) + 1) Finset.univ)
      (originBlowupToAffineSpace R (n - 1)) := by
    rw [affineCoordSubspaceIdealSheaf_univ, originBlowupToAffineSpace_def]
    exact instIsBlowupAlongToSpecCoeffReesAlgebra (originIdeal R (n - 1))
  rw [wonderfulCenter_zero_eq_univ R hn]
  exact IsBlowupAlong.of_iso_target
    (π₁ := originBlowupToAffineSpace R (n - 1) ≫ eSpec.inv)
    (π₂ := originBlowupToAffineSpace R (n - 1)) eSpec (by simp) (affineFinIsoSucc_comap_univ R hn)

/-- For `0 < n`, the `k = 0` affine wonderful model `wonderfulCoordModel R n 0` is canonically
isomorphic over `Spec R` to `originBlowup R (n - 1)`. -/
@[no_expose]
noncomputable def wonderfulCoordModelZeroIsoOriginBlowup (R : Type u) [CommRing R] {n : ℕ}
    (hn : 0 < n) : wonderfulCoordModel R n 0 ≅ originBlowup R (n - 1) :=
  let eSpec := specRingEquivIso
    (MvPolynomial.renameEquiv R (finCongr (Nat.succ_pred_eq_of_pos hn).symm)).symm.toRingEquiv
  have : IsBlowupAlong (wonderfulCenter R n 0 (wonderfulStage R n 0))
      (originBlowupToAffineSpace R (n - 1) ≫ eSpec.inv) :=
    isBlowupAlong_wonderfulCenter_zero R hn
  (IsBlowupAlong.isoBlowup (wonderfulCenter R n 0 (wonderfulStage R n 0))
    (originBlowupToAffineSpace R (n - 1) ≫ eSpec.inv)).symm

/-- Compatibility of `(wonderfulCoordModelZeroIsoOriginBlowup R hn).hom` with the projections to
`Spec R`. -/
@[reassoc (attr := simp), grind =]
theorem wonderfulCoordModelZeroIsoOriginBlowup_hom_toSpec (R : Type u) [CommRing R]
    {n : ℕ} (hn : 0 < n) :
    (wonderfulCoordModelZeroIsoOriginBlowup R hn).hom ≫ originBlowupToSpec R (n - 1) =
      wonderfulCoordToAffine R n 0 ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))) := by
  let eSpec := specRingEquivIso
    (MvPolynomial.renameEquiv R (finCongr (Nat.succ_pred_eq_of_pos hn).symm)).symm.toRingEquiv
  have : IsBlowupAlong (wonderfulCenter R n 0 (wonderfulStage R n 0))
      (originBlowupToAffineSpace R (n - 1) ≫ eSpec.inv) :=
    isBlowupAlong_wonderfulCenter_zero R hn
  have haff : (wonderfulCoordModelZeroIsoOriginBlowup R hn).hom ≫
      originBlowupToAffineSpace R (n - 1) ≫ eSpec.inv = wonderfulCoordToAffine R n 0 := by
    change (IsBlowupAlong.isoBlowup (wonderfulCenter R n 0 (wonderfulStage R n 0))
        (originBlowupToAffineSpace R (n - 1) ≫ eSpec.inv)).symm.hom ≫
      originBlowupToAffineSpace R (n - 1) ≫ eSpec.inv =
      (wonderfulCenter R n 0 (wonderfulStage R n 0)).blowupToBase ≫ 𝟙 _
    rw [Iso.symm_hom, Category.comp_id]
    exact IsBlowupAlong.isoBlowup_inv_comp (wonderfulCenter R n 0 (wonderfulStage R n 0))
      (originBlowupToAffineSpace R (n - 1) ≫ eSpec.inv)
  let e := MvPolynomial.renameEquiv R (finCongr (Nat.succ_pred_eq_of_pos hn).symm)
  have hAlg : eSpec.inv ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin ((n - 1) + 1)) R))) := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ e.commutes r))
  rw [originBlowupToSpec_def, ← hAlg,
    ← Category.assoc (originBlowupToAffineSpace R (n - 1)),
    ← Category.assoc (wonderfulCoordModelZeroIsoOriginBlowup R hn).hom, haff]

/-- The isomorphism `wonderfulCoordModelZeroIsoOriginBlowup R hn` is a morphism over `Spec R`. -/
instance instIsOverWonderfulCoordModelZeroIsoOriginBlowupHom (R : Type u) [CommRing R] {n : ℕ}
    (hn : 0 < n) :
    (wonderfulCoordModelZeroIsoOriginBlowup R hn).hom.IsOver (Spec (.of R)) where
  comp_over := wonderfulCoordModelZeroIsoOriginBlowup_hom_toSpec R hn

private theorem isSeparated_wonderfulStage_toAffine (R : Type u) [CommRing R] (n : ℕ) :
    ∀ d : ℕ, IsSeparated (wonderfulStage R n d).toAffine
  | 0 => inferInstanceAs (IsSeparated (𝟙 (Spec (.of (MvPolynomial (Fin n) R)))))
  | d + 1 => by
    have ih := isSeparated_wonderfulStage_toAffine R n d
    rw [wonderfulStage_succ_toAffine]
    exact MorphismProperty.comp_mem @IsSeparated _ _ (CommMon.isSeparated_relativeProjToBase _) ih

/-- Unconditionally over any commutative ring `R`, `wonderfulCoordToAffine R n k` is separated. -/
@[instance]
theorem isSeparated_wonderfulCoordToAffine (R : Type u) [CommRing R] (n k : ℕ) :
    IsSeparated (wonderfulCoordToAffine R n k) :=
  isSeparated_wonderfulStage_toAffine R n (k + 1)

private theorem isProjective_wonderfulStage_toAffine (R : Type u) [CommRing R] [IsNoetherianRing R]
    (n : ℕ) : ∀ d : ℕ, IsProjective (wonderfulStage R n d).toAffine
  | 0 => inferInstanceAs (IsProjective (𝟙 (Spec (.of (MvPolynomial (Fin n) R)))))
  | d + 1 => by
    have ih := isProjective_wonderfulStage_toAffine R n d
    exact @IsProjective.comp_blowupToBase (MvPolynomial (Fin n) R) _ _
      (wonderfulStage R n d).scheme ⟨(wonderfulStage R n d).toAffine⟩ ih
      (wonderfulCenter R n d (wonderfulStage R n d))

/-- Over a Noetherian ring `R`, `wonderfulCoordToAffine R n k` is a projective morphism. -/
@[instance]
theorem isProjective_wonderfulCoordToAffine (R : Type u) [CommRing R] [IsNoetherianRing R]
    (n k : ℕ) : IsProjective (wonderfulCoordToAffine R n k) :=
  isProjective_wonderfulStage_toAffine R n (k + 1)

/-- Over any `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion (in particular `K = ℂ`), `(wonderfulCoordModel K n k).Analytification K` is Hausdorff
(`T₂`). -/
@[instance]
theorem t2Space_analytification_wonderfulCoordModel (K : Type u) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] (n k : ℕ) :
    T2Space ((wonderfulCoordModel K n k).Analytification K) := by
  have : IsSeparated (wonderfulCoordModel K n k ↘ Spec (.of K)) := by
    change IsSeparated (wonderfulCoordToAffine K n k ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))))
    infer_instance
  exact Scheme.Analytification.instT2SpaceOfIsSeparated

private theorem exists_spec_point_wonderfulStage (R : Type u) [CommRing R] (n : ℕ) :
    ∀ d : ℕ, ∃ f : Spec (.of R) ⟶ (wonderfulStage R n d).scheme,
      ∀ I : Finset (Fin n), I.Nonempty →
        ((wonderfulStage R n d).subspaceSheaf I).comap f = ⊤
  | 0 => ⟨affineAllOnesPoint R n, fun _ hI ↦ comap_affineCoordSubspaceIdealSheaf_allOnes R n hI⟩
  | d + 1 => by
    obtain ⟨f, hf⟩ := exists_spec_point_wonderfulStage R n d
    have hc : (wonderfulCenter R n d (wonderfulStage R n d)).comap f = ⊤ := by
      by_cases hd : d < n
      · rw [wonderfulCenter_of_lt R hd]
        refine comap_finset_inf_eq_top_of_forall _ _ f fun I hI ↦ hf I ?_
        have hcard := (Finset.mem_filter.mp hI).2
        exact Finset.card_pos.mp (by omega)
      · rw [wonderfulCenter_of_not_lt R hd, Scheme.IdealSheafData.comap_top]
    obtain ⟨f', -, hf'⟩ := lift_spec_avoiding_step
      (wonderfulCenter R n d (wonderfulStage R n d))
      (wonderfulStage R n d).subspaceSheaf Finset.Nonempty f hc hf
    exact ⟨f', hf'⟩

/-- Over any nontrivial commutative ring `R`, the affine wonderful model
`wonderfulCoordModel R n k` is nonempty. -/
@[instance]
theorem nonempty_wonderfulCoordModel (R : Type u) [CommRing R] [Nontrivial R] (n k : ℕ) :
    Nonempty (wonderfulCoordModel R n k) := by
  obtain ⟨f, -⟩ := exists_spec_point_wonderfulStage R n (k + 1)
  obtain ⟨q⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mpr ‹_›
  exact ⟨f q⟩

end WonderfulModel

/-! ### 3. Pure under standard Lean axioms `k = 0` homotopy equivalence -/

section ZeroHomotopyEquiv

private noncomputable def affineSpaceRingHom (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) R →+* MvPolynomial (Fin (m + 1)) R :=
  (MvPolynomial.aeval fun k ↦
    if k = i then (1 : MvPolynomial (Fin (m + 1)) R) else MvPolynomial.X k).toRingHom

private lemma isUnit_affineSpaceRingHom_X (R : Type u) [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    IsUnit (affineSpaceRingHom R m i (MvPolynomial.X i)) := by
  simp [affineSpaceRingHom]

private noncomputable def chartToCoordProjRingHom (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) :
    Away (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) (MvPolynomial.X i) →+*
      MvPolynomial (Fin (m + 1)) R :=
  Away.lift (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
    (affineSpaceRingHom R m i) (isUnit_affineSpaceRingHom_X R m i)

private lemma chartToCoordProjRingHom_mk (R : Type u) [CommRing R] (m : ℕ) (i : Fin (m + 1))
    {d : ℕ} {p : MvPolynomial (Fin (m + 1)) R}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R (d • 1)) :
    chartToCoordProjRingHom R m i
        (Away.mk _ (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) d p hp) =
      affineSpaceRingHom R m i p := by
  have hu : (isUnit_affineSpaceRingHom_X R m i).unit = 1 :=
    Units.ext (by simp [affineSpaceRingHom])
  rw [chartToCoordProjRingHom, Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one]

private lemma awayι_congr_target {R' : CommRingCat.{u}}
    {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {i : ℕ} (hi : 0 < i) (s : A) (hs : s ∈ 𝒜 i) {t : B} (ht : t ∈ ℬ i) (hst : f s = t)
    (g : CommRingCat.of (Away ℬ t) ⟶ R') :
    Spec.map g ≫ Proj.awayι ℬ t ht hi ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (Away.map f s) ≫
        eqToHom (congrArg (fun x ↦ CommRingCat.of (Away ℬ x)) hst) ≫ g) ≫
        Proj.awayι 𝒜 s hs hi := by
  subst hst
  simp only [eqToHom_refl, Category.id_comp, Spec.map_comp, Category.assoc]
  rw [Proj.awayι_comp_map f hf hi s hs]

private lemma comp_eqToHom_away_apply {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) {s : A} (hs : s ∈ 𝒜 1) {t : B} (ht : t ∈ ℬ 1) (hst : f s = t)
    {R' : CommRingCat.{u}} (g : CommRingCat.of (Away ℬ t) ⟶ R')
    {d : ℕ} {p : A} (hp : p ∈ 𝒜 (d • 1)) :
    (CommRingCat.ofHom (Away.map f s) ≫
        eqToHom (congrArg (fun x ↦ CommRingCat.of (Away ℬ x)) hst) ≫ g).hom
        (Away.mk 𝒜 hs d p hp) =
      g.hom (Away.mk ℬ ht d (f p) (Graded.map_mem f hp)) := by
  subst hst
  rw [eqToHom_refl, Category.id_comp, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom, Away.map_mk]

private lemma originBlowupChartι_comp_originBlowupToProjSpace (R : Type u) [CommRing R] (m : ℕ)
    (i : Fin (m + 1)) :
    originBlowupChartι R m i ≫ originBlowupToProjSpace R m =
      Spec.map (CommRingCat.ofHom (chartToCoordProjRingHom R m i)) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) (MvPolynomial.X i)
          (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) Nat.one_pos := by
  set A := MvPolynomial (Fin (m + 1)) R
  let S := Localization.Away (MvPolynomial.X (R := R) i)
  have ha : MvPolynomial.X (R := R) i ∈ originIdeal R m := X_mem_originIdeal R m i
  have hXdeg : originBlowupRadialHom R m (MvPolynomial.X i) = reesAlgebra.monomialDegreeOne ha :=
    originBlowupRadialHom_X R m i
  let g : CommRingCat.of (Away (reesAlgebra.grade (originIdeal R m))
      (reesAlgebra.monomialDegreeOne ha)) ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (reesAlgebra.awayEquivAffineBlowup S ha).toRingEquiv.toRingHom ≫
      CommRingCat.ofHom (originBlowupChartAlgEquiv R m i).symm.toRingEquiv.toRingHom
  have hfac : originBlowupChartι R m i ≫ originBlowupToProjSpace R m =
      Spec.map g ≫ Proj.awayι (reesAlgebra.grade (originIdeal R m))
        (reesAlgebra.monomialDegreeOne ha) (reesAlgebra.monomialDegreeOne_mem_grade ha)
        Nat.one_pos ≫ Proj.map (originBlowupRadialHom R m)
        (irrelevant_le_map_originBlowupRadialHom R m) := by
    rw [originBlowupChartι_def, affineBlowupι_def, originBlowupToProjSpace_def,
      originBlowupChartIso_hom]
    dsimp only [g, S]
    rw [Spec.map_comp, Category.assoc]
    rfl
  rw [hfac, awayι_congr_target (originBlowupRadialHom R m)
    (irrelevant_le_map_originBlowupRadialHom R m) Nat.one_pos (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i)
    (reesAlgebra.monomialDegreeOne_mem_grade ha) hXdeg g]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨d, p, hp, rfl⟩ :=
    Away.mk_surjective _ (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i) z
  rw [comp_eqToHom_away_apply (originBlowupRadialHom R m)
    (X_mem_homogeneousSubmodule_one R (Fin (m + 1)) i)
    (reesAlgebra.monomialDegreeOne_mem_grade ha) hXdeg g hp, CommRingCat.hom_ofHom,
    chartToCoordProjRingHom_mk]
  change (originBlowupChartAlgEquiv R m i).symm (reesAlgebra.awayEquivAffineBlowup S ha
      (Away.mk (reesAlgebra.grade (originIdeal R m)) (reesAlgebra.monomialDegreeOne_mem_grade ha) d
        (originBlowupRadialHom R m p) (Graded.map_mem _ hp))) = affineSpaceRingHom R m i p
  apply (originBlowupChartAlgEquiv R m i).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  have hunit : IsUnit (algebraMap A S (MvPolynomial.X i) ^ d) :=
    (IsLocalization.Away.algebraMap_isUnit (S := S) (MvPolynomial.X i)).pow d
  apply hunit.mul_left_cancel
  have hp_deg : p.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d p).mp
    (by simpa only [smul_eq_mul, mul_one] using hp)
  have hLHS : algebraMap A S (MvPolynomial.X i) ^ d *
      ((reesAlgebra.awayEquivAffineBlowup S ha
        (Away.mk (reesAlgebra.grade (originIdeal R m))
          (reesAlgebra.monomialDegreeOne_mem_grade ha) d
          (originBlowupRadialHom R m p) (Graded.map_mem _ hp))) : S) =
      algebraMap A S p := by
    rw [reesAlgebra.algebraMap_pow_mul_awayEquivAffineBlowup_mk S ha,
      coe_originBlowupRadialHom_of_isHomogeneous R m hp_deg, Polynomial.coeff_monomial_same]
  let v : Fin (m + 1) → S := fun k ↦
    if k = i then (1 : S)
    else TauCeti.Localization.divBy (MvPolynomial.X (R := R) k) (MvPolynomial.X (R := R) i)
  let φ : A →ₐ[R] S :=
    (((originIdeal R m).affineBlowup (MvPolynomial.X (R := R) i) S).val.restrictScalars R).comp
      (originBlowupChartAlgEquiv R m i).toAlgHom
  have hφ_comp : φ.comp (MvPolynomial.aeval fun k ↦
      if k = i then (1 : A) else MvPolynomial.X k) = MvPolynomial.aeval v := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    split_ifs with hki
    · subst hki; simp [φ, v]
    · rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars']
      change ((originBlowupChartAlgEquiv R m i (MvPolynomial.X k)) : S) = _
      rw [originBlowupChartAlgEquiv_apply_X_of_ne R m hki]
      simp [v, hki]
  have hv_smul : algebraMap A S (MvPolynomial.X i) • v =
      fun k ↦ algebraMap A S (MvPolynomial.X k) := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, v]
    split_ifs with hki
    · subst hki; rw [mul_one]
    · exact TauCeti.Localization.algebraMap_mul_divBy _ _
  have hRHS : algebraMap A S (MvPolynomial.X i) ^ d *
      ((originBlowupChartAlgEquiv R m i (affineSpaceRingHom R m i p)) : S) =
      algebraMap A S p := by
    change algebraMap A S (MvPolynomial.X i) ^ d *
      (φ (MvPolynomial.aeval (fun k ↦ if k = i then (1 : A) else MvPolynomial.X k) p)) = _
    have halg : MvPolynomial.aeval (fun k ↦ algebraMap A S (MvPolynomial.X k)) =
        IsScalarTower.toAlgHom R A S :=
      MvPolynomial.algHom_ext fun k ↦ MvPolynomial.aeval_X _ k
    rw [← AlgHom.comp_apply, hφ_comp, MvPolynomial.aeval_def, ← MvPolynomial.eval_map,
      ← (hp_deg.map (algebraMap R S)).eval_smul, hv_smul, MvPolynomial.eval_map,
      ← MvPolynomial.aeval_def]
    exact AlgHom.congr_fun halg p
  exact hLHS.trans hRHS.symm

private noncomputable def affineCoordsHomeomorph (m : ℕ) :
    (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ ≃ₜ (Fin (m + 1) → ℂ) where
  toFun p j := Spec.analytificationEquivAlgHom p (MvPolynomial.X j)
  invFun v := Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval v)
  left_inv p := Spec.analytificationEquivAlgHom.injective <| by
    rw [Equiv.apply_symm_apply]
    exact MvPolynomial.algHom_ext fun j ↦ MvPolynomial.aeval_X _ j
  right_inv v := funext fun j ↦ by
    change Spec.analytificationEquivAlgHom
      (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval v)) (MvPolynomial.X j) = v j
    rw [Equiv.apply_symm_apply, MvPolynomial.aeval_X]
  continuous_toFun := continuous_pi fun j ↦ (continuous_apply (MvPolynomial.X j)).comp
    (Spec.isEmbedding_analytificationEquivAlgHom
      (K := ℂ) (A := MvPolynomial (Fin (m + 1)) ℂ)).continuous
  continuous_invFun := by
    rw [(Spec.isEmbedding_analytificationEquivAlgHom
      (K := ℂ) (A := MvPolynomial (Fin (m + 1)) ℂ)).continuous_iff, continuous_pi_iff]
    intro P
    suffices h : Continuous (fun v : Fin (m + 1) → ℂ ↦ MvPolynomial.aeval v P) by
      refine h.congr fun v ↦ ?_
      exact (DFunLike.congr_fun
        (Spec.analytificationEquivAlgHom.apply_symm_apply (MvPolynomial.aeval v)) P).symm
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      exact continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact hp.mul (continuous_apply j)

@[simp]
private lemma affineCoordsHomeomorph_apply (m : ℕ)
    (p : (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ) (j : Fin (m + 1)) :
    affineCoordsHomeomorph m p j = Spec.analytificationEquivAlgHom p (MvPolynomial.X j) :=
  rfl

@[simp]
private lemma affineCoordsHomeomorph_symm_apply (m : ℕ) (v : Fin (m + 1) → ℂ) :
    (affineCoordsHomeomorph m).symm v =
      Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval v) :=
  rfl

private noncomputable def coordProjToChartAlgHom (m : ℕ) (i : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ]
      Away (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ) (MvPolynomial.X i) :=
  MvPolynomial.aeval fun k ↦
    if k = i then 0
    else Away.mk (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ)
      (X_mem_homogeneousSubmodule_one ℂ (Fin (m + 1)) i) 1 (MvPolynomial.X k)
      (by simpa using X_mem_homogeneousSubmodule_one ℂ (Fin (m + 1)) k)

private lemma coordProjToChartAlgHom_comp_chartToCoordProjRingHom (m : ℕ) (i : Fin (m + 1)) :
    (coordProjToChartAlgHom m i).toRingHom.comp (chartToCoordProjRingHom ℂ m i) =
      RingHom.id _ := by
  ext z
  obtain ⟨d, p, hp, rfl⟩ :=
    Away.mk_surjective _ (X_mem_homogeneousSubmodule_one ℂ (Fin (m + 1)) i) z
  rw [RingHom.comp_apply, RingHom.id_apply, chartToCoordProjRingHom_mk]
  set S := Localization.Away (MvPolynomial.X (R := ℂ) i)
  apply ((IsLocalization.Away.algebraMap_isUnit (R := MvPolynomial (Fin (m + 1)) ℂ) (S := S)
    (MvPolynomial.X i)).pow d).mul_left_cancel
  let y : Submonoid.powers (MvPolynomial.X (R := ℂ) i) :=
    ⟨MvPolynomial.X (R := ℂ) i ^ d, (Submonoid.mem_powers_iff _ _).mpr ⟨d, rfl⟩⟩
  have hmk : (Away.mk (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ)
      (X_mem_homogeneousSubmodule_one ℂ (Fin (m + 1)) i) d p hp).val =
      IsLocalization.mk' S p y := by
    rw [Away.val_mk, Localization.mk_eq_mk']
  have hspec : algebraMap (MvPolynomial (Fin (m + 1)) ℂ) S (MvPolynomial.X i ^ d) *
      IsLocalization.mk' S p y = algebraMap (MvPolynomial (Fin (m + 1)) ℂ) S p :=
    IsLocalization.mk'_spec' S p y
  rw [hmk, ← map_pow, hspec]
  let valS : Away (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ) (MvPolynomial.X i) →ₐ[ℂ] S :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := fun x y ↦ HomogeneousLocalization.val_mul x y
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := fun x y ↦ HomogeneousLocalization.val_add x y
      commutes' := fun c ↦ by
        rw [HomogeneousLocalization.algebraMap_eq_comp]
        change (HomogeneousLocalization.fromZeroRingHom _ _
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ 0) c)).val =
          algebraMap ℂ S c
        rw [HomogeneousLocalization.val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap,
          IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin (m + 1)) ℂ) S] }
  have hp_deg : p.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d p).mp
    (by simpa only [smul_eq_mul, mul_one] using hp)
  let w : Fin (m + 1) → S := fun k ↦
    if k = i then (1 : S)
    else IsLocalization.mk' S (MvPolynomial.X (R := ℂ) k)
      ⟨MvPolynomial.X (R := ℂ) i, Submonoid.mem_powers _⟩
  have hcomp : (valS.comp (coordProjToChartAlgHom m i)).comp
      (MvPolynomial.aeval fun k ↦ if k = i then (1 : MvPolynomial (Fin (m + 1)) ℂ)
        else MvPolynomial.X k) = MvPolynomial.aeval w := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    split_ifs with hki
    · subst hki; simp [coordProjToChartAlgHom, w]
    · simp only [w, hki, ↓reduceIte, coordProjToChartAlgHom, MvPolynomial.aeval_X, valS]
      change (Away.mk _ (X_mem_homogeneousSubmodule_one ℂ (Fin (m + 1)) i) 1 (MvPolynomial.X k)
        _).val = _
      rw [Away.val_mk, Localization.mk_eq_mk']
      congr 1
      ext
      simp
  have hw_smul : algebraMap (MvPolynomial (Fin (m + 1)) ℂ) S (MvPolynomial.X i) • w =
      fun k ↦ algebraMap (MvPolynomial (Fin (m + 1)) ℂ) S (MvPolynomial.X k) := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, w]
    split_ifs with hki
    · subst hki; rw [mul_one]
    · exact IsLocalization.mk'_spec' S (MvPolynomial.X (R := ℂ) k)
        ⟨MvPolynomial.X (R := ℂ) i, Submonoid.mem_powers _⟩
  have hvalS_eq : (coordProjToChartAlgHom m i (affineSpaceRingHom ℂ m i p)).val =
      ((valS.comp (coordProjToChartAlgHom m i)).comp
        (MvPolynomial.aeval fun k ↦ if k = i then (1 : MvPolynomial (Fin (m + 1)) ℂ)
          else MvPolynomial.X k)) p := rfl
  rw [map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hvalS_eq, hcomp,
    MvPolynomial.aeval_def, ← MvPolynomial.eval_map,
    ← (hp_deg.map (algebraMap ℂ S)).eval_smul, hw_smul, MvPolynomial.eval_map,
    ← MvPolynomial.aeval_def]
  have halg : MvPolynomial.aeval (fun k ↦ algebraMap (MvPolynomial (Fin (m + 1)) ℂ) S
      (MvPolynomial.X k)) = IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin (m + 1)) ℂ) S :=
    MvPolynomial.algHom_ext fun k ↦ MvPolynomial.aeval_X _ k
  exact AlgHom.congr_fun halg p

private noncomputable instance instIsOverOriginBlowupToAffineSpace (m : ℕ) :
    (originBlowupToAffineSpace ℂ m).IsOver (Spec (.of ℂ)) where
  comp_over := rfl

private noncomputable def originBlowupToCoordProj (m : ℕ) :
    originBlowup ℂ m ⟶ coordProjectiveSpace ℂ (Fin (m + 1)) :=
  originBlowupToProjSpace ℂ m ≫ (eqToIso (coordProjectiveSpace_def ℂ (Fin (m + 1))).symm).hom

private noncomputable instance instIsOverOriginBlowupToCoordProj (m : ℕ) :
    (originBlowupToCoordProj m).IsOver (Spec (.of ℂ)) where
  comp_over := by
    rw [originBlowupToCoordProj, Category.assoc]
    have hcomp : (eqToIso (coordProjectiveSpace_def ℂ (Fin (m + 1))).symm).hom ≫
        (coordProjectiveSpace ℂ (Fin (m + 1)) ↘ Spec (.of ℂ)) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ) := by
      rw [over_coordProjectiveSpace, coordProjectiveSpaceToSpec_def]
      rfl
    rw [hcomp, originBlowupToProjSpace_toSpecCoeff]
    rfl

private noncomputable def originBlowupIncidenceToProd (m : ℕ) :
    originBlowup ℂ m ⟶
      Limits.pullback (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ)) ↘ Spec (.of ℂ))
        (coordProjectiveSpace ℂ (Fin (m + 1)) ↘ Spec (.of ℂ)) :=
  Limits.pullback.lift (originBlowupToAffineSpace ℂ m) (originBlowupToCoordProj m)
    ((HomIsOver.comp_over (f := originBlowupToAffineSpace ℂ m) (S := Spec (.of ℂ))).trans
      (HomIsOver.comp_over (f := originBlowupToCoordProj m) (S := Spec (.of ℂ))).symm)

private lemma isClosedImmersion_originBlowupIncidenceToProd (m : ℕ) :
    IsClosedImmersion (originBlowupIncidenceToProd m) := by
  let eProj := eqToIso (coordProjectiveSpace_def ℂ (Fin (m + 1))).symm
  let eMap := Limits.pullback.map
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (m + 1)) ℂ))))
    (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ))
    (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ)) ↘ Spec (.of ℂ))
    (coordProjectiveSpace ℂ (Fin (m + 1)) ↘ Spec (.of ℂ))
    (𝟙 _) eProj.hom (𝟙 _) (by simp [specOverSpec_over])
    (by rw [over_coordProjectiveSpace, coordProjectiveSpaceToSpec_def]; rfl)
  have heq : originBlowupIncidenceToProd m = originBlowupIncidenceHom ℂ m ≫ eMap := by
    apply Limits.pullback.hom_ext
    · dsimp only [eMap]
      rw [Category.assoc, originBlowupIncidenceToProd, Limits.pullback.lift_fst,
        Limits.pullback.lift_fst, Category.comp_id, originBlowupIncidenceHom_fst]
    · dsimp only [eMap]
      rw [Category.assoc, originBlowupIncidenceToProd, Limits.pullback.lift_snd,
        Limits.pullback.lift_snd, originBlowupIncidenceHom_snd_assoc]
      rfl
  have : IsIso eMap := inferInstance
  rw [heq]
  exact IsClosedImmersion.comp (originBlowupIncidenceHom ℂ m) eMap

private noncomputable instance instIsOverOriginBlowupIncidenceToProd (m : ℕ) :
    (originBlowupIncidenceToProd m).IsOver (Spec (.of ℂ)) where
  comp_over := by
    change originBlowupIncidenceToProd m ≫ Limits.pullback.snd _ _ ≫
        (coordProjectiveSpace ℂ (Fin (m + 1)) ↘ Spec (.of ℂ)) =
      originBlowup ℂ m ↘ Spec (.of ℂ)
    rw [← Category.assoc, originBlowupIncidenceToProd, Limits.pullback.lift_snd]
    exact HomIsOver.comp_over (f := originBlowupToCoordProj m) (S := Spec (.of ℂ))

private instance instIsOverCoordAwayι (m : ℕ) (i : Fin (m + 1)) :
    (coordAwayι ℂ (Fin (m + 1)) i).IsOver (Spec (.of ℂ)) where
  comp_over := by
    rw [over_coordProjectiveSpace, coordAwayι_toSpec]
    rfl

private instance instIsOverSpecChartToCoordProj (m : ℕ) (i : Fin (m + 1)) :
    (Spec.map (CommRingCat.ofHom (chartToCoordProjRingHom ℂ m i))).IsOver (Spec (.of ℂ)) where
  comp_over := by
    change Spec.map (CommRingCat.ofHom (chartToCoordProjRingHom ℂ m i)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Away (MvPolynomial.homogeneousSubmodule
          (Fin (m + 1)) ℂ) (MvPolynomial.X i)))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (m + 1)) ℂ)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_))
    rw [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, RingHom.comp_apply,
      HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
      ← HomogeneousLocalization.algebraMap_eq, chartToCoordProjRingHom, Away.lift_algebraMap,
      SetLike.GradeZero.coe_algebraMap, affineSpaceRingHom]
    exact (MvPolynomial.aeval fun k ↦
      if k = i then (1 : MvPolynomial (Fin (m + 1)) ℂ) else MvPolynomial.X k).commutes c

private noncomputable def originBlowupIncidenceEmbed (m : ℕ) :
    (originBlowup ℂ m).Analytification ℂ →
      (Fin (m + 1) → ℂ) × (projectiveSpace ℂ m).Analytification ℂ :=
  ((affineCoordsHomeomorph m).prodCongr
      (Scheme.Iso.analytificationHomeomorph (coordProjectiveSpaceFinIsoProjectiveSpace ℂ m))) ∘
    (Scheme.Analytification.prodOverHomeomorph (K := ℂ)
      (X := Spec (.of (MvPolynomial (Fin (m + 1)) ℂ)))
      (Y := coordProjectiveSpace ℂ (Fin (m + 1)))) ∘
    (originBlowupIncidenceToProd m).analytificationMap

private lemma isClosedEmbedding_originBlowupIncidenceEmbed (m : ℕ) :
    Topology.IsClosedEmbedding (originBlowupIncidenceEmbed m) :=
  have := isClosedImmersion_originBlowupIncidenceToProd m
  ((affineCoordsHomeomorph m).prodCongr
      (Scheme.Iso.analytificationHomeomorph
        (coordProjectiveSpaceFinIsoProjectiveSpace ℂ m))).isClosedEmbedding.comp
    ((Scheme.Analytification.prodOverHomeomorph (K := ℂ)
        (X := Spec (.of (MvPolynomial (Fin (m + 1)) ℂ)))
        (Y := coordProjectiveSpace ℂ (Fin (m + 1)))).isClosedEmbedding.comp
      (originBlowupIncidenceToProd m).isClosedEmbedding_analytificationMap)

private lemma originBlowupIncidenceEmbed_fst (m : ℕ)
    (p : (originBlowup ℂ m).Analytification ℂ) :
    (originBlowupIncidenceEmbed m p).1 =
      affineCoordsHomeomorph m ((originBlowupToAffineSpace ℂ m).analytificationMap p) := by
  change affineCoordsHomeomorph m (Scheme.Analytification.prodOverHomeomorph
    ((originBlowupIncidenceToProd m).analytificationMap p)).1 = _
  rw [Scheme.Analytification.prodOverHomeomorph_apply_fst]
  congr 1
  ext1
  simp only [Scheme.Hom.analytificationMap_hom, Category.assoc, originBlowupIncidenceToProd,
    Limits.pullback.lift_fst]

private lemma originBlowupIncidenceEmbed_snd (m : ℕ)
    (p : (originBlowup ℂ m).Analytification ℂ) :
    (originBlowupIncidenceEmbed m p).2 =
      (coordProjectiveSpaceFinIsoProjectiveSpace ℂ m).hom.analytificationMap
        ((originBlowupToCoordProj m).analytificationMap p) := by
  change (Scheme.Iso.analytificationHomeomorph (coordProjectiveSpaceFinIsoProjectiveSpace ℂ m))
    (Scheme.Analytification.prodOverHomeomorph
      ((originBlowupIncidenceToProd m).analytificationMap p)).2 = _
  rw [Scheme.Analytification.prodOverHomeomorph_apply_snd,
    Scheme.Iso.analytificationHomeomorph_apply]
  congr 1
  ext1
  simp only [Scheme.Hom.analytificationMap_hom, Category.assoc, originBlowupIncidenceToProd,
    Limits.pullback.lift_snd]

private lemma analytificationMap_congr_hom {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    {f g : X ⟶ Y} [Scheme.Hom.IsOver f (Spec (.of ℂ))] [Scheme.Hom.IsOver g (Spec (.of ℂ))]
    (h : f = g) (p : X.Analytification ℂ) :
    f.analytificationMap p = g.analytificationMap p := by
  subst h
  rfl

private lemma originBlowupChartι_comp_originBlowupToCoordProj (m : ℕ) (i : Fin (m + 1)) :
    originBlowupChartι ℂ m i ≫ originBlowupToCoordProj m =
      Spec.map (CommRingCat.ofHom (chartToCoordProjRingHom ℂ m i)) ≫
        coordAwayι ℂ (Fin (m + 1)) i := by
  rw [originBlowupToCoordProj, ← Category.assoc, originBlowupChartι_comp_originBlowupToProjSpace,
    Category.assoc]
  rfl

private lemma eval_specMap_analytificationMap {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (φ : A →+* B)
    (hφ : (Spec.map (CommRingCat.ofHom φ)).IsOver (Spec (.of ℂ)))
    (v : (Spec (.of B)).Analytification ℂ) (a : A) :
    Spec.analytificationEquivAlgHom
        ((Spec.map (CommRingCat.ofHom φ)).analytificationMap v) a =
      Spec.analytificationEquivAlgHom v (φ a) := by
  rw [Spec.analytificationEquivAlgHom_apply, Scheme.Hom.evalTop_analytificationMap,
    Scheme.Analytification.evalTop_apply, Spec.analytificationEquivAlgHom_apply,
    Scheme.Analytification.evalTop_apply]
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) a
  have hnat' := congrArg (v.hom.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) hnat
  simp only [CategoryTheory.comp_apply, CommRingCat.hom_ofHom] at hnat'
  exact hnat'.symm

private lemma zero_mem_range_originBlowupIncidenceEmbed (m : ℕ)
    (q : (projectiveSpace ℂ m).Analytification ℂ) :
    ((0 : Fin (m + 1) → ℂ), q) ∈ Set.range (originBlowupIncidenceEmbed m) := by
  let q' : (coordProjectiveSpace ℂ (Fin (m + 1))).Analytification ℂ :=
    (coordProjectiveSpaceFinIsoProjectiveSpace ℂ m).inv.analytificationMap q
  have hmem : q'.toScheme ∈ (⊤ : (coordProjectiveSpace ℂ (Fin (m + 1))).Opens) := trivial
  rw [← iSup_coordBasicOpen ℂ (Fin (m + 1)), Opens.mem_iSup] at hmem
  obtain ⟨i, hi⟩ := hmem
  have haway_over : (coordAwayι ℂ (Fin (m + 1)) i).IsOver (Spec (.of ℂ)) := ⟨by
    rw [over_coordProjectiveSpace, coordAwayι_toSpec]; rfl⟩
  have hq'_range : q' ∈ Set.range ((coordAwayι ℂ (Fin (m + 1)) i).analytificationMap (K := ℂ)) := by
    rw [(coordAwayι ℂ (Fin (m + 1)) i).range_analytificationMap_of_isOpenImmersion,
      Set.mem_ofPred_eq, opensRange_coordAwayι]
    exact hi
  obtain ⟨r, hr⟩ := hq'_range
  let ψ : Spec (.of (Away (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ) (MvPolynomial.X i))) ⟶
      Spec (.of (MvPolynomial (Fin (m + 1)) ℂ)) :=
    Spec.map (CommRingCat.ofHom (coordProjToChartAlgHom m i).toRingHom)
  have hψ_over : ψ.IsOver (Spec (.of ℂ)) := ⟨by
    change Spec.map (CommRingCat.ofHom (coordProjToChartAlgHom m i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (m + 1)) ℂ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ _))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun c ↦ (coordProjToChartAlgHom m i).commutes c))⟩
  have hchart_over : (originBlowupChartι ℂ m i).IsOver (Spec (.of ℂ)) := ⟨by
    exact originBlowupChartι_toSpec ℂ m i⟩
  let p₀ : (originBlowup ℂ m).Analytification ℂ :=
    (originBlowupChartι ℂ m i).analytificationMap (ψ.analytificationMap r)
  refine ⟨p₀, Prod.ext ?_ ?_⟩
  · ext j
    dsimp only
    rw [originBlowupIncidenceEmbed_fst, affineCoordsHomeomorph_apply, Pi.zero_apply]
    have hcomp_aff : (originBlowupToAffineSpace ℂ m).analytificationMap p₀ =
        (ψ ≫ originBlowupChartι ℂ m i ≫ originBlowupToAffineSpace ℂ m).analytificationMap r := by
      ext1; simp [p₀]
    let φAff : MvPolynomial (Fin (m + 1)) ℂ →+*
        Away (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ) (MvPolynomial.X i) :=
      (coordProjToChartAlgHom m i).toRingHom.comp
        (MvPolynomial.aeval (R := ℂ) fun k ↦
          if k = i then (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℂ)
          else MvPolynomial.X i * MvPolynomial.X k).toRingHom
    have haff_eq : ψ ≫ originBlowupChartι ℂ m i ≫ originBlowupToAffineSpace ℂ m =
        Spec.map (CommRingCat.ofHom φAff) := by
      dsimp only [ψ, φAff]
      rw [originBlowupChartι_toAffineSpace, ← Spec.map_comp]
      rfl
    have haff_over : (Spec.map (CommRingCat.ofHom φAff)).IsOver (Spec (.of ℂ)) :=
      haff_eq ▸ inferInstance
    rw [hcomp_aff, analytificationMap_congr_hom haff_eq r,
      eval_specMap_analytificationMap φAff haff_over r (MvPolynomial.X j)]
    have hzero : φAff (MvPolynomial.X j) = 0 := by
      simp only [φAff, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X]
      split_ifs with hji
      · subst hji; simp [coordProjToChartAlgHom]
      · simp [coordProjToChartAlgHom]
    rw [hzero, map_zero]
  · dsimp only
    rw [originBlowupIncidenceEmbed_snd]
    have hproj : (originBlowupToCoordProj m).analytificationMap p₀ = q' := by
      have hcomp_proj : (originBlowupToCoordProj m).analytificationMap p₀ =
          (ψ ≫ originBlowupChartι ℂ m i ≫ originBlowupToCoordProj m).analytificationMap r := by
        ext1; simp [p₀]
      have hfac_proj : ψ ≫ originBlowupChartι ℂ m i ≫ originBlowupToCoordProj m =
          coordAwayι ℂ (Fin (m + 1)) i := by
        dsimp only [ψ]
        rw [originBlowupChartι_comp_originBlowupToCoordProj, ← Category.assoc,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          coordProjToChartAlgHom_comp_chartToCoordProjRingHom, CommRingCat.ofHom_id, Spec.map_id,
          Category.id_comp]
      rw [hcomp_proj, analytificationMap_congr_hom hfac_proj r]
      exact hr
    rw [hproj]
    exact Scheme.Iso.hom_analytificationMap_inv_analytificationMap
      (coordProjectiveSpaceFinIsoProjectiveSpace ℂ m) q

private lemma smul_mem_range_originBlowupIncidenceEmbed (m : ℕ) (t : ℂ)
    (p : (originBlowup ℂ m).Analytification ℂ) :
    (t • (originBlowupIncidenceEmbed m p).1, (originBlowupIncidenceEmbed m p).2) ∈
      Set.range (originBlowupIncidenceEmbed m) := by
  have hmem : p.toScheme ∈ (⊤ : (originBlowup ℂ m).Opens) := trivial
  rw [← iSup_opensRange_originBlowupChartι ℂ m, Opens.mem_iSup] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hchart_over : (originBlowupChartι ℂ m i).IsOver (Spec (.of ℂ)) := ⟨by
    exact originBlowupChartι_toSpec ℂ m i⟩
  have hp_range : p ∈ Set.range ((originBlowupChartι ℂ m i).analytificationMap (K := ℂ)) := by
    rw [(originBlowupChartι ℂ m i).range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq]
    exact hi
  obtain ⟨u, rfl⟩ := hp_range
  let w : Fin (m + 1) → ℂ := affineCoordsHomeomorph m u
  let w' : Fin (m + 1) → ℂ := fun k ↦ if k = i then t * w i else w k
  let u' : (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ :=
    (affineCoordsHomeomorph m).symm w'
  let p' : (originBlowup ℂ m).Analytification ℂ :=
    (originBlowupChartι ℂ m i).analytificationMap u'
  refine ⟨p', Prod.ext ?_ ?_⟩
  · ext j
    dsimp only
    rw [originBlowupIncidenceEmbed_fst, originBlowupIncidenceEmbed_fst, Pi.smul_apply, smul_eq_mul,
      affineCoordsHomeomorph_apply, affineCoordsHomeomorph_apply]
    have hcomp_aff (v : (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ) :
        (originBlowupToAffineSpace ℂ m).analytificationMap
          ((originBlowupChartι ℂ m i).analytificationMap v) =
        (originBlowupChartι ℂ m i ≫ originBlowupToAffineSpace ℂ m).analytificationMap v := by
      ext1; simp
    have hev (v : (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ) :
        Spec.analytificationEquivAlgHom
          ((originBlowupToAffineSpace ℂ m).analytificationMap
            ((originBlowupChartι ℂ m i).analytificationMap v))
          (MvPolynomial.X j) =
        if j = i then affineCoordsHomeomorph m v i
        else affineCoordsHomeomorph m v i * affineCoordsHomeomorph m v j := by
      let φSubst : MvPolynomial (Fin (m + 1)) ℂ →+* MvPolynomial (Fin (m + 1)) ℂ :=
        (MvPolynomial.aeval (R := ℂ) fun k ↦
          if k = i then (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℂ)
          else MvPolynomial.X i * MvPolynomial.X k).toRingHom
      rw [hcomp_aff v, analytificationMap_congr_hom (originBlowupChartι_toAffineSpace ℂ m i) v,
        eval_specMap_analytificationMap φSubst inferInstance v (MvPolynomial.X j)]
      simp only [φSubst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      split_ifs <;> simp [affineCoordsHomeomorph_apply]
    rw [hev u', hev u]
    have hw'_i : affineCoordsHomeomorph m u' i = t * w i := by simp [u', w']
    have hw'_j (hji : j ≠ i) : affineCoordsHomeomorph m u' j = w j := by simp [u', w', hji]
    split_ifs with hji
    · rw [hw'_i]
    · rw [hw'_i, hw'_j hji, mul_assoc]
  · dsimp only
    rw [originBlowupIncidenceEmbed_snd, originBlowupIncidenceEmbed_snd]
    congr 1
    have hcomp_proj (v : (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ) :
        (originBlowupToCoordProj m).analytificationMap
          ((originBlowupChartι ℂ m i).analytificationMap v) =
        (originBlowupChartι ℂ m i ≫ originBlowupToCoordProj m).analytificationMap v := by
      ext1; simp
    have hfac_proj : originBlowupChartι ℂ m i ≫ originBlowupToCoordProj m =
        Spec.map (CommRingCat.ofHom (chartToCoordProjRingHom ℂ m i)) ≫
          coordAwayι ℂ (Fin (m + 1)) i :=
      originBlowupChartι_comp_originBlowupToCoordProj m i
    rw [hcomp_proj u', hcomp_proj u, analytificationMap_congr_hom hfac_proj u',
      analytificationMap_congr_hom hfac_proj u]
    have hspec :
        (Spec.map (CommRingCat.ofHom (chartToCoordProjRingHom ℂ m i))).analytificationMap u' =
          (Spec.map (CommRingCat.ofHom (chartToCoordProjRingHom ℂ m i))).analytificationMap u := by
      apply Spec.analytificationEquivAlgHom.injective
      ext z
      obtain ⟨d, a, ha, rfl⟩ :=
        Away.mk_surjective _ (X_mem_homogeneousSubmodule_one ℂ (Fin (m + 1)) i) z
      have heval (v : (Spec (.of (MvPolynomial (Fin (m + 1)) ℂ))).Analytification ℂ) :
          Spec.analytificationEquivAlgHom
            ((Spec.map (CommRingCat.ofHom (chartToCoordProjRingHom ℂ m i))).analytificationMap v)
            (Away.mk _ (X_mem_homogeneousSubmodule_one ℂ (Fin (m + 1)) i) d a ha) =
          MvPolynomial.aeval (affineCoordsHomeomorph m v) (affineSpaceRingHom ℂ m i a) := by
        rw [eval_specMap_analytificationMap _ inferInstance v _, chartToCoordProjRingHom_mk]
        exact DFunLike.congr_fun (MvPolynomial.algHom_ext fun k ↦ by simp)
          (affineSpaceRingHom ℂ m i a)
      rw [heval u', heval u]
      have haeval_eq : (MvPolynomial.aeval (affineCoordsHomeomorph m u')).comp
          (MvPolynomial.aeval fun k ↦ if k = i then (1 : MvPolynomial (Fin (m + 1)) ℂ)
            else MvPolynomial.X k) =
          (MvPolynomial.aeval (affineCoordsHomeomorph m u)).comp
            (MvPolynomial.aeval fun k ↦ if k = i then (1 : MvPolynomial (Fin (m + 1)) ℂ)
              else MvPolynomial.X k) := by
        refine MvPolynomial.algHom_ext fun k ↦ ?_
        rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
        split_ifs with hki
        · simp
        · simp [u', w', w, hki]
      exact DFunLike.congr_fun haeval_eq a
    change (coordAwayι ℂ (Fin (m + 1)) i).analytificationMap
        ((Spec.map (CommRingCat.ofHom (chartToCoordProjRingHom ℂ m i))).analytificationMap u') =
      (coordAwayι ℂ (Fin (m + 1)) i).analytificationMap
        ((Spec.map (CommRingCat.ofHom (chartToCoordProjRingHom ℂ m i))).analytificationMap u)
    rw [hspec]

/-- Pure under standard Lean axioms `k = 0` homotopy equivalence between the complex
  analytifications of
`originBlowup ℂ m` and `projectiveSpace ℂ m`, constructed via the global incidence closed embedding
`originBlowupIncidenceHom ℂ m` and radial scaling on the affine coordinates. -/
@[no_expose]
noncomputable def originBlowupAnalytificationHomotopyEquiv (m : ℕ) :
    ContinuousMap.HomotopyEquiv
      ((originBlowup ℂ m).Analytification ℂ)
      ((projectiveSpace ℂ m).Analytification ℂ) :=
  let hemb : Topology.IsEmbedding (originBlowupIncidenceEmbed m) :=
    (isClosedEmbedding_originBlowupIncidenceEmbed m).toIsEmbedding
  let toProj : C((originBlowup ℂ m).Analytification ℂ, (projectiveSpace ℂ m).Analytification ℂ) :=
    (originBlowupToCoordProj m ≫
      (coordProjectiveSpaceFinIsoProjectiveSpace ℂ m).hom).analytificationContinuousMap
  let secFun : (projectiveSpace ℂ m).Analytification ℂ → (originBlowup ℂ m).Analytification ℂ :=
    fun q ↦ hemb.toHomeomorph.symm
      ⟨((0 : Fin (m + 1) → ℂ), q), zero_mem_range_originBlowupIncidenceEmbed m q⟩
  let sec : C((projectiveSpace ℂ m).Analytification ℂ, (originBlowup ℂ m).Analytification ℂ) :=
    ⟨secFun, hemb.toHomeomorph.symm.continuous.comp
      ((continuous_const.prodMk continuous_id).subtype_mk _)⟩
  let HFun : unitInterval × (originBlowup ℂ m).Analytification ℂ →
      (originBlowup ℂ m).Analytification ℂ :=
    fun tp ↦ hemb.toHomeomorph.symm
      ⟨(((tp.1 : ℝ) : ℂ) • (originBlowupIncidenceEmbed m tp.2).1,
          (originBlowupIncidenceEmbed m tp.2).2),
        smul_mem_range_originBlowupIncidenceEmbed m ((tp.1 : ℝ) : ℂ) tp.2⟩
  have hHCont : Continuous HFun :=
    hemb.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (Continuous.prodMk
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_fst.comp ((isClosedEmbedding_originBlowupIncidenceEmbed m).continuous.comp
          continuous_snd)))
      (continuous_snd.comp ((isClosedEmbedding_originBlowupIncidenceEmbed m).continuous.comp
        continuous_snd))) _)
  let H : ContinuousMap.Homotopy (sec.comp toProj) (ContinuousMap.id _) :=
    { toContinuousMap := ⟨HFun, hHCont⟩
      map_zero_left := fun p ↦ hemb.injective <| by
        have h1 : originBlowupIncidenceEmbed m (HFun (0, p)) =
            ((0 : Fin (m + 1) → ℂ), (originBlowupIncidenceEmbed m p).2) := by
          dsimp only [HFun]
          have hs := congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply
            ⟨((((0 : unitInterval) : ℝ) : ℂ) • (originBlowupIncidenceEmbed m p).1,
              (originBlowupIncidenceEmbed m p).2),
              smul_mem_range_originBlowupIncidenceEmbed m _ p⟩)
          have hz : (((0 : unitInterval) : ℝ) : ℂ) • (originBlowupIncidenceEmbed m p).1 = 0 := by
            simp
          change originBlowupIncidenceEmbed m (hemb.toHomeomorph.symm _) = _ at hs
          rw [hs]; exact Prod.ext hz rfl
        have h2 : originBlowupIncidenceEmbed m ((sec.comp toProj) p) =
            ((0 : Fin (m + 1) → ℂ), (originBlowupIncidenceEmbed m p).2) := by
          have htoProj : toProj p = (originBlowupIncidenceEmbed m p).2 := by
            rw [originBlowupIncidenceEmbed_snd]; rfl
          dsimp only [ContinuousMap.comp_apply, sec, ContinuousMap.coe_mk, secFun]
          have hs := congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply
            ⟨((0 : Fin (m + 1) → ℂ), toProj p), zero_mem_range_originBlowupIncidenceEmbed m _⟩)
          change originBlowupIncidenceEmbed m (hemb.toHomeomorph.symm _) = _ at hs
          rw [hs, htoProj]
        exact h1.trans h2.symm
      map_one_left := fun p ↦ hemb.injective <| by
        dsimp only [HFun, ContinuousMap.id_apply]
        have hs := congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply
          ⟨((((1 : unitInterval) : ℝ) : ℂ) • (originBlowupIncidenceEmbed m p).1,
            (originBlowupIncidenceEmbed m p).2),
            smul_mem_range_originBlowupIncidenceEmbed m _ p⟩)
        have hone : (((1 : unitInterval) : ℝ) : ℂ) • (originBlowupIncidenceEmbed m p).1 =
            (originBlowupIncidenceEmbed m p).1 := by
          simp
        change originBlowupIncidenceEmbed m (hemb.toHomeomorph.symm _) = _ at hs
        rw [hs]; exact Prod.ext hone rfl }
  { toFun := toProj
    invFun := sec
    left_inv := ⟨H⟩
    right_inv := by
      have hcomp : toProj.comp sec = ContinuousMap.id _ := by
        ext1 q
        dsimp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
        have htoProj : toProj (sec q) = (originBlowupIncidenceEmbed m (sec q)).2 := by
          rw [originBlowupIncidenceEmbed_snd]; rfl
        rw [htoProj]
        dsimp only [sec, secFun]
        have hs := congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply
          ⟨((0 : Fin (m + 1) → ℂ), q), zero_mem_range_originBlowupIncidenceEmbed m q⟩)
        change originBlowupIncidenceEmbed m (hemb.toHomeomorph.symm _) = _ at hs
        exact congrArg Prod.snd hs
      rw [hcomp] }

/-- For `0 < n`, the complex analytification of `wonderfulCoordModel ℂ n 0` is homotopy equivalent
to the complex analytification of `permutohedralBlowup ℂ n 0` (`ℙ^{n-1}(ℂ)`). -/
theorem wonderfulCoordModel_zero_homotopyEquiv_permutohedralBlowup {n : ℕ} (hn : 0 < n) :
    Nonempty (ContinuousMap.HomotopyEquiv
      ((wonderfulCoordModel ℂ n 0).Analytification ℂ)
      ((permutohedralBlowup ℂ n 0).Analytification ℂ)) :=
  ⟨((Scheme.Iso.analytificationHomeomorph
      (wonderfulCoordModelZeroIsoOriginBlowup ℂ hn)).toHomotopyEquiv.trans
    (originBlowupAnalytificationHomotopyEquiv (n - 1))).trans
    (Scheme.Iso.analytificationHomeomorph (permutohedralBlowupZeroIso ℂ n)).symm.toHomotopyEquiv⟩

end ZeroHomotopyEquiv

end AlgebraicGeometry
