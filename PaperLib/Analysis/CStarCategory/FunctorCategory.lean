module

public import PaperLib.Analysis.CStarCategory.Ideal

/-!
# Functor $C^*$-Categories and Bounded Natural Transformations

This module constructs the functor $C^*$-category `A.functorCategory B`
($\mathcal{B}^{\mathcal{A}}$) attached to any two (possibly non-unital) universe-polymorphic complex
$C^*$-categories `A` and `B`, whose objects are $C^*$-functors `F : CStarFunctor A B` and whose
morphisms are uniformly norm-bounded natural transformations `BoundedNatTrans F G` equipped with the
supremum norm `‖η‖ = ⨆ x : A.Obj, ‖η.app x‖`, vertical composition, and objectwise involution.

When `B` has identity morphisms, `A.functorCategory B` inherits identity morphisms objectwise. We
characterize star projections, isometries, unitaries, and invertible morphisms in
`A.functorCategory B`, assemble bounded natural transformations from natural families of unitaries
(`BoundedNatTrans.ofUnitaryFamily`), show that $C^*$-functors participating in mutually inverse
natural isomorphisms between unital $C^*$-categories are automatically faithful and unital, and
prove via polar modification inside `A.functorCategory A` and `B.functorCategory B` that two unital
$C^*$-categories `A` and `B` are unitarily equivalent (equivalently, $C^*$-equivalent) if and only
if there exist (automatically unital) $C^*$-functors `F : A → B` and `G : B → A` with
`G.comp F ≅ CStarFunctor.id A` in `A.functorCategory A` and `F.comp G ≅ CStarFunctor.id B` in
`B.functorCategory B`.

## Main declarations

* `BoundedNatTrans`, `BoundedNatTrans.norm_def`, `BoundedNatTrans.norm_app_le`,
  `BoundedNatTrans.norm_le_iff`, `BoundedNatTrans.comp`, `BoundedNatTrans.starHom`,
  `BoundedNatTrans.id`, `BoundedNatTrans.norm_starHom`, `BoundedNatTrans.norm_starHom_comp_self`
* `CStarCategory.functorBanachStarCategory`, `CStarCategory.functorCategory`,
  `CStarCategory.instHasIdentitiesFunctorCategory`, `CStarCategory.functorCategory_isUnital`
* `BoundedNatTrans.isStarProjection_iff`, `BoundedNatTrans.isIsometry_iff`,
  `BoundedNatTrans.isUnitary_iff`, `BoundedNatTrans.ofUnitaryFamily`,
  `BoundedNatTrans.unitaryIsoOfFamily`, `BoundedNatTrans.isIso_iff`,
  `BoundedNatTrans.isIso_iff_of_finite`
* `CStarCategory.UnitaryEquivalence.unitFunctorUnitaryIso`,
  `CStarCategory.UnitaryEquivalence.counitFunctorUnitaryIso`,
  `CStarFunctor.isFaithful_of_natIso`, `CStarFunctor.isFaithful_and_isUnitalFunctor_of_natIso`,
  `CStarCategory.UnitaryEquivalence.ofFunctorCategoryIso`, `CStarEquivalence.ofFunctorCategoryIso`,
  `CStarCategory.nonempty_unitaryEquivalence_iff_functorCategory_isIso`,
  `CStarCategory.nonempty_cstarEquivalence_iff_functorCategory_isIso`,
  `CStarCategory.nonempty_unitaryEquivalence_iff_exists_natIso`
* `CStarCategory.evalZeroAtInftyFunctor`,
  `CStarCategory.nontrivial_functorCategory_zeroAtInfty_complex`,
  `CStarCategory.isUnitary_and_not_isUnitary_functorCategory_witness`,
  `CStarCategory.not_nonempty_unitaryEquivalence_functorCategory_complex`
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂

/-! ### Norm bounds for identities, isometries, and unitaries -/

namespace CStarCategory

section NormBounds

variable {B : CStarCategory.{u, v}} [B.HasIdentities]

/-- Every identity morphism in a unital $C^*$-category has norm at most `1`. -/
theorem norm_idObj_le_one (y : B.Obj) : ‖B.idObj y‖ ≤ 1 := by
  have hsq : ‖B.idObj y‖ = ‖B.idObj y‖ ^ 2 := by simpa using B.norm_star_comp_self (B.idObj y)
  nlinarith [norm_nonneg (B.idObj y)]

/-- Every isometry in a unital $C^*$-category has norm at most `1`. -/
theorem IsIsometry.norm_le_one {y z : B.Obj} {u : B.Hom y z} (hu : B.IsIsometry u) : ‖u‖ ≤ 1 := by
  have hsq : ‖u‖ ^ 2 ≤ 1 := by
    rw [← B.norm_star_comp_self u, (B.isIsometry_iff u).mp hu]
    exact B.norm_idObj_le_one y
  nlinarith [norm_nonneg u]

/-- Every unitary morphism in a unital $C^*$-category has norm at most `1`. -/
theorem IsUnitary.norm_le_one {y z : B.Obj} {u : B.Hom y z} (hu : B.IsUnitary u) : ‖u‖ ≤ 1 :=
  IsIsometry.norm_le_one ((B.isIsometry_iff u).mpr ((B.isUnitary_iff u).mp hu).1)

end NormBounds

end CStarCategory

/-! ### Uniformly norm-bounded natural transformations -/

/-- A uniformly norm-bounded natural transformation between $C^*$-functors `F, G : A → B`. -/
@[ext]
structure BoundedNatTrans {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
    (F G : CStarFunctor A B) : Type (max u₁ v₂) where
  /-- Component morphism at `x : A.Obj`. -/
  app : ∀ x : A.Obj, B.Hom (F.obj x) (G.obj x)
  /-- Naturality square `η_y ∘ F(a) = G(a) ∘ η_x` for every morphism `a : A.Hom x y`. -/
  naturality : ∀ {x y : A.Obj} (a : A.Hom x y), B.comp (app y) (F.map a) = B.comp (G.map a) (app x)
  /-- Uniform norm bound across all objects of `A`. -/
  bdd : ∃ C : ℝ, ∀ x : A.Obj, ‖app x‖ ≤ C

namespace BoundedNatTrans

section NormedStructure

open Filter Topology

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}} {F G : CStarFunctor A B}

/-- The family of component norms `x ↦ ‖η.app x‖` is bounded above in `ℝ`. -/
theorem bddAbove_range_norm_app (η : BoundedNatTrans F G) :
    BddAbove (Set.range fun x : A.Obj ↦ ‖η.app x‖) :=
  let ⟨C, hC⟩ := η.bdd; ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

/-- Nonnegativity of `⨆ x : A.Obj, f x` for a bounded-above nonnegative family, unconditionally on
whether `A.Obj` is empty. -/
lemma iSup_nonneg_of_bddAbove {f : A.Obj → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf_bdd : BddAbove (Set.range f)) : 0 ≤ ⨆ x : A.Obj, f x := by
  rcases isEmpty_or_nonempty A.Obj with hE | ⟨⟨x₀⟩⟩
  · rw [@Real.iSup_of_isEmpty A.Obj hE]
  · exact (hf0 x₀).trans (le_ciSup hf_bdd x₀)

/-- Upper-bound characterization of `⨆ x : A.Obj, f x` for `0 ≤ C`, unconditionally on whether
`A.Obj` is empty. -/
lemma iSup_le_iff_of_bddAbove {f : A.Obj → ℝ} (hf_bdd : BddAbove (Set.range f)) {C : ℝ}
    (hC : 0 ≤ C) : (⨆ x : A.Obj, f x) ≤ C ↔ ∀ x : A.Obj, f x ≤ C := by
  refine ⟨fun h x ↦ (le_ciSup hf_bdd x).trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty A.Obj with hE | hNE
  · rw [@Real.iSup_of_isEmpty A.Obj hE]; exact hC
  · exact @ciSup_le ℝ A.Obj _ hNE f C h

/-- The family of component distances `x ↦ ‖η.app x - θ.app x‖` is bounded above in `ℝ`. -/
lemma bddAbove_range_dist_app (η θ : BoundedNatTrans F G) :
    BddAbove (Set.range fun x : A.Obj ↦ ‖η.app x - θ.app x‖) := by
  obtain ⟨C₁, hC₁⟩ := η.bdd; obtain ⟨C₂, hC₂⟩ := θ.bdd
  exact ⟨C₁ + C₂, by rintro _ ⟨x, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩

/-- Normed additive commutative group structure on `BoundedNatTrans F G` with the supremum norm
`‖η‖ = ⨆ x : A.Obj, ‖η.app x‖`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedNatTrans F G) :=
  let z0 : BoundedNatTrans F G := ⟨fun _ ↦ 0, fun _ ↦ by simp, ⟨0, fun _ ↦ by simp⟩⟩
  let add0 : BoundedNatTrans F G → BoundedNatTrans F G → BoundedNatTrans F G := fun η θ ↦
    ⟨fun x ↦ η.app x + θ.app x,
      fun a ↦ by simp [B.add_comp, B.comp_add, η.naturality a, θ.naturality a], by
      obtain ⟨C₁, hC₁⟩ := η.bdd; obtain ⟨C₂, hC₂⟩ := θ.bdd
      exact ⟨C₁ + C₂, fun x ↦ (norm_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩⟩
  let neg0 : BoundedNatTrans F G → BoundedNatTrans F G := fun η ↦
    ⟨fun x ↦ -η.app x, fun a ↦ by simp [B.neg_comp, B.comp_neg, η.naturality a], by
      obtain ⟨C, hC⟩ := η.bdd; exact ⟨C, fun x ↦ by simpa using hC x⟩⟩
  let sub0 : BoundedNatTrans F G → BoundedNatTrans F G → BoundedNatTrans F G := fun η θ ↦
    ⟨fun x ↦ η.app x - θ.app x,
      fun a ↦ by simp [B.sub_comp, B.comp_sub, η.naturality a, θ.naturality a], by
      obtain ⟨C₁, hC₁⟩ := η.bdd; obtain ⟨C₂, hC₂⟩ := θ.bdd
      exact ⟨C₁ + C₂, fun x ↦ (norm_sub_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩⟩
  { zero := z0, add := add0, neg := neg0, sub := sub0
    nsmul := @nsmulRec _ ⟨z0⟩ ⟨add0⟩
    zsmul := @zsmulRec _ ⟨z0⟩ ⟨add0⟩ ⟨neg0⟩ (@nsmulRec _ ⟨z0⟩ ⟨add0⟩)
    add_assoc := fun a b c ↦ BoundedNatTrans.ext <| funext fun x ↦ add_assoc (a.app x) _ _
    zero_add := fun a ↦ BoundedNatTrans.ext <| funext fun x ↦ zero_add (a.app x)
    add_zero := fun a ↦ BoundedNatTrans.ext <| funext fun x ↦ add_zero (a.app x)
    sub_eq_add_neg := fun a b ↦ BoundedNatTrans.ext <| funext fun x ↦ sub_eq_add_neg (a.app x) _
    neg_add_cancel := fun a ↦ BoundedNatTrans.ext <| funext fun x ↦ neg_add_cancel (a.app x)
    add_comm := fun a b ↦ BoundedNatTrans.ext <| funext fun x ↦ add_comm (a.app x) (b.app x)
    norm := fun η ↦ ⨆ x : A.Obj, ‖η.app x‖
    dist := fun η θ ↦ ⨆ x : A.Obj, ‖η.app x - θ.app x‖
    dist_self := fun η ↦ by
      have hb := bddAbove_range_dist_app η η
      exact le_antisymm ((iSup_le_iff_of_bddAbove hb le_rfl).mpr fun _ ↦ by simp)
        (iSup_nonneg_of_bddAbove (fun _ ↦ norm_nonneg _) hb)
    dist_comm := fun η θ ↦ by simp only [norm_sub_rev]
    dist_triangle := fun η θ ζ ↦ by
      have hb₁ := bddAbove_range_dist_app η θ; have hb₂ := bddAbove_range_dist_app θ ζ
      have hd0 : 0 ≤ (⨆ x : A.Obj, ‖η.app x - θ.app x‖) + ⨆ x : A.Obj, ‖θ.app x - ζ.app x‖ :=
        add_nonneg (iSup_nonneg_of_bddAbove (fun _ ↦ norm_nonneg _) hb₁)
          (iSup_nonneg_of_bddAbove (fun _ ↦ norm_nonneg _) hb₂)
      exact (iSup_le_iff_of_bddAbove (bddAbove_range_dist_app η ζ) hd0).mpr fun x ↦
        (norm_sub_le_norm_sub_add_norm_sub (η.app x) (θ.app x) (ζ.app x)).trans
          (add_le_add (le_ciSup hb₁ x) (le_ciSup hb₂ x))
    eq_of_dist_eq_zero := fun {η θ} h ↦ BoundedNatTrans.ext <| funext fun x ↦
      sub_eq_zero.mp <| norm_eq_zero.mp <|
        le_antisymm ((le_ciSup (bddAbove_range_dist_app η θ) x).trans_eq h) (norm_nonneg _)
    dist_eq := fun η θ ↦ by
      congr 1; funext x
      change ‖η.app x - θ.app x‖ = ‖-η.app x + θ.app x‖
      rw [← sub_eq_neg_add, norm_sub_rev] }

@[simp, grind =] lemma zero_app (x : A.Obj) : (0 : BoundedNatTrans F G).app x = 0 := rfl

@[simp, grind =] lemma add_app (η θ : BoundedNatTrans F G) (x : A.Obj) :
    (η + θ).app x = η.app x + θ.app x := rfl

@[simp, grind =] lemma neg_app (η : BoundedNatTrans F G) (x : A.Obj) : (-η).app x = -η.app x := rfl

@[simp, grind =] lemma sub_app (η θ : BoundedNatTrans F G) (x : A.Obj) :
    (η - θ).app x = η.app x - θ.app x := rfl

/-- Definitional formula `‖η‖ = ⨆ x : A.Obj, ‖η.app x‖` for the supremum norm. -/
lemma norm_def (η : BoundedNatTrans F G) : ‖η‖ = ⨆ x : A.Obj, ‖η.app x‖ := rfl

/-- Every component norm `‖η.app x‖` is bounded by `‖η‖`, unconditionally on `A.Obj`. -/
theorem norm_app_le (η : BoundedNatTrans F G) (x : A.Obj) : ‖η.app x‖ ≤ ‖η‖ :=
  le_ciSup (bddAbove_range_norm_app η) x

/-- Upper-bound characterization of the supremum norm on `BoundedNatTrans F G` for `0 ≤ C`. -/
theorem norm_le_iff {η : BoundedNatTrans F G} {C : ℝ} (hC : 0 ≤ C) :
    ‖η‖ ≤ C ↔ ∀ x : A.Obj, ‖η.app x‖ ≤ C :=
  iSup_le_iff_of_bddAbove (bddAbove_range_norm_app η) hC

/-- Complex normed vector space structure on `BoundedNatTrans F G`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (BoundedNatTrans F G) where
  smul c η :=
    ⟨fun x ↦ c • η.app x, fun a ↦ by simp [B.smul_comp, B.comp_smul, η.naturality a], by
      obtain ⟨C, hC⟩ := η.bdd
      exact ⟨‖c‖ * C, fun x ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)⟩⟩
  one_smul η := BoundedNatTrans.ext <| funext fun x ↦ one_smul ℂ (η.app x)
  mul_smul c d η := BoundedNatTrans.ext <| funext fun x ↦ mul_smul c d (η.app x)
  smul_zero c := BoundedNatTrans.ext <| funext fun _ ↦ smul_zero c
  smul_add c η θ := BoundedNatTrans.ext <| funext fun x ↦ smul_add c (η.app x) (θ.app x)
  add_smul c d η := BoundedNatTrans.ext <| funext fun x ↦ add_smul c d (η.app x)
  zero_smul η := BoundedNatTrans.ext <| funext fun x ↦ zero_smul ℂ (η.app x)
  norm_smul_le c η :=
    (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg η))).mpr fun x ↦ by
      change ‖c • η.app x‖ ≤ ‖c‖ * ‖η‖
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_app_le η x) (norm_nonneg c)

@[simp, grind =] lemma smul_app (c : ℂ) (η : BoundedNatTrans F G) (x : A.Obj) :
    (c • η).app x = c • η.app x := rfl

/-- Completeness of `BoundedNatTrans F G` under the supremum norm. -/
noncomputable instance instCompleteSpace : CompleteSpace (BoundedNatTrans F G) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hu_x : ∀ x : A.Obj, CauchySeq (fun n ↦ (u n).app x) := fun x ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      exact (norm_app_le (u m - u n) x).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  let l : ∀ x : A.Obj, B.Hom (F.obj x) (G.obj x) :=
    fun x ↦ Classical.choose (cauchySeq_tendsto_of_complete (hu_x x))
  have hl : ∀ x : A.Obj, Tendsto (fun n ↦ (u n).app x) atTop (𝓝 (l x)) :=
    fun x ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (hu_x x))
  have h_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x : A.Obj, ‖(u n).app x - l x‖ ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn x ↦ ?_⟩
    have ht : Tendsto (fun m ↦ ‖(u n).app x - (u m).app x‖) atTop (𝓝 ‖(u n).app x - l x‖) :=
      ((continuous_const.sub continuous_id).norm.tendsto (l x)).comp (hl x)
    exact le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun m hm ↦
      ((norm_app_le (u n - u m) x).trans
        (by simpa [dist_eq_norm] using (hN n hn m hm).le)).trans (half_le_self hε.le)⟩)
  obtain ⟨N₀, hN₀⟩ := h_unif 1 zero_lt_one
  let η : BoundedNatTrans F G :=
    { app := l
      naturality := fun {x y} a ↦ by
        have h_lhs := (((B.compCLM (x := F.obj x) (y := F.obj y) (z := G.obj y)).flip
          (F.map a)).continuous.tendsto (l y)).comp (hl y)
        have h_rhs := ((B.compCLM (x := F.obj x) (G.map a)).continuous.tendsto (l x)).comp (hl x)
        exact tendsto_nhds_unique (h_lhs.congr fun n ↦ (u n).naturality a) h_rhs
      bdd := ⟨1 + ‖u N₀‖, fun x ↦ by
        calc ‖l x‖ = ‖(l x - (u N₀).app x) + (u N₀).app x‖ := by abel_nf
          _ ≤ ‖l x - (u N₀).app x‖ + ‖(u N₀).app x‖ := norm_add_le _ _
          _ = ‖(u N₀).app x - l x‖ + ‖(u N₀).app x‖ := by rw [norm_sub_rev]
          _ ≤ 1 + ‖u N₀‖ := add_le_add (hN₀ N₀ le_rfl x) (norm_app_le (u N₀) x)⟩ }
  refine ⟨η, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := h_unif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact ((norm_le_iff (half_pos hε).le).mpr fun x ↦ hN n hn x).trans_lt (half_lt_self hε)

end NormedStructure

section Operations

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}

/-- Vertical composition of bounded natural transformations. -/
def comp {F G H : CStarFunctor A B} (η : BoundedNatTrans G H) (θ : BoundedNatTrans F G) :
    BoundedNatTrans F H where
  app x := B.comp (η.app x) (θ.app x)
  naturality a := by rw [B.comp_assoc, θ.naturality a, ← B.comp_assoc, η.naturality a, B.comp_assoc]
  bdd := ⟨‖η‖ * ‖θ‖, fun x ↦ (B.norm_comp_le _ _).trans
    (mul_le_mul (norm_app_le η x) (norm_app_le θ x) (norm_nonneg _) (norm_nonneg _))⟩

@[simp, grind =] lemma comp_app {F G H : CStarFunctor A B} (η : BoundedNatTrans G H)
    (θ : BoundedNatTrans F G) (x : A.Obj) : (η.comp θ).app x = B.comp (η.app x) (θ.app x) := rfl

/-- Associativity of vertical composition of bounded natural transformations. -/
lemma comp_assoc {F G H K : CStarFunctor A B} (ζ : BoundedNatTrans H K)
    (η : BoundedNatTrans G H) (θ : BoundedNatTrans F G) : (ζ.comp η).comp θ = ζ.comp (η.comp θ) :=
  BoundedNatTrans.ext <| funext fun _ ↦ B.comp_assoc _ _ _

@[simp, grind =] lemma comp_zero {F G H : CStarFunctor A B} (η : BoundedNatTrans G H) :
    η.comp (0 : BoundedNatTrans F G) = 0 := BoundedNatTrans.ext <| funext fun _ ↦ B.comp_zero _

@[simp, grind =] lemma zero_comp {F G H : CStarFunctor A B} (θ : BoundedNatTrans F G) :
    (0 : BoundedNatTrans G H).comp θ = 0 := BoundedNatTrans.ext <| funext fun _ ↦ B.zero_comp _

/-- Submultiplicativity of the supremum norm under vertical composition. -/
theorem norm_comp_le {F G H : CStarFunctor A B} (η : BoundedNatTrans G H)
    (θ : BoundedNatTrans F G) : ‖η.comp θ‖ ≤ ‖η‖ * ‖θ‖ :=
  (norm_le_iff (by positivity)).mpr fun x ↦ (B.norm_comp_le _ _).trans
    (mul_le_mul (norm_app_le η x) (norm_app_le θ x) (norm_nonneg _) (norm_nonneg _))

/-- Objectwise involution `(η^*)_x = (η_x)^*` on bounded natural transformations. -/
def starHom {F G : CStarFunctor A B} (η : BoundedNatTrans F G) : BoundedNatTrans G F where
  app x := B.starHom (η.app x)
  naturality a := by
    simpa [B.starHom_comp, F.map_starHom, G.map_starHom] using
      (congrArg B.starHom (η.naturality (A.starHom a))).symm
  bdd := ⟨‖η‖, fun x ↦ by rw [B.norm_starHom]; exact norm_app_le η x⟩

@[simp, grind =] lemma starHom_app {F G : CStarFunctor A B} (η : BoundedNatTrans F G)
    (x : A.Obj) : η.starHom.app x = B.starHom (η.app x) := rfl

@[simp, grind =] lemma starHom_involutive {F G : CStarFunctor A B} (η : BoundedNatTrans F G) :
    η.starHom.starHom = η := BoundedNatTrans.ext <| funext fun _ ↦ B.starHom_involutive _

@[simp, grind =] lemma starHom_zero {F G : CStarFunctor A B} :
    (0 : BoundedNatTrans F G).starHom = 0 := BoundedNatTrans.ext <| funext fun _ ↦ B.starHom_zero

@[simp, grind =] lemma starHom_add {F G : CStarFunctor A B} (η θ : BoundedNatTrans F G) :
    (η + θ).starHom = η.starHom + θ.starHom :=
  BoundedNatTrans.ext <| funext fun _ ↦ B.starHom_add _ _

@[simp, grind =] lemma starHom_neg {F G : CStarFunctor A B} (η : BoundedNatTrans F G) :
    (-η).starHom = -η.starHom := BoundedNatTrans.ext <| funext fun _ ↦ B.starHom_neg _

@[simp, grind =] lemma starHom_sub {F G : CStarFunctor A B} (η θ : BoundedNatTrans F G) :
    (η - θ).starHom = η.starHom - θ.starHom :=
  BoundedNatTrans.ext <| funext fun _ ↦ B.starHom_sub _ _

@[simp, grind =] lemma starHom_smul {F G : CStarFunctor A B} (c : ℂ) (η : BoundedNatTrans F G) :
    (c • η).starHom = star c • η.starHom :=
  BoundedNatTrans.ext <| funext fun _ ↦ B.starHom_smul _ _

@[simp, grind =] lemma starHom_comp {F G H : CStarFunctor A B} (η : BoundedNatTrans G H)
    (θ : BoundedNatTrans F G) : (η.comp θ).starHom = θ.starHom.comp η.starHom :=
  BoundedNatTrans.ext <| funext fun _ ↦ B.starHom_comp _ _

/-- The objectwise involution on `BoundedNatTrans F G` is isometric. -/
@[simp, grind =] theorem norm_starHom {F G : CStarFunctor A B} (η : BoundedNatTrans F G) :
    ‖η.starHom‖ = ‖η‖ := by
  have hle : ∀ {F' G' : CStarFunctor A B} (θ : BoundedNatTrans F' G'), ‖θ.starHom‖ ≤ ‖θ‖ :=
    fun θ ↦ (norm_le_iff (norm_nonneg θ)).mpr fun x ↦ by
      rw [starHom_app, B.norm_starHom]; exact norm_app_le θ x
  exact le_antisymm (hle η) (by simpa using hle η.starHom)

/-- The $C^*$-identity `‖η^* ∘ η‖ = ‖η‖ ^ 2` for bounded natural transformations. -/
@[simp, grind =] theorem norm_starHom_comp_self {F G : CStarFunctor A B}
    (η : BoundedNatTrans F G) : ‖η.starHom.comp η‖ = ‖η‖ ^ 2 := by
  refine le_antisymm ((norm_comp_le _ _).trans_eq (by rw [norm_starHom, sq])) ?_
  have h_sqrt : ‖η‖ ≤ Real.sqrt ‖η.starHom.comp η‖ :=
    (norm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (η.app x)), ← B.norm_star_comp_self]
      exact Real.sqrt_le_sqrt (norm_app_le (η.starHom.comp η) x)
  exact (pow_le_pow_left₀ (norm_nonneg η) h_sqrt 2).trans_eq (Real.sq_sqrt (norm_nonneg _))

/-- Dual $C^*$-identity `‖η ∘ η^*‖ = ‖η‖ ^ 2` for bounded natural transformations. -/
theorem norm_comp_starHom_self {F G : CStarFunctor A B} (η : BoundedNatTrans F G) :
    ‖η.comp η.starHom‖ = ‖η‖ ^ 2 := by simpa using norm_starHom_comp_self η.starHom

/-- Identity bounded natural transformation on `F : CStarFunctor A B` when `[B.HasIdentities]`. -/
def id [B.HasIdentities] (F : CStarFunctor A B) : BoundedNatTrans F F where
  app x := B.idObj (F.obj x)
  naturality _ := by simp
  bdd := ⟨1, fun x ↦ B.norm_idObj_le_one (F.obj x)⟩

@[simp, grind =] lemma id_app [B.HasIdentities] (F : CStarFunctor A B) (x : A.Obj) :
    (BoundedNatTrans.id F).app x = B.idObj (F.obj x) := rfl

@[simp, grind =] lemma id_comp [B.HasIdentities] {F G : CStarFunctor A B}
    (η : BoundedNatTrans F G) : (BoundedNatTrans.id G).comp η = η :=
  BoundedNatTrans.ext <| funext fun _ ↦ B.idObj_comp _

@[simp, grind =] lemma comp_id [B.HasIdentities] {F G : CStarFunctor A B}
    (η : BoundedNatTrans F G) : η.comp (BoundedNatTrans.id F) = η :=
  BoundedNatTrans.ext <| funext fun _ ↦ B.comp_idObj _

@[simp, grind =] lemma starHom_id [B.HasIdentities] (F : CStarFunctor A B) :
    (BoundedNatTrans.id F).starHom = BoundedNatTrans.id F :=
  BoundedNatTrans.ext <| funext fun _ ↦ B.starHom_idObj _

/-- The identity bounded natural transformation has norm at most `1`. -/
theorem norm_id_le_one [B.HasIdentities] (F : CStarFunctor A B) : ‖BoundedNatTrans.id F‖ ≤ 1 :=
  (norm_le_iff zero_le_one).mpr fun x ↦ B.norm_idObj_le_one (F.obj x)

end Operations

end BoundedNatTrans

/-! ### The functor $C^*$-category `A.functorCategory B` -/

namespace CStarCategory

/-- Underlying Banach $*$-category of $C^*$-functors `A → B` and uniformly norm-bounded natural
transformations. -/
@[instance_reducible]
noncomputable def functorBanachStarCategory (A : CStarCategory.{u₁, v₁})
    (B : CStarCategory.{u₂, v₂}) : BanachStarCategory.{max u₁ v₁ u₂ v₂, max u₁ v₂} :=
  { Obj := CStarFunctor A B, Hom := BoundedNatTrans
    comp := BoundedNatTrans.comp, comp_assoc := BoundedNatTrans.comp_assoc
    add_comp := fun _ _ _ ↦ BoundedNatTrans.ext <| funext fun _ ↦ B.add_comp _ _ _
    comp_add := fun _ _ _ ↦ BoundedNatTrans.ext <| funext fun _ ↦ B.comp_add _ _ _
    smul_comp := fun _ _ _ ↦ BoundedNatTrans.ext <| funext fun _ ↦ B.smul_comp _ _ _
    comp_smul := fun _ _ _ ↦ BoundedNatTrans.ext <| funext fun _ ↦ B.comp_smul _ _ _
    norm_comp_le := BoundedNatTrans.norm_comp_le
    starHom := BoundedNatTrans.starHom, starHom_involutive := BoundedNatTrans.starHom_involutive
    starHom_add := BoundedNatTrans.starHom_add, starHom_smul := BoundedNatTrans.starHom_smul
    starHom_comp := BoundedNatTrans.starHom_comp }

/-- For any morphism `η` in `A.functorBanachStarCategory B`, the endomorphism `η^* ∘ η` has
nonnegative real spectrum in the minimal unitization of
`(A.functorBanachStarCategory B).Hom F F`. -/
theorem functorCategory_spectrum_nonneg (A : CStarCategory.{u₁, v₁})
    (B : CStarCategory.{u₂, v₂}) {F G : (A.functorBanachStarCategory B).Obj}
    (η : (A.functorBanachStarCategory B).Hom F G) :
    let B' := A.functorBanachStarCategory B
    let _ : CStarRing (B'.Hom F F) :=
      { norm_mul_self_le := fun f ↦ by
          let f' : @BoundedNatTrans A B F F := f
          exact (sq ‖f'‖).symm.trans_le (BoundedNatTrans.norm_starHom_comp_self f').ge }
    let _ : NonUnitalCStarAlgebra (B'.Hom F F) := {}
    spectrum ℂ ((B'.comp (B'.starHom η) η : B'.Hom F F) :
      Unitization ℂ (B'.Hom F F)) ⊆ ((↑) : ℝ → ℂ) '' Set.Ici 0 := by
  dsimp only
  let B' := A.functorBanachStarCategory B
  let _ : CStarRing (B'.Hom F F) :=
    { norm_mul_self_le := fun f ↦ by
        let f' : @BoundedNatTrans A B F F := f
        exact (sq ‖f'‖).symm.trans_le (BoundedNatTrans.norm_starHom_comp_self f').ge }
  let _ : NonUnitalCStarAlgebra (B'.Hom F F) := {}
  intro z hz
  by_contra hz_not
  have hz0 : z ≠ 0 := fun h ↦ hz_not ⟨0, Set.mem_Ici.mpr le_rfl, by simp [h]⟩
  let η' : @BoundedNatTrans A B F G := η
  let s : @BoundedNatTrans A B F F := η'.starHom.comp η'
  let K : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖η'‖ ^ 2)
  have hK_compact : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hg_cont : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) K :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun w ⟨t, ht, htw⟩ hsub ↦
      hz_not ⟨t, ht.1, htw.trans (sub_eq_zero.mp hsub)⟩
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hg_cont
  let M : ℝ := max M₀ 0
  have h_inv_x : ∀ x : A.Obj, ∃ rx : B.Hom (F.obj x) (F.obj x), ‖rx‖ ≤ M + ‖z⁻¹‖ ∧
      B.comp rx (s.app x) - z • rx - z⁻¹ • s.app x = 0 ∧
      B.comp (s.app x) rx - z • rx - z⁻¹ • s.app x = 0 := fun x ↦ by
    let ax : Unitization ℂ (B.Hom (F.obj x) (F.obj x)) := (s.app x : Unitization ℂ _)
    have hax_normal : IsStarNormal ax :=
      (IsSelfAdjoint.of_nonneg
        (Unitization.inr_nonneg_iff.mpr (B.star_comp_self_nonneg (η'.app x)))).isStarNormal
    have hspec_K : spectrum ℂ ax ⊆ K := fun w hw ↦ by
      obtain ⟨t, ht0, rfl⟩ := B.spectrum_unitization_star_comp_self_subset_nonneg (η'.app x) hw
      refine ⟨t, ⟨ht0, ?_⟩, rfl⟩
      have h_le := IsometricContinuousFunctionalCalculus.norm_spectrum_le ax hw
      rw [Complex.norm_real, Real.norm_of_nonneg ht0, Unitization.norm_inr] at h_le
      exact h_le.trans ((BoundedNatTrans.norm_app_le s x).trans_eq
        (BoundedNatTrans.norm_starHom_comp_self η'))
    have h_nz : ∀ w ∈ spectrum ℂ ax, w - z ≠ 0 := fun w hw hsub ↦
      let ⟨t, ht, htw⟩ := hspec_K hw; hz_not ⟨t, ht.1, htw.trans (sub_eq_zero.mp hsub)⟩
    let u := cfcUnits (fun w : ℂ ↦ w - z) ax h_nz (continuousOn_id.sub continuousOn_const)
    have hu_val : (u : Unitization ℂ (B.Hom (F.obj x) (F.obj x))) =
        ax - algebraMap ℂ (Unitization ℂ (B.Hom (F.obj x) (F.obj x))) z := by
      change cfc (fun w : ℂ ↦ id w - z) ax = ax - algebraMap ℂ _ z
      rw [cfc_sub (id : ℂ → ℂ) (fun _ : ℂ ↦ z) ax continuousOn_id continuousOn_const,
        cfc_id ℂ ax, cfc_const z ax]
    let vx : Unitization ℂ (B.Hom (F.obj x) (F.obj x)) := ↑u⁻¹
    have hvx_norm : ‖vx‖ ≤ M := norm_cfc_le (le_max_right M₀ 0) fun w hw ↦
      (hM₀ w (hspec_K hw)).trans (le_max_left M₀ 0)
    have h_mul1 : vx * (ax - algebraMap ℂ _ z) = 1 := hu_val ▸ u.inv_val
    have h_mul2 : (ax - algebraMap ℂ _ z) * vx = 1 := hu_val ▸ u.val_inv
    have hvx_fst : vx.fst = -z⁻¹ := by
      have hf : -(vx.fst * z) = 1 := by
        simpa [ax, sub_eq_add_neg, Algebra.algebraMap_eq_smul_one] using
          congrArg (fun p : Unitization ℂ (B.Hom (F.obj x) (F.obj x)) ↦ p.fst) h_mul1
      rw [← neg_mul] at hf
      exact neg_eq_iff_eq_neg.mp ((mul_eq_one_iff_eq_inv₀ hz0).mp hf)
    refine ⟨vx.snd, ?_, ?_, ?_⟩
    · rw [← Unitization.norm_inr (𝕜 := ℂ),
        eq_sub_of_add_eq' (Unitization.inl_fst_add_inr_snd_eq vx)]
      refine (norm_sub_le _ _).trans (add_le_add hvx_norm ?_)
      rw [hvx_fst, ← mul_one (-z⁻¹), ← smul_eq_mul, Unitization.inl_smul, Unitization.inl_one,
        norm_smul, norm_neg, norm_one, mul_one]
    · have hs1 : -(z⁻¹ • s.app x) + -(z • vx.snd) + B.comp vx.snd (s.app x) = 0 := by
        simpa [ax, hvx_fst, sub_eq_add_neg, Algebra.algebraMap_eq_smul_one,
          BanachStarCategory.end_mul_def] using
          congrArg (fun p : Unitization ℂ (B.Hom (F.obj x) (F.obj x)) ↦ p.snd) h_mul1
      calc B.comp vx.snd (s.app x) - z • vx.snd - z⁻¹ • s.app x
          = -(z⁻¹ • s.app x) + -(z • vx.snd) + B.comp vx.snd (s.app x) := by abel
        _ = 0 := hs1
    · have hs2 : -(z • vx.snd) + -(z⁻¹ • s.app x) + B.comp (s.app x) vx.snd = 0 := by
        simpa [ax, hvx_fst, sub_eq_add_neg, Algebra.algebraMap_eq_smul_one,
          BanachStarCategory.end_mul_def] using
          congrArg (fun p : Unitization ℂ (B.Hom (F.obj x) (F.obj x)) ↦ p.snd) h_mul2
      calc B.comp (s.app x) vx.snd - z • vx.snd - z⁻¹ • s.app x
          = -(z • vx.snd) + -(z⁻¹ • s.app x) + B.comp (s.app x) vx.snd := by abel
        _ = 0 := hs2
  let r : ∀ x : A.Obj, B.Hom (F.obj x) (F.obj x) := fun x ↦ Classical.choose (h_inv_x x)
  have hr_spec := fun x ↦ Classical.choose_spec (h_inv_x x)
  let ρ : B'.Hom F F :=
    { app := r
      naturality := fun {x y} a ↦ by
        let d : B.Hom (F.obj x) (F.obj y) := B.comp (r y) (F.map a) - B.comp (F.map a) (r x)
        have hd_ann : B.comp d (s.app x) - z • d = 0 := by
          have h1 : B.comp (B.comp (r y) (F.map a)) (s.app x) - z • B.comp (r y) (F.map a) =
              B.comp (B.comp (r y) (s.app y) - z • r y) (F.map a) := by
            rw [B.sub_comp, B.smul_comp, B.comp_assoc, ← s.naturality a, ← B.comp_assoc]
          have h2 : B.comp (B.comp (F.map a) (r x)) (s.app x) - z • B.comp (F.map a) (r x) =
              B.comp (F.map a) (B.comp (r x) (s.app x) - z • r x) := by
            rw [B.comp_sub, B.comp_smul, B.comp_assoc]
          have hd_exp : B.comp d (s.app x) - z • d =
              (B.comp (B.comp (r y) (F.map a)) (s.app x) - z • B.comp (r y) (F.map a)) -
              (B.comp (B.comp (F.map a) (r x)) (s.app x) - z • B.comp (F.map a) (r x)) := by
            simp only [d, B.sub_comp, smul_sub]; abel
          rw [hd_exp, h1, h2, sub_eq_zero.mp (hr_spec y).2.1, sub_eq_zero.mp (hr_spec x).2.1,
            B.smul_comp, B.comp_smul, s.naturality a, sub_self]
        have hd_eq : B.comp (B.comp d (s.app x) - z • d) (r x) -
            z⁻¹ • (B.comp d (s.app x) - z • d) = d := by
          have h_alg : B.comp (B.comp d (s.app x) - z • d) (r x) -
              z⁻¹ • (B.comp d (s.app x) - z • d) =
              B.comp d (B.comp (s.app x) (r x) - z • r x - z⁻¹ • s.app x) + (z⁻¹ * z) • d := by
            simp only [B.sub_comp, B.comp_sub, B.smul_comp, B.comp_smul, smul_sub, smul_smul,
              B.comp_assoc]; abel
          rw [h_alg, (hr_spec x).2.2, B.comp_zero, zero_add, inv_mul_cancel₀ hz0, one_smul]
        have hd0 : d = 0 := by rw [← hd_eq, hd_ann, B.zero_comp, smul_zero, sub_self]
        exact sub_eq_zero.mp hd0
      bdd := ⟨M + ‖z⁻¹‖, fun x ↦ (hr_spec x).1⟩ }
  let s' : B'.Hom F F := B'.comp (B'.starHom η) η
  let w_val : Unitization ℂ (B'.Hom F F) := Unitization.mk (z, -s')
  let w_inv : Unitization ℂ (B'.Hom F F) := Unitization.mk (z⁻¹, -ρ)
  have h_left : w_inv * w_val = 1 :=
    Unitization.ext (inv_mul_cancel₀ hz0) (BoundedNatTrans.ext <| funext fun x ↦ by
      change z⁻¹ • -(s.app x) + z • -(r x) + B.comp (-(r x)) (-(s.app x)) = 0
      rw [smul_neg, smul_neg, B.neg_comp, B.comp_neg, neg_neg, ← (hr_spec x).2.1]; abel)
  have h_right : w_val * w_inv = 1 :=
    Unitization.ext (mul_inv_cancel₀ hz0) (BoundedNatTrans.ext <| funext fun x ↦ by
      change z • -(r x) + z⁻¹ • -(s.app x) + B.comp (-(s.app x)) (-(r x)) = 0
      rw [smul_neg, smul_neg, B.neg_comp, B.comp_neg, neg_neg, ← (hr_spec x).2.2]; abel)
  have hw_eq : algebraMap ℂ (Unitization ℂ (B'.Hom F F)) z - (s' : Unitization ℂ _) = w_val :=
    Unitization.ext (by simp [w_val, Algebra.algebraMap_eq_smul_one])
      (BoundedNatTrans.ext <| funext fun x ↦ by
        change (0 : B.Hom (F.obj x) (F.obj x)) - s.app x = -(s.app x); exact zero_sub (s.app x))
  have h_unit : IsUnit (algebraMap ℂ (Unitization ℂ (B'.Hom F F)) z - (s' : Unitization ℂ _)) :=
    hw_eq ▸ ⟨⟨w_val, w_inv, h_right, h_left⟩, rfl⟩
  exact hz h_unit

/-- The $C^*$-category `A.functorCategory B` ($\mathcal{B}^{\mathcal{A}}$) of $C^*$-functors
`A → B` and uniformly norm-bounded natural transformations, equipped with the supremum norm,
vertical composition, and objectwise involution. -/
@[instance_reducible]
noncomputable def functorCategory (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂}) :
    CStarCategory.{max u₁ v₁ u₂ v₂, max u₁ v₂} where
  toBanachStarCategory := functorBanachStarCategory A B
  norm_star_comp_self η := BoundedNatTrans.norm_starHom_comp_self (η : BoundedNatTrans _ _)
  exists_star_comp_self :=
    (ofSpectrumNonneg (functorBanachStarCategory A B)
      (fun η ↦ BoundedNatTrans.norm_starHom_comp_self (η : BoundedNatTrans _ _))
      (fun η ↦ functorCategory_spectrum_nonneg A B η)).exists_star_comp_self

@[simp, grind =] lemma functorCategory_obj (A : CStarCategory.{u₁, v₁})
    (B : CStarCategory.{u₂, v₂}) : (A.functorCategory B).Obj = CStarFunctor A B := rfl

@[simp, grind =] lemma functorCategory_hom (A : CStarCategory.{u₁, v₁})
    (B : CStarCategory.{u₂, v₂}) (F G : CStarFunctor A B) :
    (A.functorCategory B).Hom F G = BoundedNatTrans F G := rfl

@[simp, grind =] lemma functorCategory_comp (A : CStarCategory.{u₁, v₁})
    (B : CStarCategory.{u₂, v₂}) {F G H : CStarFunctor A B}
    (η : BoundedNatTrans G H) (θ : BoundedNatTrans F G) :
    (A.functorCategory B).comp η θ = η.comp θ := rfl

@[simp, grind =] lemma functorCategory_starHom (A : CStarCategory.{u₁, v₁})
    (B : CStarCategory.{u₂, v₂}) {F G : CStarFunctor A B} (η : BoundedNatTrans F G) :
    (A.functorCategory B).starHom η = η.starHom := rfl

/-- When `B` has identity morphisms, `A.functorCategory B` has identity morphisms given by
`BoundedNatTrans.id`. -/
noncomputable instance instHasIdentitiesFunctorCategory (A : CStarCategory.{u₁, v₁})
    (B : CStarCategory.{u₂, v₂}) [B.HasIdentities] : (A.functorCategory B).HasIdentities :=
  ⟨BoundedNatTrans.id, BoundedNatTrans.id_comp, BoundedNatTrans.comp_id⟩

@[simp, grind =] lemma functorCategory_idObj (A : CStarCategory.{u₁, v₁})
    (B : CStarCategory.{u₂, v₂}) [B.HasIdentities] (F : CStarFunctor A B) :
    (A.functorCategory B).idObj F = BoundedNatTrans.id F := rfl

/-- Whenever `B` is unital, `A.functorCategory B` is unital. -/
theorem functorCategory_isUnital (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂})
    (hB : B.IsUnital) : (A.functorCategory B).IsUnital := by
  obtain ⟨hId⟩ := B.isUnital_iff.mp hB
  exact (A.functorCategory B).isUnital_iff.mpr ⟨@instHasIdentitiesFunctorCategory A B hId⟩

end CStarCategory

/-! ### Unitary and invertible natural transformations -/

namespace BoundedNatTrans

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}

/-- A bounded natural endomorphism `η : BoundedNatTrans F F` is a star projection in
`A.functorCategory B` if and only if every component `η.app x` is a star projection in `B`. -/
theorem isStarProjection_iff {F : CStarFunctor A B} (η : BoundedNatTrans F F) :
    (A.functorCategory B).IsStarProjection η ↔ ∀ x : A.Obj, B.IsStarProjection (η.app x) := by
  rw [(A.functorCategory B).isStarProjection_iff η, CStarCategory.functorCategory_comp,
    CStarCategory.functorCategory_starHom, BoundedNatTrans.ext_iff, BoundedNatTrans.ext_iff,
    funext_iff, funext_iff, ← forall_and]
  exact forall_congr' fun x ↦ (B.isStarProjection_iff (η.app x)).symm

/-- A bounded natural transformation `η : BoundedNatTrans F G` is an isometry in
`A.functorCategory B` if and only if every component `η.app x` is an isometry in `B`. -/
theorem isIsometry_iff [B.HasIdentities] {F G : CStarFunctor A B} (η : BoundedNatTrans F G) :
    (A.functorCategory B).IsIsometry η ↔ ∀ x : A.Obj, B.IsIsometry (η.app x) := by
  rw [(A.functorCategory B).isIsometry_iff η, CStarCategory.functorCategory_comp,
    CStarCategory.functorCategory_starHom, CStarCategory.functorCategory_idObj,
    BoundedNatTrans.ext_iff, funext_iff]
  exact forall_congr' fun x ↦ (B.isIsometry_iff (η.app x)).symm

/-- A bounded natural transformation `η : BoundedNatTrans F G` is unitary in `A.functorCategory B`
if and only if every component `η.app x` is unitary in `B`. -/
theorem isUnitary_iff [B.HasIdentities] {F G : CStarFunctor A B} (η : BoundedNatTrans F G) :
    (A.functorCategory B).IsUnitary η ↔ ∀ x : A.Obj, B.IsUnitary (η.app x) := by
  rw [(A.functorCategory B).isUnitary_iff η, CStarCategory.functorCategory_comp,
    CStarCategory.functorCategory_starHom, CStarCategory.functorCategory_idObj,
    BoundedNatTrans.ext_iff, BoundedNatTrans.ext_iff, funext_iff, funext_iff, ← forall_and]
  exact forall_congr' fun x ↦ (B.isUnitary_iff (η.app x)).symm

/-- Assemble a natural family of unitary morphisms into a bounded natural transformation using the
automatic norm bound `‖u x‖ ≤ 1`. -/
def ofUnitaryFamily [B.HasIdentities] {F G : CStarFunctor A B}
    (u : ∀ x : A.Obj, B.Hom (F.obj x) (G.obj x)) (hu : ∀ x : A.Obj, B.IsUnitary (u x))
    (hnat : ∀ {x y : A.Obj} (a : A.Hom x y), B.comp (u y) (F.map a) = B.comp (G.map a) (u x)) :
    BoundedNatTrans F G := ⟨u, hnat, ⟨1, fun x ↦ (hu x).norm_le_one⟩⟩

/-- Definitional unfolding of `BoundedNatTrans.ofUnitaryFamily`. -/
lemma ofUnitaryFamily_def [B.HasIdentities] {F G : CStarFunctor A B}
    (u : ∀ x : A.Obj, B.Hom (F.obj x) (G.obj x)) (hu : ∀ x : A.Obj, B.IsUnitary (u x))
    (hnat : ∀ {x y : A.Obj} (a : A.Hom x y), B.comp (u y) (F.map a) = B.comp (G.map a) (u x)) :
    ofUnitaryFamily u hu hnat = ⟨u, hnat, ⟨1, fun x ↦ (hu x).norm_le_one⟩⟩ := rfl

@[simp, grind =] lemma ofUnitaryFamily_app [B.HasIdentities] {F G : CStarFunctor A B}
    (u : ∀ x : A.Obj, B.Hom (F.obj x) (G.obj x)) (hu : ∀ x : A.Obj, B.IsUnitary (u x))
    (hnat : ∀ {x y : A.Obj} (a : A.Hom x y), B.comp (u y) (F.map a) = B.comp (G.map a) (u x))
    (x : A.Obj) : (ofUnitaryFamily u hu hnat).app x = u x := rfl

/-- `ofUnitaryFamily u hu hnat` is unitary in `A.functorCategory B`. -/
theorem ofUnitaryFamily_isUnitary [B.HasIdentities] {F G : CStarFunctor A B}
    (u : ∀ x : A.Obj, B.Hom (F.obj x) (G.obj x)) (hu : ∀ x : A.Obj, B.IsUnitary (u x))
    (hnat : ∀ {x y : A.Obj} (a : A.Hom x y), B.comp (u y) (F.map a) = B.comp (G.map a) (u x)) :
    (A.functorCategory B).IsUnitary (ofUnitaryFamily u hu hnat) := (isUnitary_iff _).mpr hu

/-- Assemble a natural family of `B.UnitaryIso`s into a `UnitaryIso` in `A.functorCategory B`. -/
def unitaryIsoOfFamily [B.HasIdentities] {F G : CStarFunctor A B}
    (u : ∀ x : A.Obj, B.UnitaryIso (F.obj x) (G.obj x))
    (hnat : ∀ {x y : A.Obj} (a : A.Hom x y),
      B.comp (u y).hom (F.map a) = B.comp (G.map a) (u x).hom) :
    (A.functorCategory B).UnitaryIso F G :=
  let h := ((A.functorCategory B).isUnitary_iff _).mp
    (ofUnitaryFamily_isUnitary (fun x ↦ (u x).hom) (fun x ↦ (u x).isUnitary) hnat)
  ⟨ofUnitaryFamily (fun x ↦ (u x).hom) (fun x ↦ (u x).isUnitary) hnat, h.1, h.2⟩

@[simp, grind =] lemma unitaryIsoOfFamily_hom_app [B.HasIdentities] {F G : CStarFunctor A B}
    (u : ∀ x : A.Obj, B.UnitaryIso (F.obj x) (G.obj x))
    (hnat : ∀ {x y : A.Obj} (a : A.Hom x y),
      B.comp (u y).hom (F.map a) = B.comp (G.map a) (u x).hom) (x : A.Obj) :
    (unitaryIsoOfFamily u hnat).hom.app x = (u x).hom := rfl

/-- Every isomorphism in `A.functorCategory B` has invertible components at all objects of `A`. -/
theorem isIso_app [B.HasIdentities] {F G : CStarFunctor A B} {η : BoundedNatTrans F G}
    (hη : (A.functorCategory B).IsIso η) (x : A.Obj) : B.IsIso (η.app x) := by
  obtain ⟨θ, hθ₁, hθ₂⟩ := ((A.functorCategory B).isIso_iff η).mp hη
  let θ' : BoundedNatTrans G F := θ
  exact (B.isIso_iff (η.app x)).mpr ⟨θ'.app x,
    congrArg (fun ζ : BoundedNatTrans F F ↦ ζ.app x) hθ₁,
    congrArg (fun ζ : BoundedNatTrans G G ↦ ζ.app x) hθ₂⟩

/-- A bounded natural transformation `η : BoundedNatTrans F G` is invertible in
`A.functorCategory B` if and only if its components admit uniformly norm-bounded two-sided inverses
in `B` (naturality of the inverses holds automatically). -/
theorem isIso_iff [B.HasIdentities] {F G : CStarFunctor A B} (η : BoundedNatTrans F G) :
    (A.functorCategory B).IsIso η ↔
      ∃ C : ℝ, ∀ x : A.Obj, ∃ b : B.Hom (G.obj x) (F.obj x),
        ‖b‖ ≤ C ∧ B.comp b (η.app x) = B.idObj (F.obj x) ∧
          B.comp (η.app x) b = B.idObj (G.obj x) := by
  constructor
  · intro hη
    obtain ⟨θ, hθ₁, hθ₂⟩ := ((A.functorCategory B).isIso_iff η).mp hη
    let θ' : BoundedNatTrans G F := θ
    exact ⟨‖θ'‖, fun x ↦ ⟨θ'.app x, norm_app_le θ' x,
      congrArg (fun ζ : BoundedNatTrans F F ↦ ζ.app x) hθ₁,
      congrArg (fun ζ : BoundedNatTrans G G ↦ ζ.app x) hθ₂⟩⟩
  · rintro ⟨C, hC⟩
    let b : ∀ x : A.Obj, B.Hom (G.obj x) (F.obj x) := fun x ↦ Classical.choose (hC x)
    have hb := fun x ↦ Classical.choose_spec (hC x)
    let θ : BoundedNatTrans G F :=
      { app := b
        naturality := fun {x y} a ↦ by
          calc B.comp (b y) (G.map a)
              = B.comp (b y) (B.comp (B.comp (G.map a) (η.app x)) (b x)) := by
                  rw [B.comp_assoc, (hb x).2.2, B.comp_idObj]
            _ = B.comp (B.comp (b y) (η.app y)) (B.comp (F.map a) (b x)) := by
                  rw [← η.naturality a, B.comp_assoc, B.comp_assoc]
            _ = B.comp (F.map a) (b x) := by rw [(hb y).2.1, B.idObj_comp]
        bdd := ⟨C, fun x ↦ (hb x).1⟩ }
    exact ((A.functorCategory B).isIso_iff η).mpr ⟨θ,
      BoundedNatTrans.ext <| funext fun x ↦ (hb x).2.1,
      BoundedNatTrans.ext <| funext fun x ↦ (hb x).2.2⟩

/-- When `A.Obj` is finite, a bounded natural transformation is an isomorphism in
`A.functorCategory B` if and only if every component is an isomorphism in `B`. -/
theorem isIso_iff_of_finite [B.HasIdentities] [Finite A.Obj] {F G : CStarFunctor A B}
    (η : BoundedNatTrans F G) : (A.functorCategory B).IsIso η ↔ ∀ x : A.Obj, B.IsIso (η.app x) := by
  refine ⟨fun hη x ↦ η.isIso_app hη x, fun h ↦ ?_⟩
  have h' : ∀ x : A.Obj, ∃ b : B.Hom (G.obj x) (F.obj x),
      B.comp b (η.app x) = B.idObj (F.obj x) ∧ B.comp (η.app x) b = B.idObj (G.obj x) :=
    fun x ↦ (B.isIso_iff (η.app x)).mp (h x)
  let b : ∀ x : A.Obj, B.Hom (G.obj x) (F.obj x) := fun x ↦ Classical.choose (h' x)
  have hb := fun x ↦ Classical.choose_spec (h' x)
  obtain ⟨C, hC⟩ := (Set.finite_range fun x : A.Obj ↦ ‖b x‖).bddAbove
  exact η.isIso_iff.mpr ⟨C, fun x ↦ ⟨b x, hC ⟨x, rfl⟩, (hb x).1, (hb x).2⟩⟩

end BoundedNatTrans

/-! ### Equivalence of unital $C^*$-categories via functor $C^*$-categories -/

namespace CStarCategory

section Equivalence

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
  [A.HasIdentities] [B.HasIdentities]

/-- If `G.comp F` admits a natural family of invertible morphisms to `CStarFunctor.id A` in a unital
$C^*$-category `A`, then `F` is faithful. -/
theorem _root_.CStarFunctor.isFaithful_of_natIso {A : CStarCategory.{u₁, v₁}}
    {B : CStarCategory.{u₂, v₂}} [A.HasIdentities] {F : CStarFunctor A B} {G : CStarFunctor B A}
    (η : ∀ x : A.Obj, A.Hom (G.obj (F.obj x)) x)
    (hη_nat : ∀ {x y : A.Obj} (a : A.Hom x y),
      A.comp (η y) (G.map (F.map a)) = A.comp a (η x))
    (hη : ∀ x : A.Obj, A.IsIso (η x)) : F.IsFaithful := by
  intro x y a₁ a₂ h
  obtain ⟨η_inv, _, h_right⟩ := (A.isIso_iff (η x)).mp (hη x)
  have hcomp : A.comp a₁ (η x) = A.comp a₂ (η x) := by rw [← hη_nat a₁, h, hη_nat a₂]
  calc a₁ = A.comp a₁ (A.comp (η x) η_inv) := by rw [h_right, A.comp_idObj]
    _ = A.comp (A.comp a₂ (η x)) η_inv := by rw [← A.comp_assoc, hcomp]
    _ = a₂ := by rw [A.comp_assoc, h_right, A.comp_idObj]

/-- Any $C^*$-functors `F : A → B` and `G : B → A` between unital $C^*$-categories equipped with
natural families of isomorphisms `G(F(x)) → x` and `F(G(y)) → y` are automatically both faithful and
unital. -/
theorem _root_.CStarFunctor.isFaithful_and_isUnitalFunctor_of_natIso
    {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}} [A.HasIdentities] [B.HasIdentities]
    {F : CStarFunctor A B} {G : CStarFunctor B A}
    (η : ∀ x : A.Obj, A.Hom (G.obj (F.obj x)) x)
    (hη_nat : ∀ {x y : A.Obj} (a : A.Hom x y),
      A.comp (η y) (G.map (F.map a)) = A.comp a (η x))
    (hη : ∀ x : A.Obj, A.IsIso (η x))
    (ε : ∀ y : B.Obj, B.Hom (F.obj (G.obj y)) y)
    (hε_nat : ∀ {y z : B.Obj} (b : B.Hom y z),
      B.comp (ε z) (F.map (G.map b)) = B.comp b (ε y))
    (hε : ∀ y : B.Obj, B.IsIso (ε y)) :
    (F.IsFaithful ∧ F.IsUnitalFunctor) ∧ (G.IsFaithful ∧ G.IsUnitalFunctor) := by
  have hF_faith : F.IsFaithful := CStarFunctor.isFaithful_of_natIso η hη_nat hη
  have hG_faith : G.IsFaithful := CStarFunctor.isFaithful_of_natIso ε hε_nat hε
  refine ⟨⟨hF_faith, fun x ↦ ?_⟩, ⟨hG_faith, fun y ↦ ?_⟩⟩
  · obtain ⟨η_inv, h_left, _⟩ := (A.isIso_iff (η x)).mp (hη x)
    have hGF : G.map (F.map (A.idObj x)) = A.idObj (G.obj (F.obj x)) := by
      calc G.map (F.map (A.idObj x))
          = A.comp (A.comp η_inv (η x)) (G.map (F.map (A.idObj x))) := by rw [h_left, A.idObj_comp]
        _ = A.comp η_inv (A.comp (A.idObj x) (η x)) := by rw [A.comp_assoc, hη_nat (A.idObj x)]
        _ = A.idObj (G.obj (F.obj x)) := by rw [A.idObj_comp, h_left]
    apply hG_faith
    calc G.map (F.map (A.idObj x))
        = G.map (B.comp (B.idObj (F.obj x)) (F.map (A.idObj x))) := by rw [B.idObj_comp]
      _ = A.comp (G.map (B.idObj (F.obj x))) (G.map (F.map (A.idObj x))) := G.map_comp _ _
      _ = G.map (B.idObj (F.obj x)) := by rw [hGF, A.comp_idObj]
  · obtain ⟨ε_inv, h_left, _⟩ := (B.isIso_iff (ε y)).mp (hε y)
    have hFG : F.map (G.map (B.idObj y)) = B.idObj (F.obj (G.obj y)) := by
      calc F.map (G.map (B.idObj y))
          = B.comp (B.comp ε_inv (ε y)) (F.map (G.map (B.idObj y))) := by rw [h_left, B.idObj_comp]
        _ = B.comp ε_inv (B.comp (B.idObj y) (ε y)) := by rw [B.comp_assoc, hε_nat (B.idObj y)]
        _ = B.idObj (F.obj (G.obj y)) := by rw [B.idObj_comp, h_left]
    apply hF_faith
    calc F.map (G.map (B.idObj y))
        = F.map (A.comp (A.idObj (G.obj y)) (G.map (B.idObj y))) := by rw [A.idObj_comp]
      _ = B.comp (F.map (A.idObj (G.obj y))) (F.map (G.map (B.idObj y))) := F.map_comp _ _
      _ = F.map (A.idObj (G.obj y)) := by rw [hFG, B.comp_idObj]

/-- Bundled unitary isomorphism `CStarFunctor.id A ≅ e.inverse.comp e.functor` in
`A.functorCategory A` induced by the unit of a `UnitaryEquivalence`. -/
def UnitaryEquivalence.unitFunctorUnitaryIso (e : A.UnitaryEquivalence B) :
    (A.functorCategory A).UnitaryIso (CStarFunctor.id A) (e.inverse.comp e.functor) :=
  BoundedNatTrans.unitaryIsoOfFamily e.unitIso (fun a ↦ e.unitIso_naturality a)

/-- Bundled unitary isomorphism `e.functor.comp e.inverse ≅ CStarFunctor.id B` in
`B.functorCategory B` induced by the counit of a `UnitaryEquivalence`. -/
def UnitaryEquivalence.counitFunctorUnitaryIso (e : A.UnitaryEquivalence B) :
    (B.functorCategory B).UnitaryIso (e.functor.comp e.inverse) (CStarFunctor.id B) :=
  BoundedNatTrans.unitaryIsoOfFamily e.counitIso (fun g ↦ e.counitIso_naturality g)

/-- Construct a `UnitaryEquivalence A B` from $C^*$-functors `F : A → B`, `G : B → A` and bounded
natural isomorphisms `G.comp F ≅ CStarFunctor.id A`, `F.comp G ≅ CStarFunctor.id B` via polar
modification inside `A.functorCategory A` and `B.functorCategory B` (with unitality of `F` and `G`
deduced automatically). -/
noncomputable def UnitaryEquivalence.ofFunctorCategoryIso (F : CStarFunctor A B)
    (G : CStarFunctor B A)
    (η : (A.functorCategory A).Hom (G.comp F) (CStarFunctor.id A))
    (hη : (A.functorCategory A).IsIso η)
    (ε : (B.functorCategory B).Hom (F.comp G) (CStarFunctor.id B))
    (hε : (B.functorCategory B).IsIso ε) : A.UnitaryEquivalence B :=
  let hFG := CStarFunctor.isFaithful_and_isUnitalFunctor_of_natIso η.app (fun a ↦ η.naturality a)
    (BoundedNatTrans.isIso_app hη) ε.app (fun b ↦ ε.naturality b) (BoundedNatTrans.isIso_app hε)
  let uA := (UnitaryIso.ofIsIso (A.functorCategory A) η hη).symm
  let uB := UnitaryIso.ofIsIso (B.functorCategory B) ε hε
  let huA := (BoundedNatTrans.isUnitary_iff uA.hom).mp uA.isUnitary
  let huB := (BoundedNatTrans.isUnitary_iff uB.hom).mp uB.isUnitary
  { functor := F, inverse := G, isUnital_functor := hFG.1.2, isUnital_inverse := hFG.2.2
    unitIso := fun x ↦ ⟨uA.hom.app x, ((A.isUnitary_iff _).mp (huA x)).1,
      ((A.isUnitary_iff _).mp (huA x)).2⟩
    unitIso_naturality := fun f ↦ uA.hom.naturality f
    counitIso := fun y ↦ ⟨uB.hom.app y, ((B.isUnitary_iff _).mp (huB y)).1,
      ((B.isUnitary_iff _).mp (huB y)).2⟩
    counitIso_naturality := fun g ↦ uB.hom.naturality g }

/-- Construct a `CStarEquivalence A B` from $C^*$-functors `F : A → B`, `G : B → A` and bounded
natural isomorphisms `G.comp F ≅ CStarFunctor.id A` and `F.comp G ≅ CStarFunctor.id B`. -/
noncomputable def _root_.CStarEquivalence.ofFunctorCategoryIso (F : CStarFunctor A B)
    (G : CStarFunctor B A)
    (η : (A.functorCategory A).Hom (G.comp F) (CStarFunctor.id A))
    (hη : (A.functorCategory A).IsIso η)
    (ε : (B.functorCategory B).Hom (F.comp G) (CStarFunctor.id B))
    (hε : (B.functorCategory B).IsIso ε) : CStarEquivalence A B :=
  (UnitaryEquivalence.ofFunctorCategoryIso F G η hη ε hε).toCStarEquivalence

/-- Functor-category characterization of unitary equivalence of unital $C^*$-categories. -/
theorem nonempty_unitaryEquivalence_iff_functorCategory_isIso
    (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂}) [A.HasIdentities] [B.HasIdentities] :
    Nonempty (A.UnitaryEquivalence B) ↔
      ∃ (F : CStarFunctor A B) (G : CStarFunctor B A),
        (∃ η : (A.functorCategory A).Hom (G.comp F) (CStarFunctor.id A),
          (A.functorCategory A).IsIso η) ∧
        (∃ ε : (B.functorCategory B).Hom (F.comp G) (CStarFunctor.id B),
          (B.functorCategory B).IsIso ε) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.functor, e.inverse,
      ⟨e.unitFunctorUnitaryIso.symm.hom, e.unitFunctorUnitaryIso.symm.isUnitary.isIso⟩,
      ⟨e.counitFunctorUnitaryIso.hom, e.counitFunctorUnitaryIso.isUnitary.isIso⟩⟩,
   fun ⟨F, G, ⟨η, hη⟩, ⟨ε, hε⟩⟩ ↦ ⟨UnitaryEquivalence.ofFunctorCategoryIso F G η hη ε hε⟩⟩

/-- Functor-category characterization of $C^*$-equivalence of unital $C^*$-categories. -/
theorem nonempty_cstarEquivalence_iff_functorCategory_isIso
    (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂}) [A.HasIdentities] [B.HasIdentities] :
    Nonempty (CStarEquivalence A B) ↔
      ∃ (F : CStarFunctor A B) (G : CStarFunctor B A),
        (∃ η : (A.functorCategory A).Hom (G.comp F) (CStarFunctor.id A),
          (A.functorCategory A).IsIso η) ∧
        (∃ ε : (B.functorCategory B).Hom (F.comp G) (CStarFunctor.id B),
          (B.functorCategory B).IsIso ε) :=
  (nonempty_unitaryEquivalence_iff_nonempty_cstarEquivalence A B).symm.trans
    (nonempty_unitaryEquivalence_iff_functorCategory_isIso A B)

/-- Two unital $C^*$-categories are unitarily equivalent if and only if there exist $C^*$-functors
`F : A → B` and `G : B → A` equipped with pointwise-invertible natural families `id_A ⇒ G ∘ F` and
`F ∘ G ⇒ id_B` (with neither unitality of `F, G` nor uniform norm-boundedness assumed a priori). -/
theorem nonempty_unitaryEquivalence_iff_exists_natIso
    (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂}) [A.HasIdentities] [B.HasIdentities] :
    Nonempty (A.UnitaryEquivalence B) ↔
      ∃ (F : CStarFunctor A B) (G : CStarFunctor B A)
        (u : ∀ x : A.Obj, A.Hom x (G.obj (F.obj x)))
        (ε : ∀ y : B.Obj, B.Hom (F.obj (G.obj y)) y),
        (∀ x : A.Obj, A.IsIso (u x)) ∧
        (∀ {x y : A.Obj} (f : A.Hom x y),
          A.comp (u y) f = A.comp (G.map (F.map f)) (u x)) ∧
        (∀ y : B.Obj, B.IsIso (ε y)) ∧
        (∀ {x y : B.Obj} (g : B.Hom x y),
          B.comp (ε y) (F.map (G.map g)) = B.comp g (ε x)) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.functor, e.inverse, fun x ↦ (e.unitIso x).hom,
      fun y ↦ (e.counitIso y).hom, fun x ↦ (e.unitIso x).isUnitary.isIso,
      fun f ↦ e.unitIso_naturality f, fun y ↦ (e.counitIso y).isUnitary.isIso,
      fun g ↦ e.counitIso_naturality g⟩, ?_⟩
  rintro ⟨F, G, u, ε, hu_iso, hu_nat, hε_iso, hε_nat⟩
  let η : ∀ x : A.Obj, A.Hom (G.obj (F.obj x)) x :=
    fun x ↦ Classical.choose ((A.isIso_iff (u x)).mp (hu_iso x))
  have hη_spec := fun x ↦ Classical.choose_spec ((A.isIso_iff (u x)).mp (hu_iso x))
  have hη_iso : ∀ x : A.Obj, A.IsIso (η x) :=
    fun x ↦ (A.isIso_iff (η x)).mpr ⟨u x, (hη_spec x).2, (hη_spec x).1⟩
  have hη_nat : ∀ {x y : A.Obj} (f : A.Hom x y),
      A.comp (η y) (G.map (F.map f)) = A.comp f (η x) := fun {x y} f ↦ by
    calc A.comp (η y) (G.map (F.map f))
        = A.comp (η y) (A.comp (A.comp (G.map (F.map f)) (u x)) (η x)) := by
            rw [A.comp_assoc, (hη_spec x).2, A.comp_idObj]
      _ = A.comp (A.comp (η y) (u y)) (A.comp f (η x)) := by
            rw [← hu_nat f, A.comp_assoc, A.comp_assoc]
      _ = A.comp f (η x) := by rw [(hη_spec y).1, A.idObj_comp]
  have hFG := CStarFunctor.isFaithful_and_isUnitalFunctor_of_natIso η hη_nat hη_iso ε hε_nat hε_iso
  exact (nonempty_unitaryEquivalence_iff_nonempty_cstarEquivalence A B).mpr
    ⟨⟨F, G, hFG.1.2, hFG.2.2, u, hu_iso, hu_nat, ε, hε_iso, hε_nat⟩⟩

/-- Reflexive unitary equivalence `A ≃ᵤ A` of any unital $C^*$-category. -/
def UnitaryEquivalence.refl (A : CStarCategory.{u, v}) [A.HasIdentities] :
    A.UnitaryEquivalence A :=
  { functor := CStarFunctor.id A, inverse := CStarFunctor.id A
    isUnital_functor := fun _ ↦ rfl, isUnital_inverse := fun _ ↦ rfl
    unitIso := UnitaryIso.refl A
    unitIso_naturality := fun f ↦ by
      change A.comp (A.idObj _) f = A.comp f (A.idObj _); rw [A.idObj_comp, A.comp_idObj]
    counitIso := UnitaryIso.refl A
    counitIso_naturality := fun f ↦ by
      change A.comp (A.idObj _) f = A.comp f (A.idObj _); rw [A.idObj_comp, A.comp_idObj] }

end Equivalence

/-! ### Non-vacuity witnesses -/

section Witnesses

open scoped ZeroAtInfty

private def zeroAtInftyPointIndicator (n : ℕ) : C₀(ℕ, ℂ) where
  toFun k := if k = n then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_gt_atTop n] with k hk; simp [hk.ne']

/-- Point-evaluation $C^*$-functor `ofCStarAlgebra C₀(ℕ, ℂ) → ofCStarAlgebra ℂ` at `n : ℕ`. -/
noncomputable def evalZeroAtInftyFunctor (n : ℕ) :
    CStarFunctor (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)) (ofCStarAlgebra.{0, 0} ℂ) :=
  { obj := fun _ ↦ PUnit.unit, map := fun f ↦ (let g : C₀(ℕ, ℂ) := f; g n)
    map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl
    map_comp := fun _ _ ↦ rfl, map_starHom := fun _ ↦ rfl }

@[simp, grind =] lemma evalZeroAtInftyFunctor_obj (n : ℕ)
    (x : (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).Obj) :
    (evalZeroAtInftyFunctor n).obj x = PUnit.unit := rfl

@[simp, grind =] lemma evalZeroAtInftyFunctor_map (n : ℕ)
    {x y : (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).Obj}
    (f : (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).Hom x y) :
    ((evalZeroAtInftyFunctor n).map f : ℂ) = (let g : C₀(ℕ, ℂ) := f; g n) := rfl

/-- Injectivity of `n ↦ evalZeroAtInftyFunctor n`: `(ofCStarAlgebra C₀(ℕ, ℂ)).functorCategory
(ofCStarAlgebra ℂ)` has infinitely many distinct objects. -/
theorem evalZeroAtInftyFunctor_injective : Function.Injective evalZeroAtInftyFunctor := by
  intro m n hmn; by_contra hne
  let δm : (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).Hom PUnit.unit PUnit.unit :=
    zeroAtInftyPointIndicator m
  have hval := congrArg (fun F : CStarFunctor (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ))
    (ofCStarAlgebra.{0, 0} ℂ) ↦ (F.map δm : ℂ)) hmn
  change zeroAtInftyPointIndicator m m = zeroAtInftyPointIndicator m n at hval
  simp [zeroAtInftyPointIndicator, Ne.symm hne] at hval

/-- Any bounded natural transformation between distinct point-evaluation functors
`evalZeroAtInftyFunctor m` and `evalZeroAtInftyFunctor n` (`m ≠ n`) vanishes identically. -/
theorem eq_zero_of_boundedNatTrans_evalZeroAtInftyFunctor {m n : ℕ} (hne : m ≠ n)
    (η : BoundedNatTrans (evalZeroAtInftyFunctor m) (evalZeroAtInftyFunctor n)) : η = 0 := by
  refine BoundedNatTrans.ext <| funext fun u ↦ ?_
  let δm : (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).Hom u u := zeroAtInftyPointIndicator m
  let c : ℂ := η.app u
  have hnat : c * zeroAtInftyPointIndicator m m = zeroAtInftyPointIndicator m n * c :=
    η.naturality δm
  exact show c = 0 by simpa [zeroAtInftyPointIndicator, Ne.symm hne] using hnat

/-- Non-vacuity witness for `functorCategory`: `(ofCStarAlgebra C₀(ℕ, ℂ)).functorCategory
(ofCStarAlgebra ℂ)` has `Nontrivial` object and endomorphism types and is unital. -/
theorem nontrivial_functorCategory_zeroAtInfty_complex :
    let FC := (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).functorCategory (ofCStarAlgebra.{0, 0} ℂ)
    Nontrivial FC.Obj ∧
      Nontrivial (FC.Hom (evalZeroAtInftyFunctor 0) (evalZeroAtInftyFunctor 0)) ∧
      FC.IsUnital := by
  refine ⟨⟨⟨evalZeroAtInftyFunctor 0, evalZeroAtInftyFunctor 1, fun h ↦
      Nat.zero_ne_one (evalZeroAtInftyFunctor_injective h)⟩⟩, ?_, isUnital_of_hasIdentities _⟩
  refine ⟨⟨BoundedNatTrans.id (evalZeroAtInftyFunctor 0),
    (0 : BoundedNatTrans (evalZeroAtInftyFunctor 0) (evalZeroAtInftyFunctor 0)), fun h ↦ ?_⟩⟩
  have h1 : (1 : ℂ) = 0 := congrArg (fun η : BoundedNatTrans (evalZeroAtInftyFunctor 0)
    (evalZeroAtInftyFunctor 0) ↦ (η.app PUnit.unit : ℂ)) h
  exact one_ne_zero h1

/-- Positive and negative unitary witnesses in a `Nontrivial` functor $C^*$-category:
`Complex.I • id` is a non-identity unitary bounded natural transformation, whereas `(2 : ℂ) • id`
is invertible (`IsIso`) but not unitary (`¬ IsUnitary`). -/
theorem isUnitary_and_not_isUnitary_functorCategory_witness :
    let FC := (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).functorCategory (ofCStarAlgebra.{0, 0} ℂ)
    let F₀ := evalZeroAtInftyFunctor 0
    let u : FC.Hom F₀ F₀ := (Complex.I : ℂ) • BoundedNatTrans.id F₀
    let a : FC.Hom F₀ F₀ := (2 : ℂ) • BoundedNatTrans.id F₀
    Nontrivial (FC.Hom F₀ F₀) ∧ u ≠ BoundedNatTrans.id F₀ ∧ FC.IsUnitary u ∧
      FC.IsIso a ∧ ¬ FC.IsUnitary a := by
  let FC := (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).functorCategory (ofCStarAlgebra.{0, 0} ℂ)
  let F₀ := evalZeroAtInftyFunctor 0
  let u : BoundedNatTrans F₀ F₀ := (Complex.I : ℂ) • BoundedNatTrans.id F₀
  let a : BoundedNatTrans F₀ F₀ := (2 : ℂ) • BoundedNatTrans.id F₀
  refine ⟨nontrivial_functorCategory_zeroAtInfty_complex.2.1, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : (Complex.I : ℂ) * 1 = 1 :=
      congrArg (fun η : BoundedNatTrans F₀ F₀ ↦ (η.app PUnit.unit : ℂ)) h
    have hre := congrArg Complex.re h1; norm_num at hre
  · refine (BoundedNatTrans.isUnitary_iff u).mpr fun x ↦
      ((ofCStarAlgebra.{0, 0} ℂ).isUnitary_iff (u.app x)).mpr ?_
    exact ⟨by change star (Complex.I * (1 : ℂ)) * (Complex.I * (1 : ℂ)) = (1 : ℂ); simp,
      by change (Complex.I * (1 : ℂ)) * star (Complex.I * (1 : ℂ)) = (1 : ℂ); simp⟩
  · rw [FC.isIso_iff a]
    refine ⟨((2 : ℂ)⁻¹) • BoundedNatTrans.id F₀,
      BoundedNatTrans.ext <| funext fun _ ↦ by
        change ((2 : ℂ)⁻¹ * (1 : ℂ)) * ((2 : ℂ) * (1 : ℂ)) = (1 : ℂ); norm_num,
      BoundedNatTrans.ext <| funext fun _ ↦ by
        change ((2 : ℂ) * (1 : ℂ)) * ((2 : ℂ)⁻¹ * (1 : ℂ)) = (1 : ℂ); norm_num⟩
  · rw [BoundedNatTrans.isUnitary_iff]
    intro ha
    have h0 := (((ofCStarAlgebra.{0, 0} ℂ).isUnitary_iff _).mp (ha PUnit.unit)).1
    change star ((2 : ℂ) * (1 : ℂ)) * ((2 : ℂ) * (1 : ℂ)) = (1 : ℂ) at h0; norm_num at h0

/-- Positive and negative witnesses for `UnitaryEquivalence`: the nontrivial functor $C^*$-category
`FC := (ofCStarAlgebra C₀(ℕ, ℂ)).functorCategory (ofCStarAlgebra ℂ)` satisfies `FC ≃ᵤ FC` and is
not unitarily equivalent to `ofCStarAlgebra ℂ`. -/
theorem not_nonempty_unitaryEquivalence_functorCategory_complex :
    let FC := (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).functorCategory (ofCStarAlgebra.{0, 0} ℂ)
    Nonempty (FC.UnitaryEquivalence FC) ∧
      ¬ Nonempty (FC.UnitaryEquivalence (ofCStarAlgebra.{0, 0} ℂ)) := by
  let FC := (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).functorCategory (ofCStarAlgebra.{0, 0} ℂ)
  refine ⟨⟨UnitaryEquivalence.refl FC⟩, fun ⟨e⟩ ↦ ?_⟩
  let u₀ : PUnit.{1} := e.functor.obj (evalZeroAtInftyFunctor 0)
  let u₁ : PUnit.{1} := e.functor.obj (evalZeroAtInftyFunctor 1)
  have hobj := congrArg e.inverse.obj (Subsingleton.elim u₀ u₁)
  let iso0 : FC.UnitaryIso (evalZeroAtInftyFunctor 0)
      (e.inverse.obj (e.functor.obj (evalZeroAtInftyFunctor 1))) :=
    hobj ▸ e.unitIso (evalZeroAtInftyFunctor 0)
  let u01 := iso0.trans (e.unitIso (evalZeroAtInftyFunctor 1)).symm
  have hzero : u01.hom = (0 : BoundedNatTrans (evalZeroAtInftyFunctor 0)
      (evalZeroAtInftyFunctor 1)) :=
    eq_zero_of_boundedNatTrans_evalZeroAtInftyFunctor (by decide) u01.hom
  have hid := u01.starHom_comp_hom; rw [hzero] at hid
  have heval := congrArg (fun η : BoundedNatTrans (evalZeroAtInftyFunctor 0)
    (evalZeroAtInftyFunctor 0) ↦ (η.app PUnit.unit : ℂ)) hid
  change star (0 : ℂ) * (0 : ℂ) = (1 : ℂ) at heval; norm_num at heval

end Witnesses

end CStarCategory
