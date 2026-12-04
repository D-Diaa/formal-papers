module

public import PaperLib.Algebra.LieRinehartAlgebra.Bott
public import PaperLib.Geometry.Manifold.VBGroupoid.LAGroupoid.CrossedModule
public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Pi

/-!
# LA-Groupoid Bott Pullbacks, Morphisms, LA-Morita Maps, and Constructors

This module develops the morphism theory, Bott pullback Lie homomorphisms, canonical constructors,
and nontrivial non-abelian examples of $\mathcal{LA}$-groupoids:

1. **Bott pullback homomorphisms**: `LAGroupoid.srcPullbackQuot`, `LAGroupoid.tgtPullbackQuot`,
   `LAGroupoid.srcPullbackQuot_injective`, `LAGroupoid.tgtPullbackQuot_injective`,
   `LAGroupoid.srcPullbackQuot_eq_tgtPullbackQuot_iff`, `LAGroupoid.srcPullbackFlat`,
   `LAGroupoid.tgtPullbackFlat`, `LAGroupoid.srcPullbackFlat_injective`,
   `LAGroupoid.tgtPullbackFlat_injective`, and the normalizer criterion
   `LAGroupoid.mem_normalizer_coreImage_of_srcPullbackQuot_eq_tgtPullbackQuot`.
2. **Morphisms and $\mathcal{LA}$-Morita maps**: `VBGroupoid.Hom.IsBaseRelated`,
   `VBGroupoid.Hom.IsArrowRelated`, `LAGroupoid.Hom`, `LAGroupoid.Hom.id`, `LAGroupoid.Hom.comp`,
   `LAGroupoid.Hom.IsMorita`, `LAGroupoid.Hom.IsMorita.id`, and `LAGroupoid.Hom.IsMorita.comp`.
3. **Canonical constructors and nontrivial examples**: `LAGroupoid.action`, `LAGroupoid.pair`,
   `LAGroupoid.exists_action_nontrivial_witness`, and `LAGroupoid.exists_pair_nontrivial_witness`.

## Main declarations

* `LAGroupoid.srcPullbackQuot`, `LAGroupoid.tgtPullbackQuot`,
  `LAGroupoid.srcPullbackQuot_eq_tgtPullbackQuot_iff`, `LAGroupoid.srcPullbackFlat`,
  `LAGroupoid.tgtPullbackFlat`,
  `LAGroupoid.mem_normalizer_coreImage_of_srcPullbackQuot_eq_tgtPullbackQuot`.
* `VBGroupoid.Hom.IsBaseRelated`, `VBGroupoid.Hom.IsArrowRelated`, `LAGroupoid.Hom`,
  `LAGroupoid.Hom.id`, `LAGroupoid.Hom.comp`, `LAGroupoid.Hom.IsMorita`.
* `LAGroupoid.action`, `LAGroupoid.pair`, `LAGroupoid.exists_action_nontrivial_witness`,
  `LAGroupoid.exists_pair_nontrivial_witness`.
-/

open CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ### Bott pullback homomorphisms on quotients and flat sections -/

namespace LAGroupoid

section BottPullbacks

variable {R : Type*} [CommRing R] {M : Type u} [Groupoid.{v} M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
  {V : ∀ {x y : M}, (x ⟶ y) → Type*} [∀ {x y} (g : x ⟶ y), AddCommGroup (V g)]
  [∀ {x y} (g : x ⟶ y), Module R (V g)]
  {secE : Submodule R (∀ x : M, E x)}
  {secV : Submodule R (∀ (x y : M) (g : x ⟶ y), V g)}
  (L : LAGroupoid R M E V secE secV)

/-- Two `src`-related lifts of base sections congruent modulo `coreImageSubalgebra` represent the
same class in `kerSrcSupKerTgtSubalgebra.bottQuotient`. -/
public theorem mk_eq_of_isSrcRelated {u₁ u₂ : L.ArrowSections} {X₁ X₂ : L.BaseSections}
    (h₁ : L.IsSrcRelated (L.arrowFun u₁) (L.baseFun X₁))
    (h₂ : L.IsSrcRelated (L.arrowFun u₂) (L.baseFun X₂))
    (hX : X₁ - X₂ ∈ L.coreImageSubalgebra) :
    (LieSubmodule.Quotient.mk u₁ : L.kerSrcSupKerTgtSubalgebra.bottQuotient) =
      LieSubmodule.Quotient.mk u₂ := by
  rw [Submodule.Quotient.eq, LieSubmodule.mem_toSubmodule, LieSubalgebra.mem_toLieSubmodule,
    L.mem_kerSrcSupKerTgtSubalgebra_iff]
  intro x y g
  rw [← L.comap_range_coreAnchor_src g, Submodule.mem_comap]
  change L.src g (L.arrowFun u₁ x y g - L.arrowFun u₂ x y g) ∈ LinearMap.range (L.coreAnchor x)
  rw [map_sub, h₁ g, h₂ g]
  exact hX x

/-- Two `tgt`-related lifts of base sections congruent modulo `coreImageSubalgebra` represent the
same class in `kerSrcSupKerTgtSubalgebra.bottQuotient`. -/
theorem mk_eq_of_isTgtRelated {u₁ u₂ : L.ArrowSections} {X₁ X₂ : L.BaseSections}
    (h₁ : L.IsTgtRelated (L.arrowFun u₁) (L.baseFun X₁))
    (h₂ : L.IsTgtRelated (L.arrowFun u₂) (L.baseFun X₂))
    (hX : X₁ - X₂ ∈ L.coreImageSubalgebra) :
    (LieSubmodule.Quotient.mk u₁ : L.kerSrcSupKerTgtSubalgebra.bottQuotient) =
      LieSubmodule.Quotient.mk u₂ := by
  rw [Submodule.Quotient.eq, LieSubmodule.mem_toSubmodule, LieSubalgebra.mem_toLieSubmodule,
    L.mem_kerSrcSupKerTgtSubalgebra_iff]
  intro x y g
  rw [← L.comap_range_coreAnchor_tgt g, Submodule.mem_comap]
  change L.tgt g (L.arrowFun u₁ x y g - L.arrowFun u₂ x y g) ∈ LinearMap.range (L.coreAnchor y)
  rw [map_sub, h₁ g, h₂ g]
  exact hX y

/-- Canonical `R`-linear source pullback map between Bott quotients
`coreImageSubalgebra.bottQuotient →ₗ[R] kerSrcSupKerTgtSubalgebra.bottQuotient`. -/
noncomputable def srcPullbackQuot :
    L.coreImageSubalgebra.bottQuotient →ₗ[R] L.kerSrcSupKerTgtSubalgebra.bottQuotient :=
  let f : L.BaseSections →ₗ[R] L.kerSrcSupKerTgtSubalgebra.bottQuotient :=
    { toFun := fun X ↦ LieSubmodule.Quotient.mk (L.exists_src_related_base X).choose
      map_add' := fun X₁ X₂ ↦
        L.mk_eq_of_isSrcRelated (u₂ := (L.exists_src_related_base X₁).choose +
            (L.exists_src_related_base X₂).choose) (X₂ := X₁ + X₂)
          (L.exists_src_related_base (X₁ + X₂)).choose_spec
          (fun g ↦ by
            change L.src g (L.arrowFun (L.exists_src_related_base X₁).choose _ _ g +
              L.arrowFun (L.exists_src_related_base X₂).choose _ _ g) =
              L.baseFun X₁ _ + L.baseFun X₂ _
            rw [map_add, (L.exists_src_related_base X₁).choose_spec g,
              (L.exists_src_related_base X₂).choose_spec g])
          (by rw [sub_self]; exact L.coreImageSubalgebra.zero_mem)
      map_smul' := fun r X ↦
        L.mk_eq_of_isSrcRelated (u₂ := r • (L.exists_src_related_base X).choose) (X₂ := r • X)
          (L.exists_src_related_base (r • X)).choose_spec
          (fun g ↦ by
            change L.src g (r • L.arrowFun (L.exists_src_related_base X).choose _ _ g) =
              r • L.baseFun X _
            rw [map_smul, (L.exists_src_related_base X).choose_spec g])
          (by rw [sub_self]; exact L.coreImageSubalgebra.zero_mem) }
  L.coreImageSubalgebra.toLieSubmodule.toSubmodule.liftQ f fun X hX ↦ by
    rw [LinearMap.mem_ker]
    refine (L.mk_eq_of_isSrcRelated (u₂ := 0) (X₂ := 0)
      (L.exists_src_related_base X).choose_spec (fun _ ↦ map_zero _) ?_).trans
      (Submodule.Quotient.mk_zero _)
    simpa using hX

/-- Evaluation of `L.srcPullbackQuot` on a coset `mk X` using any `src`-related lift `u`. -/
theorem srcPullbackQuot_mk {X : L.BaseSections} {u : L.ArrowSections}
    (hu : L.IsSrcRelated (L.arrowFun u) (L.baseFun X)) :
    L.srcPullbackQuot (LieSubmodule.Quotient.mk X) = LieSubmodule.Quotient.mk u := by
  dsimp only [srcPullbackQuot]
  exact L.mk_eq_of_isSrcRelated (L.exists_src_related_base X).choose_spec hu
    (by rw [sub_self]; exact L.coreImageSubalgebra.zero_mem)

/-- `L.srcPullbackQuot` is injective. -/
theorem srcPullbackQuot_injective : Function.Injective L.srcPullbackQuot := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective
    L.coreImageSubalgebra.toLieSubmodule.toSubmodule q
  obtain ⟨u, hu⟩ := L.exists_src_related_base X
  rw [LinearMap.mem_ker, L.srcPullbackQuot_mk hu] at hq
  have huK : u ∈ L.kerSrcSupKerTgtSubalgebra :=
    (Submodule.Quotient.mk_eq_zero L.kerSrcSupKerTgtSubalgebra.toLieSubmodule.toSubmodule).mp hq
  rw [Submodule.Quotient.mk_eq_zero L.coreImageSubalgebra.toLieSubmodule.toSubmodule]
  change ∀ x : M, L.baseFun X x ∈ LinearMap.range (L.coreAnchor x)
  intro x
  have h1 := huK (𝟙 x)
  rw [← L.comap_range_coreAnchor_src (𝟙 x), Submodule.mem_comap, hu (𝟙 x)] at h1
  exact h1

/-- Canonical `R`-linear target pullback map between Bott quotients
`coreImageSubalgebra.bottQuotient →ₗ[R] kerSrcSupKerTgtSubalgebra.bottQuotient`. -/
noncomputable def tgtPullbackQuot :
    L.coreImageSubalgebra.bottQuotient →ₗ[R] L.kerSrcSupKerTgtSubalgebra.bottQuotient :=
  let f : L.BaseSections →ₗ[R] L.kerSrcSupKerTgtSubalgebra.bottQuotient :=
    { toFun := fun X ↦ LieSubmodule.Quotient.mk (L.exists_tgt_related X).choose
      map_add' := fun X₁ X₂ ↦
        L.mk_eq_of_isTgtRelated (u₂ := (L.exists_tgt_related X₁).choose +
            (L.exists_tgt_related X₂).choose) (X₂ := X₁ + X₂)
          (L.exists_tgt_related (X₁ + X₂)).choose_spec
          (fun g ↦ by
            change L.tgt g (L.arrowFun (L.exists_tgt_related X₁).choose _ _ g +
              L.arrowFun (L.exists_tgt_related X₂).choose _ _ g) =
              L.baseFun X₁ _ + L.baseFun X₂ _
            rw [map_add, (L.exists_tgt_related X₁).choose_spec g,
              (L.exists_tgt_related X₂).choose_spec g])
          (by rw [sub_self]; exact L.coreImageSubalgebra.zero_mem)
      map_smul' := fun r X ↦
        L.mk_eq_of_isTgtRelated (u₂ := r • (L.exists_tgt_related X).choose) (X₂ := r • X)
          (L.exists_tgt_related (r • X)).choose_spec
          (fun g ↦ by
            change L.tgt g (r • L.arrowFun (L.exists_tgt_related X).choose _ _ g) =
              r • L.baseFun X _
            rw [map_smul, (L.exists_tgt_related X).choose_spec g])
          (by rw [sub_self]; exact L.coreImageSubalgebra.zero_mem) }
  L.coreImageSubalgebra.toLieSubmodule.toSubmodule.liftQ f fun X hX ↦ by
    rw [LinearMap.mem_ker]
    refine (L.mk_eq_of_isTgtRelated (u₂ := 0) (X₂ := 0)
      (L.exists_tgt_related X).choose_spec (fun _ ↦ map_zero _) ?_).trans
      (Submodule.Quotient.mk_zero _)
    simpa using hX

/-- Evaluation of `L.tgtPullbackQuot` on a coset `mk X` using any `tgt`-related lift `u`. -/
theorem tgtPullbackQuot_mk {X : L.BaseSections} {u : L.ArrowSections}
    (hu : L.IsTgtRelated (L.arrowFun u) (L.baseFun X)) :
    L.tgtPullbackQuot (LieSubmodule.Quotient.mk X) = LieSubmodule.Quotient.mk u := by
  dsimp only [tgtPullbackQuot]
  exact L.mk_eq_of_isTgtRelated (L.exists_tgt_related X).choose_spec hu
    (by rw [sub_self]; exact L.coreImageSubalgebra.zero_mem)

/-- `L.tgtPullbackQuot` is injective. -/
theorem tgtPullbackQuot_injective : Function.Injective L.tgtPullbackQuot := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective
    L.coreImageSubalgebra.toLieSubmodule.toSubmodule q
  obtain ⟨u, hu⟩ := L.exists_tgt_related X
  rw [LinearMap.mem_ker, L.tgtPullbackQuot_mk hu] at hq
  have huK : u ∈ L.kerSrcSupKerTgtSubalgebra :=
    (Submodule.Quotient.mk_eq_zero L.kerSrcSupKerTgtSubalgebra.toLieSubmodule.toSubmodule).mp hq
  rw [Submodule.Quotient.mk_eq_zero L.coreImageSubalgebra.toLieSubmodule.toSubmodule]
  change ∀ x : M, L.baseFun X x ∈ LinearMap.range (L.coreAnchor x)
  intro x
  have h1 := huK (𝟙 x)
  rw [← L.comap_range_coreAnchor_tgt (𝟙 x), Submodule.mem_comap, hu (𝟙 x)] at h1
  exact h1

/-- A coset `mk X` lies in the equalizer of `srcPullbackQuot` and `tgtPullbackQuot` if and only if
the fiberwise cosets `[X x]` are invariant under the canonical side representation `L.sideRep`. -/
theorem srcPullbackQuot_eq_tgtPullbackQuot_iff (X : L.BaseSections) :
    L.srcPullbackQuot (LieSubmodule.Quotient.mk X) =
      L.tgtPullbackQuot (LieSubmodule.Quotient.mk X) ↔
      ∀ {x y : M} (g : x ⟶ y),
        L.sideRep g (Submodule.Quotient.mk (L.baseFun X x)) =
          Submodule.Quotient.mk (L.baseFun X y) := by
  obtain ⟨u, husrc⟩ := L.exists_src_related_base X
  obtain ⟨v, hvtgt⟩ := L.exists_tgt_related X
  rw [L.srcPullbackQuot_mk husrc, L.tgtPullbackQuot_mk hvtgt, Submodule.Quotient.eq,
    LieSubmodule.mem_toSubmodule, LieSubalgebra.mem_toLieSubmodule,
    L.mem_kerSrcSupKerTgtSubalgebra_iff]
  constructor
  · intro huv x y g
    have hg := huv g
    rw [← L.comap_range_coreAnchor_tgt g, Submodule.mem_comap] at hg
    have ht : L.tgt g (L.arrowFun u x y g) - L.baseFun X y ∈ LinearMap.range (L.coreAnchor y) := by
      simpa [map_sub, hvtgt g] using hg
    rw [← husrc g, L.sideRep_mk_src]
    exact (Submodule.Quotient.eq _).mpr ht
  · intro hinv x y g
    rw [← L.comap_range_coreAnchor_tgt g, Submodule.mem_comap]
    have hq := hinv g
    rw [← husrc g, L.sideRep_mk_src, Submodule.Quotient.eq] at hq
    simpa [map_sub, hvtgt g] using hq

/-- Source pullback Lie algebra homomorphism on Bott-flat sections
`coreImageSubalgebra.flatQuotient →ₗ⁅R⁆ kerSrcSupKerTgtSubalgebra.flatQuotient`. -/
noncomputable def srcPullbackFlat :
    L.coreImageSubalgebra.flatQuotient →ₗ⁅R⁆ L.kerSrcSupKerTgtSubalgebra.flatQuotient where
  toFun q := ⟨L.srcPullbackQuot q.1, by
    rcases q with ⟨q₁, hq₁⟩
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective
      L.coreImageSubalgebra.toLieSubmodule.toSubmodule q₁
    obtain ⟨u, hu⟩ := L.exists_src_related_base X
    rw [L.srcPullbackQuot_mk hu, L.kerSrcSupKerTgtSubalgebra.mk_mem_flatQuotient_iff,
      L.kerSrcSupKerTgtSubalgebra.mem_normalizer_iff']
    have hXN := (L.coreImageSubalgebra.mem_normalizer_iff' X).mp
      (L.coreImageSubalgebra.mk_mem_flatQuotient_iff.mp hq₁)
    intro w hw
    exact L.src_normalizer_compat (fun g ↦ hw g) hu (fun Y hY x ↦ hXN ⟨Y⟩ hY x)⟩
  map_add' _ _ := Subtype.ext (map_add L.srcPullbackQuot _ _)
  map_smul' r _ := Subtype.ext (map_smul L.srcPullbackQuot r _)
  map_lie' {q₁ q₂} := by
    obtain ⟨X₁, rfl⟩ := L.coreImageSubalgebra.surjective_normalizerToFlat q₁
    obtain ⟨X₂, rfl⟩ := L.coreImageSubalgebra.surjective_normalizerToFlat q₂
    obtain ⟨u₁, hu₁⟩ := L.exists_src_related_base X₁.1
    obtain ⟨u₂, hu₂⟩ := L.exists_src_related_base X₂.1
    have hu₁N : u₁ ∈ L.kerSrcSupKerTgtSubalgebra.normalizer :=
      (L.kerSrcSupKerTgtSubalgebra.mem_normalizer_iff' u₁).mpr fun w hw ↦
        L.src_normalizer_compat (fun g ↦ hw g) hu₁
          (fun Y hY x ↦ (L.coreImageSubalgebra.mem_normalizer_iff' X₁.1).mp X₁.2 ⟨Y⟩ hY x)
    have hu₂N : u₂ ∈ L.kerSrcSupKerTgtSubalgebra.normalizer :=
      (L.kerSrcSupKerTgtSubalgebra.mem_normalizer_iff' u₂).mpr fun w hw ↦
        L.src_normalizer_compat (fun g ↦ hw g) hu₂
          (fun Y hY x ↦ (L.coreImageSubalgebra.mem_normalizer_iff' X₂.1).mp X₂.2 ⟨Y⟩ hY x)
    have h1 : (⟨L.srcPullbackQuot (L.coreImageSubalgebra.normalizerToFlat X₁).1,
        by rw [L.coreImageSubalgebra.coe_normalizerToFlat_apply, L.srcPullbackQuot_mk hu₁,
               L.kerSrcSupKerTgtSubalgebra.mk_mem_flatQuotient_iff]
           exact hu₁N⟩ : L.kerSrcSupKerTgtSubalgebra.flatQuotient) =
        L.kerSrcSupKerTgtSubalgebra.normalizerToFlat ⟨u₁, hu₁N⟩ :=
      Subtype.ext (L.srcPullbackQuot_mk hu₁)
    have h2 : (⟨L.srcPullbackQuot (L.coreImageSubalgebra.normalizerToFlat X₂).1,
        by rw [L.coreImageSubalgebra.coe_normalizerToFlat_apply, L.srcPullbackQuot_mk hu₂,
               L.kerSrcSupKerTgtSubalgebra.mk_mem_flatQuotient_iff]
           exact hu₂N⟩ : L.kerSrcSupKerTgtSubalgebra.flatQuotient) =
        L.kerSrcSupKerTgtSubalgebra.normalizerToFlat ⟨u₂, hu₂N⟩ :=
      Subtype.ext (L.srcPullbackQuot_mk hu₂)
    have hu12 : L.IsSrcRelated (L.arrowFun ⁅u₁, u₂⁆) (L.baseFun ⁅X₁.1, X₂.1⁆) :=
      L.src_related_lie hu₁ hu₂
    apply Subtype.ext
    rw [L.coreImageSubalgebra.lie_normalizerToFlat]
    dsimp only
    rw [L.coreImageSubalgebra.coe_normalizerToFlat_apply, LieSubalgebra.coe_bracket,
      L.srcPullbackQuot_mk hu12, h1, h2, L.kerSrcSupKerTgtSubalgebra.lie_normalizerToFlat]
    rfl

/-- Underlying quotient value of `L.srcPullbackFlat`. -/
@[simp] theorem coe_srcPullbackFlat_apply (q : L.coreImageSubalgebra.flatQuotient) :
    (L.srcPullbackFlat q : L.kerSrcSupKerTgtSubalgebra.bottQuotient) = L.srcPullbackQuot q.1 := rfl

/-- `L.srcPullbackFlat` is injective. -/
theorem srcPullbackFlat_injective : Function.Injective L.srcPullbackFlat :=
  fun _ _ h ↦ Subtype.ext (L.srcPullbackQuot_injective (congrArg Subtype.val h))

/-- Target pullback Lie algebra homomorphism on Bott-flat sections
`coreImageSubalgebra.flatQuotient →ₗ⁅R⁆ kerSrcSupKerTgtSubalgebra.flatQuotient`. -/
noncomputable def tgtPullbackFlat :
    L.coreImageSubalgebra.flatQuotient →ₗ⁅R⁆ L.kerSrcSupKerTgtSubalgebra.flatQuotient where
  toFun q := ⟨L.tgtPullbackQuot q.1, by
    rcases q with ⟨q₁, hq₁⟩
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective
      L.coreImageSubalgebra.toLieSubmodule.toSubmodule q₁
    obtain ⟨u, hu⟩ := L.exists_tgt_related X
    rw [L.tgtPullbackQuot_mk hu, L.kerSrcSupKerTgtSubalgebra.mk_mem_flatQuotient_iff,
      L.kerSrcSupKerTgtSubalgebra.mem_normalizer_iff']
    have hXN := (L.coreImageSubalgebra.mem_normalizer_iff' X).mp
      (L.coreImageSubalgebra.mk_mem_flatQuotient_iff.mp hq₁)
    intro w hw
    exact L.tgt_normalizer_compat (fun g ↦ hw g) hu (fun Y hY x ↦ hXN ⟨Y⟩ hY x)⟩
  map_add' _ _ := Subtype.ext (map_add L.tgtPullbackQuot _ _)
  map_smul' r _ := Subtype.ext (map_smul L.tgtPullbackQuot r _)
  map_lie' {q₁ q₂} := by
    obtain ⟨X₁, rfl⟩ := L.coreImageSubalgebra.surjective_normalizerToFlat q₁
    obtain ⟨X₂, rfl⟩ := L.coreImageSubalgebra.surjective_normalizerToFlat q₂
    obtain ⟨u₁, hu₁⟩ := L.exists_tgt_related X₁.1
    obtain ⟨u₂, hu₂⟩ := L.exists_tgt_related X₂.1
    have hu₁N : u₁ ∈ L.kerSrcSupKerTgtSubalgebra.normalizer :=
      (L.kerSrcSupKerTgtSubalgebra.mem_normalizer_iff' u₁).mpr fun w hw ↦
        L.tgt_normalizer_compat (fun g ↦ hw g) hu₁
          (fun Y hY x ↦ (L.coreImageSubalgebra.mem_normalizer_iff' X₁.1).mp X₁.2 ⟨Y⟩ hY x)
    have hu₂N : u₂ ∈ L.kerSrcSupKerTgtSubalgebra.normalizer :=
      (L.kerSrcSupKerTgtSubalgebra.mem_normalizer_iff' u₂).mpr fun w hw ↦
        L.tgt_normalizer_compat (fun g ↦ hw g) hu₂
          (fun Y hY x ↦ (L.coreImageSubalgebra.mem_normalizer_iff' X₂.1).mp X₂.2 ⟨Y⟩ hY x)
    have h1 : (⟨L.tgtPullbackQuot (L.coreImageSubalgebra.normalizerToFlat X₁).1,
        by rw [L.coreImageSubalgebra.coe_normalizerToFlat_apply, L.tgtPullbackQuot_mk hu₁,
               L.kerSrcSupKerTgtSubalgebra.mk_mem_flatQuotient_iff]
           exact hu₁N⟩ : L.kerSrcSupKerTgtSubalgebra.flatQuotient) =
        L.kerSrcSupKerTgtSubalgebra.normalizerToFlat ⟨u₁, hu₁N⟩ :=
      Subtype.ext (L.tgtPullbackQuot_mk hu₁)
    have h2 : (⟨L.tgtPullbackQuot (L.coreImageSubalgebra.normalizerToFlat X₂).1,
        by rw [L.coreImageSubalgebra.coe_normalizerToFlat_apply, L.tgtPullbackQuot_mk hu₂,
               L.kerSrcSupKerTgtSubalgebra.mk_mem_flatQuotient_iff]
           exact hu₂N⟩ : L.kerSrcSupKerTgtSubalgebra.flatQuotient) =
        L.kerSrcSupKerTgtSubalgebra.normalizerToFlat ⟨u₂, hu₂N⟩ :=
      Subtype.ext (L.tgtPullbackQuot_mk hu₂)
    have hu12 : L.IsTgtRelated (L.arrowFun ⁅u₁, u₂⁆) (L.baseFun ⁅X₁.1, X₂.1⁆) :=
      L.tgt_related_lie hu₁ hu₂
    apply Subtype.ext
    rw [L.coreImageSubalgebra.lie_normalizerToFlat]
    dsimp only
    rw [L.coreImageSubalgebra.coe_normalizerToFlat_apply, LieSubalgebra.coe_bracket,
      L.tgtPullbackQuot_mk hu12, h1, h2, L.kerSrcSupKerTgtSubalgebra.lie_normalizerToFlat]
    rfl

/-- Underlying quotient value of `L.tgtPullbackFlat`. -/
@[simp] theorem coe_tgtPullbackFlat_apply (q : L.coreImageSubalgebra.flatQuotient) :
    (L.tgtPullbackFlat q : L.kerSrcSupKerTgtSubalgebra.bottQuotient) = L.tgtPullbackQuot q.1 := rfl

/-- `L.tgtPullbackFlat` is injective. -/
theorem tgtPullbackFlat_injective : Function.Injective L.tgtPullbackFlat :=
  fun _ _ h ↦ Subtype.ext (L.tgtPullbackQuot_injective (congrArg Subtype.val h))

/-- Normalizer criterion for basic sections: if every admissible core-image section `Y` admits an
admissible arrow section `w` with `src ∘ w = 0` and `tgt ∘ w = Y`, then every section `X` with
`srcPullbackQuot (mk X) = tgtPullbackQuot (mk X)` normalizes `L.coreImageSubalgebra`. -/
theorem mem_normalizer_coreImage_of_srcPullbackQuot_eq_tgtPullbackQuot
    (hcore : ∀ Y : L.coreImageSubalgebra,
      ∃ w : L.ArrowSections, L.IsSrcRelated (L.arrowFun w) 0 ∧
        L.IsTgtRelated (L.arrowFun w) (L.baseFun Y.1))
    {X : L.BaseSections}
    (hbas : L.srcPullbackQuot (LieSubmodule.Quotient.mk X) =
      L.tgtPullbackQuot (LieSubmodule.Quotient.mk X)) :
    X ∈ L.coreImageSubalgebra.normalizer := by
  rw [L.coreImageSubalgebra.mem_normalizer_iff']
  intro Y hY
  obtain ⟨w, hwsrc, hwtgt⟩ := hcore ⟨Y, hY⟩
  obtain ⟨u, husrc⟩ := L.exists_src_related_base X
  obtain ⟨v, hvtgt⟩ := L.exists_tgt_related X
  rw [L.srcPullbackQuot_mk husrc, L.tgtPullbackQuot_mk hvtgt, Submodule.Quotient.eq] at hbas
  have hwK : w ∈ L.kerSrcSupKerTgtSubalgebra :=
    fun g ↦ Submodule.mem_sup_left (LinearMap.mem_ker.mpr (hwsrc g))
  have hdiff : ⁅w, u - v⁆ ∈ L.kerSrcSupKerTgtSubalgebra :=
    L.kerSrcSupKerTgtSubalgebra.lie_mem hwK hbas
  have hwu : ⁅w, u⁆ ∈ L.kerSrcSupKerTgtSubalgebra := fun g ↦
    Submodule.mem_sup_left (LinearMap.mem_ker.mpr (by
      have h := L.src_related_lie (u₁ := w.val) (u₂ := u.val) (X₁ := 0) (X₂ := X.val)
        hwsrc husrc g
      rw [L.arrowFun_lie]; simpa using h))
  have hwv : ⁅w, v⁆ ∈ L.kerSrcSupKerTgtSubalgebra := by
    have heq : ⁅w, v⁆ = ⁅w, u⁆ - ⁅w, u - v⁆ := by rw [lie_sub, sub_sub_cancel]
    rw [heq]; intro x y g
    exact L.kerSrcSupKerTgtSubalgebra.sub_mem hwu hdiff g
  intro x
  have h1 := hwv (𝟙 x)
  rw [← L.comap_range_coreAnchor_tgt (𝟙 x), Submodule.mem_comap, L.arrowFun_lie,
    L.tgt_related_lie hwtgt hvtgt (𝟙 x)] at h1
  exact h1

end BottPullbacks

end LAGroupoid

/-! ### Morphisms and LA-Morita maps -/

namespace VBGroupoid.Hom

variable {R : Type*} [CommRing R]
  {M₁ : Type u₁} [Groupoid.{v₁} M₁] {M₂ : Type u₂} [Groupoid.{v₂} M₂]
  {E₁ : M₁ → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module R (E₁ x)]
  {V₁ : ∀ {x y : M₁}, (x ⟶ y) → Type*}
  [∀ {x y} (g : x ⟶ y), AddCommGroup (V₁ g)] [∀ {x y} (g : x ⟶ y), Module R (V₁ g)]
  {E₂ : M₂ → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module R (E₂ x)]
  {V₂ : ∀ {x y : M₂}, (x ⟶ y) → Type*}
  [∀ {x y} (g : x ⟶ y), AddCommGroup (V₂ g)] [∀ {x y} (g : x ⟶ y), Module R (V₂ g)]
  {VBG₁ : VBGroupoid R M₁ E₁ V₁} {VBG₂ : VBGroupoid R M₂ E₂ V₂}

/-- A base section `X` of `VBG₁` is `Φ`-related to a base section `Y` of `VBG₂` when
`Φ.baseMap x (X x) = Y (Φ.toFunctor.obj x)` for all `x : M₁`. -/
def IsBaseRelated (Φ : VBG₁.Hom VBG₂) (X : ∀ x : M₁, E₁ x) (Y : ∀ y : M₂, E₂ y) : Prop :=
  ∀ x : M₁, Φ.baseMap x (X x) = Y (Φ.toFunctor.obj x)

/-- An arrow section `u` of `VBG₁` is `Φ`-related to an arrow section `v` of `VBG₂` when
`Φ.arrowMap g (u x y g) = v (F x) (F y) (F g)` for all arrows `g : x ⟶ y` of `M₁`. -/
def IsArrowRelated (Φ : VBG₁.Hom VBG₂) (u : ∀ (x y : M₁) (g : x ⟶ y), V₁ g)
    (v : ∀ (x y : M₂) (g : x ⟶ y), V₂ g) : Prop :=
  ∀ {x y : M₁} (g : x ⟶ y), Φ.arrowMap g (u x y g) = v _ _ (Φ.toFunctor.map g)

end VBGroupoid.Hom

namespace LAGroupoid

section Morphisms

variable {R : Type*} [CommRing R]
  {M₁ : Type u₁} [Groupoid.{v₁} M₁] {M₂ : Type u₂} [Groupoid.{v₂} M₂]
  {E₁ : M₁ → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module R (E₁ x)]
  {V₁ : ∀ {x y : M₁}, (x ⟶ y) → Type*}
  [∀ {x y} (g : x ⟶ y), AddCommGroup (V₁ g)] [∀ {x y} (g : x ⟶ y), Module R (V₁ g)]
  {secE₁ : Submodule R (∀ x : M₁, E₁ x)}
  {secV₁ : Submodule R (∀ (x y : M₁) (g : x ⟶ y), V₁ g)}
  {E₂ : M₂ → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module R (E₂ x)]
  {V₂ : ∀ {x y : M₂}, (x ⟶ y) → Type*}
  [∀ {x y} (g : x ⟶ y), AddCommGroup (V₂ g)] [∀ {x y} (g : x ⟶ y), Module R (V₂ g)]
  {secE₂ : Submodule R (∀ x : M₂, E₂ x)}
  {secV₂ : Submodule R (∀ (x y : M₂) (g : x ⟶ y), V₂ g)}

/-- A morphism of $\mathcal{LA}$-groupoids extending a `VBGroupoid.Hom` with Lie-bracket
compatibility on `baseMap`-related base sections and `arrowMap`-related arrow sections. -/
structure Hom (L₁ : LAGroupoid R M₁ E₁ V₁ secE₁ secV₁)
    (L₂ : LAGroupoid R M₂ E₂ V₂ secE₂ secV₂)
    extends L₁.toVBGroupoid.Hom L₂.toVBGroupoid where
  /-- Compatibility of `baseMap` with the Lie brackets on `secE₁` and `secE₂`. -/
  base_related_lie : ∀ {X₁ X₂ : secE₁} {Y₁ Y₂ : secE₂},
    toHom.IsBaseRelated X₁.1 Y₁.1 → toHom.IsBaseRelated X₂.1 Y₂.1 →
      toHom.IsBaseRelated (L₁.bracketE X₁ X₂).1 (L₂.bracketE Y₁ Y₂).1
  /-- Compatibility of `arrowMap` with the Lie brackets on `secV₁` and `secV₂`. -/
  arrow_related_lie : ∀ {u₁ u₂ : secV₁} {v₁ v₂ : secV₂},
    toHom.IsArrowRelated u₁.1 v₁.1 → toHom.IsArrowRelated u₂.1 v₂.1 →
      toHom.IsArrowRelated (L₁.bracketV u₁ u₂).1 (L₂.bracketV v₁ v₂).1

namespace Hom

/-- The identity $\mathcal{LA}$-groupoid morphism. -/
def id (L : LAGroupoid R M₁ E₁ V₁ secE₁ secV₁) : L.Hom L where
  toHom := VBGroupoid.Hom.id L.toVBGroupoid
  base_related_lie {X₁ X₂ Y₁ Y₂} h₁ h₂ x := by
    have heq₁ : X₁ = Y₁ := Subtype.ext (funext h₁)
    have heq₂ : X₂ = Y₂ := Subtype.ext (funext h₂)
    rw [heq₁, heq₂]; rfl
  arrow_related_lie {u₁ u₂ v₁ v₂} h₁ h₂ {x y} g := by
    have heq₁ : u₁ = v₁ := Subtype.ext (by funext a b k; exact h₁ k)
    have heq₂ : u₂ = v₂ := Subtype.ext (by funext a b k; exact h₂ k)
    rw [heq₁, heq₂]; rfl

/-- Underlying VB-groupoid morphism of `Hom.id L`. -/
@[simp] theorem id_toHom (L : LAGroupoid R M₁ E₁ V₁ secE₁ secV₁) :
    (Hom.id L).toHom = VBGroupoid.Hom.id L.toVBGroupoid := rfl

section Comp

variable {M₃ : Type u₃} [Groupoid.{v₃} M₃]
  {E₃ : M₃ → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module R (E₃ x)]
  {V₃ : ∀ {x y : M₃}, (x ⟶ y) → Type*}
  [∀ {x y} (g : x ⟶ y), AddCommGroup (V₃ g)] [∀ {x y} (g : x ⟶ y), Module R (V₃ g)]
  {secE₃ : Submodule R (∀ x : M₃, E₃ x)}
  {secV₃ : Submodule R (∀ (x y : M₃) (g : x ⟶ y), V₃ g)}
  {L₁ : LAGroupoid R M₁ E₁ V₁ secE₁ secV₁} {L₂ : LAGroupoid R M₂ E₂ V₂ secE₂ secV₂}
  {L₃ : LAGroupoid R M₃ E₃ V₃ secE₃ secV₃}

/-- Composition of $\mathcal{LA}$-groupoid morphisms whenever composite-related admissible sections
factor through intermediate admissible sections of `L₂`. -/
def comp (Ψ : L₂.Hom L₃) (Φ : L₁.Hom L₂)
    (hBase : ∀ {X : secE₁} {Z : secE₃}, (Ψ.toHom.comp Φ.toHom).IsBaseRelated X.1 Z.1 →
      ∃ Y : secE₂, Φ.toHom.IsBaseRelated X.1 Y.1 ∧ Ψ.toHom.IsBaseRelated Y.1 Z.1)
    (hArrow : ∀ {u : secV₁} {w : secV₃}, (Ψ.toHom.comp Φ.toHom).IsArrowRelated u.1 w.1 →
      ∃ v : secV₂, Φ.toHom.IsArrowRelated u.1 v.1 ∧ Ψ.toHom.IsArrowRelated v.1 w.1) :
    L₁.Hom L₃ where
  toHom := Ψ.toHom.comp Φ.toHom
  base_related_lie {X₁ X₂ _ _} h₁ h₂ x := by
    obtain ⟨Y₁, hX₁, hZ₁⟩ := hBase h₁; obtain ⟨Y₂, hX₂, hZ₂⟩ := hBase h₂
    change Ψ.baseMap (Φ.toFunctor.obj x) (Φ.baseMap x ((L₁.bracketE X₁ X₂).1 x)) = _
    rw [Φ.base_related_lie hX₁ hX₂ x, Ψ.base_related_lie hZ₁ hZ₂ (Φ.toFunctor.obj x)]; rfl
  arrow_related_lie {u₁ u₂ _ _} h₁ h₂ {x y} g := by
    obtain ⟨v₁, hu₁, hw₁⟩ := hArrow h₁; obtain ⟨v₂, hu₂, hw₂⟩ := hArrow h₂
    change Ψ.arrowMap (Φ.toFunctor.map g) (Φ.arrowMap g ((L₁.bracketV u₁ u₂).1 x y g)) = _
    rw [Φ.arrow_related_lie hu₁ hu₂ g, Ψ.arrow_related_lie hw₁ hw₂ (Φ.toFunctor.map g)]; rfl

/-- Underlying VB-groupoid morphism of `Hom.comp`. -/
@[simp] theorem comp_toHom (Ψ : L₂.Hom L₃) (Φ : L₁.Hom L₂) (hBase) (hArrow) :
    (Hom.comp Ψ Φ hBase hArrow).toHom = Ψ.toHom.comp Φ.toHom := rfl

end Comp

/-- An $\mathcal{LA}$-Morita morphism is an $\mathcal{LA}$-groupoid morphism whose underlying
VB-groupoid morphism is VB-Morita and which lifts `sideRep`-invariant admissible base sections
along `baseMap`. -/
structure IsMorita {L₁ : LAGroupoid R M₁ E₁ V₁ secE₁ secV₁}
    {L₂ : LAGroupoid R M₂ E₂ V₂ secE₂ secV₂} (Φ : L₁.Hom L₂) : Prop
    extends Φ.toHom.IsMorita where
  /-- Every `sideRep`-invariant admissible base section of `L₂` lifts to a `Φ`-related admissible
  base section of `L₁`. -/
  exists_base_related_of_invariant :
    ∀ Y : secE₂, (∀ {x y : M₂} (g : x ⟶ y),
      L₂.sideRep g (Submodule.Quotient.mk (Y.1 x)) = Submodule.Quotient.mk (Y.1 y)) →
      ∃ X : secE₁, Φ.toHom.IsBaseRelated X.1 Y.1

namespace IsMorita

/-- The identity $\mathcal{LA}$-groupoid morphism is $\mathcal{LA}$-Morita. -/
theorem id (L : LAGroupoid R M₁ E₁ V₁ secE₁ secV₁) : (Hom.id L).IsMorita where
  toIsMorita := VBGroupoid.Hom.IsMorita.id L.toVBGroupoid
  exists_base_related_of_invariant Y _ := ⟨Y, fun _ ↦ rfl⟩

/-- Composition of $\mathcal{LA}$-Morita morphisms is $\mathcal{LA}$-Morita. -/
theorem comp {M₃ : Type u₃} [Groupoid.{v₃} M₃]
    {E₃ : M₃ → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module R (E₃ x)]
    {V₃ : ∀ {x y : M₃}, (x ⟶ y) → Type*}
    [∀ {x y} (g : x ⟶ y), AddCommGroup (V₃ g)] [∀ {x y} (g : x ⟶ y), Module R (V₃ g)]
    {secE₃ : Submodule R (∀ x : M₃, E₃ x)}
    {secV₃ : Submodule R (∀ (x y : M₃) (g : x ⟶ y), V₃ g)}
    {L₁ : LAGroupoid R M₁ E₁ V₁ secE₁ secV₁} {L₂ : LAGroupoid R M₂ E₂ V₂ secE₂ secV₂}
    {L₃ : LAGroupoid R M₃ E₃ V₃ secE₃ secV₃} {Φ : L₁.Hom L₂} {Ψ : L₂.Hom L₃}
    (hBase) (hArrow) (hΨ : Ψ.IsMorita) (hΦ : Φ.IsMorita) :
    (Hom.comp Ψ Φ hBase hArrow).IsMorita where
  toIsMorita := hΨ.toIsMorita.comp hΦ.toIsMorita
  exists_base_related_of_invariant Z hZ := by
    obtain ⟨Y, hYZ⟩ := hΨ.exists_base_related_of_invariant Z hZ
    have hYinv : ∀ {x y : M₂} (g : x ⟶ y),
        L₂.sideRep g (Submodule.Quotient.mk (Y.1 x)) = Submodule.Quotient.mk (Y.1 y) := by
      intro x y g
      apply (hΨ.bijective_cokerCoreAnchorMap y).1
      rw [Ψ.toHom.cokerCoreAnchorMap_sideRep g, VBGroupoid.Hom.cokerCoreAnchorMap_mk,
        VBGroupoid.Hom.cokerCoreAnchorMap_mk, hYZ x, hYZ y]
      exact hZ (Ψ.toFunctor.map g)
    obtain ⟨X, hXY⟩ := hΦ.exists_base_related_of_invariant Y hYinv
    exact ⟨X, fun x ↦ by
      change Ψ.baseMap (Φ.toFunctor.obj x) (Φ.baseMap x (X.1 x)) = _
      rw [hXY x, hYZ (Φ.toFunctor.obj x)]; rfl⟩

end IsMorita

end Hom

end Morphisms

/-! ### Canonical constructors and nontrivial witnesses -/

section ActionConstructor

variable {R : Type*} [CommRing R] {M : Type u} [Groupoid.{v} M]
  {E : M → Type*} [∀ x, LieRing (E x)] [∀ x, LieAlgebra R (E x)]

/-- The action $\mathcal{LA}$-groupoid `G ⋉ E ⇉ E` of a groupoid representation by Lie algebra
equivalences `ρ`, with trivial core and all base and arrow sections admissible. -/
def action (ρ : ∀ {x y : M}, (x ⟶ y) → E x ≃ₗ⁅R⁆ E y)
    (ρ_id : ∀ x : M, ρ (𝟙 x) = LieEquiv.refl)
    (ρ_comp : ∀ {x y z : M} (g : x ⟶ y) (h : y ⟶ z) (e : E x), ρ (g ≫ h) e = ρ h (ρ g e)) :
    LAGroupoid R M E (fun {x _} _ ↦ E x)
      (⊤ : Submodule R (∀ x : M, E x))
      (⊤ : Submodule R (∀ (x y : M) (_ : x ⟶ y), E x)) where
  toVBGroupoid := VBGroupoid.action (fun g ↦ (ρ g).toLinearEquiv)
    (fun x ↦ by ext e; simp [ρ_id x]) ρ_comp
  bracketE := LinearMap.mk₂ R (fun x y ↦ ⟨⁅x.1, y.1⁆, trivial⟩)
    (fun _ _ _ ↦ Subtype.ext (add_lie _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_lie _ _ _))
    (fun _ _ _ ↦ Subtype.ext (lie_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (lie_smul _ _ _))
  bracketE_self _ := Subtype.ext (lie_self _)
  leibnizE _ _ _ := Subtype.ext (leibniz_lie _ _ _)
  bracketV := LinearMap.mk₂ R (fun u v ↦ ⟨⁅u.1, v.1⁆, trivial⟩)
    (fun _ _ _ ↦ Subtype.ext (add_lie _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_lie _ _ _))
    (fun _ _ _ ↦ Subtype.ext (lie_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (lie_smul _ _ _))
  bracketV_self _ := Subtype.ext (lie_self _)
  leibnizV _ _ _ := Subtype.ext (leibniz_lie _ _ _)
  inv_mem_secV _ := trivial
  src_id_mem_secE _ := trivial
  exists_src_related X := ⟨⟨fun x _ _ ↦ X.1 x, trivial⟩, fun _ ↦ rfl⟩
  src_related_lie {u₁ u₂ X₁ X₂} h₁ h₂ {x y} g := by
    have e₁ : u₁.1 x y g = X₁.1 x := h₁ g
    have e₂ : u₂.1 x y g = X₂.1 x := h₂ g
    change ⁅u₁.1 x y g, u₂.1 x y g⁆ = ⁅X₁.1 x, X₂.1 x⁆
    rw [e₁, e₂]
  tgt_related_lie {u₁ u₂ X₁ X₂} h₁ h₂ {x y} g := by
    have e₁ : ρ g (u₁.1 x y g) = X₁.1 y := h₁ g
    have e₂ : ρ g (u₂.1 x y g) = X₂.1 y := h₂ g
    change ρ g ⁅u₁.1 x y g, u₂.1 x y g⁆ = ⁅X₁.1 y, X₂.1 y⁆
    rw [(ρ g).map_lie, e₁, e₂]
  mul_related_lie {u₁ v₁ w₁ u₂ v₂ w₂} h₁ h₂ {x y z} g h := by
    obtain ⟨hc₁, heq₁⟩ := h₁ g h; obtain ⟨hc₂, heq₂⟩ := h₂ g h
    refine ⟨?_, ?_⟩
    · change ρ g ⁅u₁.1 x y g, u₂.1 x y g⁆ = ⁅v₁.1 y z h, v₂.1 y z h⁆
      rw [(ρ g).map_lie]; exact congrArg₂ Bracket.bracket hc₁ hc₂
    · change ⁅w₁.1 x z (g ≫ h), w₂.1 x z (g ≫ h)⁆ = ⁅u₁.1 x y g, u₂.1 x y g⁆
      exact congrArg₂ Bracket.bracket heq₁ heq₂
  coreImage_lie_mem {X₁ X₂} h₁ h₂ x := by
    rcases h₁ x with ⟨c₁, hc₁⟩; rcases h₂ x with ⟨c₂, hc₂⟩
    have hx₁ : X₁.1 x = 0 := by
      rw [← hc₁]; change ρ (𝟙 x) c₁.1 = 0
      rw [show c₁.1 = 0 from c₁.2, map_zero]
    have hx₂ : X₂.1 x = 0 := by
      rw [← hc₂]; change ρ (𝟙 x) c₂.1 = 0
      rw [show c₂.1 = 0 from c₂.2, map_zero]
    change ⁅X₁.1 x, X₂.1 x⁆ ∈ _
    rw [hx₁, hx₂, lie_zero]; exact Submodule.zero_mem _
  kerSrcSupKerTgt_lie_mem {u₁ u₂} h₁ h₂ {x y} g := by
    have hbot : LinearMap.ker (LinearMap.id : E x →ₗ[R] E x) ⊔
        LinearMap.ker (ρ g).toLinearEquiv.toLinearMap = ⊥ := by
      rw [LinearMap.ker_id, bot_sup_eq, LinearEquiv.ker]
    have hu₁ : u₁.1 x y g = 0 := (Submodule.mem_bot R).mp (hbot ▸ h₁ g)
    have hu₂ : u₂.1 x y g = 0 := (Submodule.mem_bot R).mp (hbot ▸ h₂ g)
    change ⁅u₁.1 x y g, u₂.1 x y g⁆ ∈ _
    rw [hu₁, hu₂, lie_zero]; exact Submodule.zero_mem _
  src_normalizer_compat {w u _} hw _ _ {x y} g := by
    have hbot : LinearMap.ker (LinearMap.id : E x →ₗ[R] E x) ⊔
        LinearMap.ker (ρ g).toLinearEquiv.toLinearMap = ⊥ := by
      rw [LinearMap.ker_id, bot_sup_eq, LinearEquiv.ker]
    have hw0 : w.1 x y g = 0 := (Submodule.mem_bot R).mp (hbot ▸ hw g)
    change ⁅w.1 x y g, u.1 x y g⁆ ∈ _
    rw [hw0, zero_lie]; exact Submodule.zero_mem _
  tgt_normalizer_compat {w u _} hw _ _ {x y} g := by
    have hbot : LinearMap.ker (LinearMap.id : E x →ₗ[R] E x) ⊔
        LinearMap.ker (ρ g).toLinearEquiv.toLinearMap = ⊥ := by
      rw [LinearMap.ker_id, bot_sup_eq, LinearEquiv.ker]
    have hw0 : w.1 x y g = 0 := (Submodule.mem_bot R).mp (hbot ▸ hw g)
    change ⁅w.1 x y g, u.1 x y g⁆ ∈ _
    rw [hw0, zero_lie]; exact Submodule.zero_mem _

end ActionConstructor

section PairConstructor

variable (R : Type*) [CommRing R] {M : Type u}
  (E : M → Type*) [∀ x, LieRing (E x)] [∀ x, LieAlgebra R (E x)]

/-- The pair $\mathcal{LA}$-groupoid over `PairGroupoid M` for a family of `R`-Lie algebras `E`,
with bijective core-anchor and all base and arrow sections admissible. -/
def pair :
    LAGroupoid R (PairGroupoid M) (fun x ↦ E x.val) (fun {x y} _ ↦ E x.val × E y.val)
      (⊤ : Submodule R (∀ x : PairGroupoid M, E x.val))
      (⊤ : Submodule R (∀ (x y : PairGroupoid M) (_ : x ⟶ y), E x.val × E y.val)) where
  toVBGroupoid := VBGroupoid.pair R E
  bracketE := LinearMap.mk₂ R (fun x y ↦ ⟨⁅x.1, y.1⁆, trivial⟩)
    (fun _ _ _ ↦ Subtype.ext (add_lie _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_lie _ _ _))
    (fun _ _ _ ↦ Subtype.ext (lie_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (lie_smul _ _ _))
  bracketE_self _ := Subtype.ext (lie_self _)
  leibnizE _ _ _ := Subtype.ext (leibniz_lie _ _ _)
  bracketV := LinearMap.mk₂ R (fun u v ↦ ⟨⁅u.1, v.1⁆, trivial⟩)
    (fun _ _ _ ↦ Subtype.ext (add_lie _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_lie _ _ _))
    (fun _ _ _ ↦ Subtype.ext (lie_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (lie_smul _ _ _))
  bracketV_self _ := Subtype.ext (lie_self _)
  leibnizV _ _ _ := Subtype.ext (leibniz_lie _ _ _)
  inv_mem_secV _ := trivial
  src_id_mem_secE _ := trivial
  exists_src_related X := ⟨⟨fun x _ _ ↦ (X.1 x, 0), trivial⟩, fun _ ↦ rfl⟩
  src_related_lie {u₁ u₂ X₁ X₂} h₁ h₂ {x y} g :=
    congrArg₂ Bracket.bracket (h₁ g) (h₂ g)
  tgt_related_lie {u₁ u₂ X₁ X₂} h₁ h₂ {x y} g :=
    congrArg₂ Bracket.bracket (h₁ g) (h₂ g)
  mul_related_lie {u₁ v₁ w₁ u₂ v₂ w₂} h₁ h₂ {x y z} g h := by
    obtain ⟨hc₁, heq₁⟩ := h₁ g h; obtain ⟨hc₂, heq₂⟩ := h₂ g h
    refine ⟨congrArg₂ Bracket.bracket hc₁ hc₂, Prod.ext ?_ ?_⟩
    · exact congrArg₂ Bracket.bracket (congrArg Prod.fst heq₁) (congrArg Prod.fst heq₂)
    · exact congrArg₂ Bracket.bracket (congrArg Prod.snd heq₁) (congrArg Prod.snd heq₂)
  coreImage_lie_mem _ _ x :=
    ((VBGroupoid.pair_coreAnchor_bijective R E x).2 _).imp fun _ h ↦ h
  kerSrcSupKerTgt_lie_mem {u₁ u₂} _ _ {x y} g :=
    Submodule.mem_sup.mpr ⟨(0, ⁅(u₁.1 x y g).2, (u₂.1 x y g).2⁆), rfl,
      (⁅(u₁.1 x y g).1, (u₂.1 x y g).1⁆, 0), rfl, Prod.ext (zero_add _) (add_zero _)⟩
  src_normalizer_compat {w u _} _ _ _ {x y} g :=
    Submodule.mem_sup.mpr ⟨(0, ⁅(w.1 x y g).2, (u.1 x y g).2⁆), rfl,
      (⁅(w.1 x y g).1, (u.1 x y g).1⁆, 0), rfl, Prod.ext (zero_add _) (add_zero _)⟩
  tgt_normalizer_compat {w u _} _ _ _ {x y} g :=
    Submodule.mem_sup.mpr ⟨(0, ⁅(w.1 x y g).2, (u.1 x y g).2⁆), rfl,
      (⁅(w.1 x y g).1, (u.1 x y g).1⁆, 0), rfl, Prod.ext (zero_add _) (add_zero _)⟩

end PairConstructor

section Witnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, the trivial action
$\mathcal{LA}$-groupoid on `PairGroupoid Bool` with fiber `TauCeti.heisenberg R` has trivial core
and a nontrivial non-abelian Lie algebra of multiplicative sections. -/
theorem exists_action_nontrivial_witness :
    ∃ L : LAGroupoid R (PairGroupoid Bool)
        (fun _ ↦ TauCeti.heisenberg R) (fun _ ↦ TauCeti.heisenberg R)
        (⊤ : Submodule R (∀ _ : PairGroupoid Bool, TauCeti.heisenberg R))
        (⊤ : Submodule R (∀ (x y : PairGroupoid Bool) (_ : x ⟶ y), TauCeti.heisenberg R)),
      (∀ x, L.core x = ⊥) ∧ ∃ ξ₁ ξ₂ : L.multSections, ⁅ξ₁, ξ₂⁆ ≠ 0 := by
  refine ⟨LAGroupoid.action (R := R) (M := PairGroupoid Bool) (E := fun _ ↦ TauCeti.heisenberg R)
      (fun _ ↦ LieEquiv.refl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    fun x ↦ VBGroupoid.action_core_eq_bot _ (fun _ ↦ by ext; rfl) (fun _ _ _ ↦ rfl) x, ?_⟩
  let ξ₁ : (LAGroupoid.action (R := R) (M := PairGroupoid Bool)
      (E := fun _ ↦ TauCeti.heisenberg R) (fun _ ↦ LieEquiv.refl)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).multSections :=
    ⟨⟨⟨fun _ _ _ ↦ TauCeti.heisenbergX R, trivial⟩⟩,
      ⟨⟨⟨fun _ ↦ TauCeti.heisenbergX R, trivial⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  let ξ₂ : (LAGroupoid.action (R := R) (M := PairGroupoid Bool)
      (E := fun _ ↦ TauCeti.heisenberg R) (fun _ ↦ LieEquiv.refl)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).multSections :=
    ⟨⟨⟨fun _ _ _ ↦ TauCeti.heisenbergY R, trivial⟩⟩,
      ⟨⟨⟨fun _ ↦ TauCeti.heisenbergY R, trivial⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  refine ⟨ξ₁, ξ₂, fun h ↦ ?_⟩
  have hz : (⁅TauCeti.heisenbergX R, TauCeti.heisenbergY R⁆ : TauCeti.heisenberg R) = 0 :=
    congrFun (congrFun (congrFun (congrArg
      (fun u : (LAGroupoid.action (R := R) (M := PairGroupoid Bool)
        (E := fun _ ↦ TauCeti.heisenberg R) (fun _ ↦ LieEquiv.refl)
        (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).multSections ↦
        (LAGroupoid.action (R := R) (M := PairGroupoid Bool) (E := fun _ ↦ TauCeti.heisenberg R)
          (fun _ ↦ LieEquiv.refl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).arrowFun u.1)
      h) ⟨true⟩) ⟨true⟩) PUnit.unit
  rw [TauCeti.lie_heisenbergX_heisenbergY] at hz
  exact TauCeti.heisenbergZ_ne_zero hz

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, the pair $\mathcal{LA}$-groupoid
on `PairGroupoid Bool` with fiber `TauCeti.heisenberg R` has bijective core-anchor and a nontrivial
non-abelian Lie algebra of core sections. -/
theorem exists_pair_nontrivial_witness :
    ∃ L : LAGroupoid R (PairGroupoid Bool)
        (fun _ ↦ TauCeti.heisenberg R)
        (fun _ ↦ TauCeti.heisenberg R × TauCeti.heisenberg R)
        (⊤ : Submodule R (∀ _ : PairGroupoid Bool, TauCeti.heisenberg R))
        (⊤ : Submodule R (∀ (x y : PairGroupoid Bool) (_ : x ⟶ y),
          TauCeti.heisenberg R × TauCeti.heisenberg R)),
      (∀ x, Function.Bijective (L.coreAnchor x)) ∧
      ∃ c₁ c₂ : L.coreSections, L.rCoreSectionLieHom c₁ ≠ L.rCoreSectionLieHom c₂ ∧
        ⁅L.rCoreSectionLieHom c₁, L.rCoreSectionLieHom c₂⁆ ≠ 0 := by
  refine ⟨LAGroupoid.pair R (fun (_ : Bool) ↦ TauCeti.heisenberg R),
    fun x ↦ VBGroupoid.pair_coreAnchor_bijective R (fun (_ : Bool) ↦ TauCeti.heisenberg R) x, ?_⟩
  let c₁ : (LAGroupoid.pair R (fun (_ : Bool) ↦ TauCeti.heisenberg R)).coreSections :=
    ⟨fun _ ↦ ⟨(0, TauCeti.heisenbergX R), rfl⟩, trivial⟩
  let c₂ : (LAGroupoid.pair R (fun (_ : Bool) ↦ TauCeti.heisenberg R)).coreSections :=
    ⟨fun _ ↦ ⟨(0, TauCeti.heisenbergY R), rfl⟩, trivial⟩
  refine ⟨c₁, c₂, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun (congrFun (congrFun (congrArg
      (LAGroupoid.pair R (fun (_ : Bool) ↦ TauCeti.heisenberg R)).arrowFun h)
      ⟨true⟩) ⟨true⟩) PUnit.unit
    have hxy : TauCeti.heisenbergX R = TauCeti.heisenbergY R := congrArg Prod.snd h1
    have h0 : ⁅TauCeti.heisenbergX R, TauCeti.heisenbergY R⁆ = 0 := by rw [hxy, lie_self]
    rw [TauCeti.lie_heisenbergX_heisenbergY] at h0
    exact TauCeti.heisenbergZ_ne_zero h0
  · have h1 := congrFun (congrFun (congrFun (congrArg
      (LAGroupoid.pair R (fun (_ : Bool) ↦ TauCeti.heisenberg R)).arrowFun h)
      ⟨true⟩) ⟨true⟩) PUnit.unit
    have hz : (⁅TauCeti.heisenbergX R, TauCeti.heisenbergY R⁆ : TauCeti.heisenberg R) = 0 :=
      congrArg Prod.snd h1
    rw [TauCeti.lie_heisenbergX_heisenbergY] at hz
    exact TauCeti.heisenbergZ_ne_zero hz

end Witnesses

end LAGroupoid
