module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.DecomposableArrangements.BraidArrangement
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.DecomposableArrangements.Holonomy

/-!
# Decomposable Hyperplane Arrangements, the Papadima–Suciu Criterion, and Braid Obstructions

Following Papadima and Suciu (*Comment. Math. Helv.* 81 (2006)), a finite central hyperplane
arrangement `A : Finset (ℙ K (Module.Dual K V))` over a field `K` is called `R`-decomposable
(`PaperLib.Projectivization.IsDecomposable R A`) when the assembled derived holonomy projection
`HolonomyLieAlgebra.derivedHolonomyProj R A` is bijective, decomposing the entire derived global
holonomy Lie algebra `LieAlgebra.derivedSeries R (HolonomyLieAlgebra R A) 1` into the finite
direct sum of local derived holonomy Lie algebras indexed by `multipleRankTwoFlats A` — and hence,
upon choosing basepoints, into a finite direct sum of derived free Lie algebras
(`PaperLib.Projectivization.IsDecomposable.derivedEquivDirectSumFree`).

This module establishes:
1. **Definition and derived Lie algebra equivalences**: `IsDecomposable`, `derivedLieEquiv`, and
   `derivedEquivDirectSumFree`.
2. **The five-way Papadima–Suciu characterization**: equivalence of `IsDecomposable R A`,
   injectivity of `derivedHolonomyProj R A`, surjectivity (and left-inverse identity) of
   `derivedHolonomySection R A`, transverse degree-three bracket vanishing
   `⁅x_M, ⁅x_{H₁}, x_{H₂}⁆⁆ = 0`, and Lie-ideal invariance plus pairwise commutativity of the
   local derived images (`isDecomposable_tfae`).
3. **Persistence under ring homomorphisms**: `IsDecomposable.of_ringHom`,
   `IsDecomposable.of_algebra`, and universality of integral decomposability
   (`IsDecomposable.of_int`).
4. **Apex-transverse, Boolean, pencil, and chordal decomposability**: sufficient combinatorial
   criteria (`isDecomposable_of_apex_transverse`, `isDecomposable_of_multipleRankTwoFlats_eq_empty`,
   `isDecomposable_of_card_multipleRankTwoFlats_le_one`,
   `isDecomposable_of_pairwiseDisjoint_multipleRankTwoFlats`) and non-abelian decomposability of
   the `5`-hyperplane chordal `K₄ \ e` arrangement (`isDecomposable_chordalArrangement`,
   `not_isLieAbelian_holonomy_chordalArrangement`).
5. **Indecomposability of the type `A₃` braid arrangement**: nonvanishing of the transverse
   degree-three bracket (`braidArrangementA3_triple_lie_ne_zero`) and exact dichotomy
   `IsDecomposable R (braidArrangementA3 K) ↔ Subsingleton R`
   (`isDecomposable_braidArrangementA3_iff`).

## Main declarations

* `PaperLib.Projectivization.IsDecomposable`: `R`-decomposability of a central hyperplane
  arrangement `A`.
* `PaperLib.Projectivization.IsDecomposable.derivedLieEquiv`,
  `PaperLib.Projectivization.IsDecomposable.derivedEquivDirectSumFree`,
  `PaperLib.Projectivization.IsDecomposable.derivedSectionLieHom`: canonical derived `R`-Lie
  algebra isomorphisms and Lie homomorphism upgrade of `derivedHolonomySection`.
* `PaperLib.Projectivization.isDecomposable_iff_injective`,
  `PaperLib.Projectivization.isDecomposable_iff_surjective_section`,
  `PaperLib.Projectivization.isDecomposable_iff_section_comp_proj_eq_id`,
  `PaperLib.Projectivization.isDecomposable_iff_lie_lie_eq_zero`,
  `PaperLib.Projectivization.isDecomposable_iff_local_ideals_commute`,
  `PaperLib.Projectivization.isDecomposable_tfae`: the five-way Papadima–Suciu equivalence.
* `PaperLib.Projectivization.IsDecomposable.of_ringHom`,
  `PaperLib.Projectivization.IsDecomposable.of_algebra`,
  `PaperLib.Projectivization.IsDecomposable.of_int`: persistence under ring change.
* `PaperLib.Projectivization.isDecomposable_of_apex_transverse`,
  `PaperLib.Projectivization.isDecomposable_chordalArrangement`,
  `PaperLib.Projectivization.not_isLieAbelian_holonomy_chordalArrangement`: apex-transverse
  criterion and chordal `K₄ \ e` arrangement.
* `PaperLib.Projectivization.braidArrangementA3_triple_lie_ne_zero`,
  `PaperLib.Projectivization.not_isDecomposable_braidArrangementA3`,
  `PaperLib.Projectivization.isDecomposable_braidArrangementA3_iff`: degree-three holonomy
  obstruction on `braidArrangementA3 K`.
-/

public section

noncomputable section

namespace PaperLib.Projectivization

open scoped LinearAlgebra.Projectivization DirectSum
open PaperLib.LieAlgebra

private def directSumLieEquivCongr {R ι : Type*} [CommRing R] [Fintype ι]
    {L₁ L₂ : ι → Type*} [∀ i, LieRing (L₁ i)] [∀ i, LieAlgebra R (L₁ i)]
    [∀ i, LieRing (L₂ i)] [∀ i, LieAlgebra R (L₂ i)]
    (e : ∀ i, L₁ i ≃ₗ⁅R⁆ L₂ i) :
    (⨁ i, L₁ i) ≃ₗ⁅R⁆ ⨁ i, L₂ i where
  toFun x := DFinsupp.equivFunOnFintype.symm fun i ↦ e i (x i)
  invFun y := DFinsupp.equivFunOnFintype.symm fun i ↦ (e i).symm (y i)
  map_add' x y := DFinsupp.ext fun i ↦ (e i).map_add (x i) (y i)
  map_smul' c x := DFinsupp.ext fun i ↦ (e i).map_smul c (x i)
  map_lie' {x y} := DFinsupp.ext fun i ↦ (e i).map_lie (x i) (y i)
  left_inv x := DFinsupp.ext fun i ↦ (e i).symm_apply_apply (x i)
  right_inv y := DFinsupp.ext fun i ↦ (e i).apply_symm_apply (y i)

/-! ### Part 1: Decomposable arrangements and derived Lie algebra equivalences -/

section Definition

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A finite central hyperplane arrangement `A` is `R`-decomposable if the assembled derived
holonomy projection `HolonomyLieAlgebra.derivedHolonomyProj R A` is bijective. -/
def IsDecomposable (R : Type*) [CommRing R] (A : Finset (ℙ K (Module.Dual K V))) : Prop :=
  Function.Bijective (HolonomyLieAlgebra.derivedHolonomyProj R A)

/-- Definitional unfolding of `Projectivization.IsDecomposable`. -/
lemma isDecomposable_def (R : Type*) [CommRing R] (A : Finset (ℙ K (Module.Dual K V))) :
    IsDecomposable R A = Function.Bijective (HolonomyLieAlgebra.derivedHolonomyProj R A) := by
  rfl

/-- An arrangement `A` is `R`-decomposable if and only if
`HolonomyLieAlgebra.derivedHolonomyProj R A` is bijective. -/
@[grind =]
theorem isDecomposable_iff {R : Type*} [CommRing R] {A : Finset (ℙ K (Module.Dual K V))} :
    IsDecomposable R A ↔ Function.Bijective (HolonomyLieAlgebra.derivedHolonomyProj R A) := by
  rfl

/-- Canonical `R`-Lie algebra isomorphism from the global derived holonomy Lie algebra onto the
direct sum of local derived holonomy Lie algebras for an `R`-decomposable arrangement. -/
def IsDecomposable.derivedLieEquiv {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A) :
    LieAlgebra.derivedSeries R (HolonomyLieAlgebra R A) 1 ≃ₗ⁅R⁆
      ⨁ X : multipleRankTwoFlats A,
        LieAlgebra.derivedSeries R
          (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1 :=
  LieEquiv.ofBijective (HolonomyLieAlgebra.derivedHolonomyProj R A) h

/-- Evaluation of `h.derivedLieEquiv` via `HolonomyLieAlgebra.derivedHolonomyProj`. -/
@[simp]
theorem IsDecomposable.derivedLieEquiv_apply {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A)
    (u : LieAlgebra.derivedSeries R (HolonomyLieAlgebra R A) 1) :
    h.derivedLieEquiv u = HolonomyLieAlgebra.derivedHolonomyProj R A u := by
  rfl

/-- Evaluation of `h.derivedLieEquiv.symm` via `HolonomyLieAlgebra.derivedHolonomySection`. -/
@[simp]
theorem IsDecomposable.derivedLieEquiv_symm_apply {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A)
    (w : ⨁ X : multipleRankTwoFlats A,
      LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1) :
    h.derivedLieEquiv.symm w = HolonomyLieAlgebra.derivedHolonomySection R A w := by
  apply h.derivedLieEquiv.injective
  change h.derivedLieEquiv (h.derivedLieEquiv.symm w) =
    h.derivedLieEquiv (HolonomyLieAlgebra.derivedHolonomySection R A w)
  rw [LieEquiv.apply_symm_apply, derivedLieEquiv_apply,
    HolonomyLieAlgebra.derivedHolonomyProj_section_apply]

/-- Choosing a basepoint `basepoint X ∈ localizedArrangement A X.1` on each multiple rank-two flat
`X` of an `R`-decomposable arrangement `A` yields an `R`-Lie algebra isomorphism between the
global derived holonomy Lie algebra and the direct sum of derived free Lie algebras on the
remaining hyperplanes `{H : localizedArrangement A X.1 // H ≠ basepoint X}`. -/
def IsDecomposable.derivedEquivDirectSumFree {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A)
    (basepoint : (X : multipleRankTwoFlats A) → localizedArrangement A X.1) :
    LieAlgebra.derivedSeries R (HolonomyLieAlgebra R A) 1 ≃ₗ⁅R⁆
      ⨁ X : multipleRankTwoFlats A,
        LieAlgebra.derivedSeries R
          (FreeLieAlgebra R {H : localizedArrangement A X.1 // H ≠ basepoint X}) 1 :=
  h.derivedLieEquiv.trans <|
    directSumLieEquivCongr fun X ↦ LocalHolonomyLieAlgebra.derivedEquivFree R (basepoint X)

/-- Coordinate evaluation of `h.derivedEquivDirectSumFree basepoint` on flat `X`. -/
@[simp]
theorem IsDecomposable.derivedEquivDirectSumFree_apply {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A)
    (basepoint : (X : multipleRankTwoFlats A) → localizedArrangement A X.1)
    (u : LieAlgebra.derivedSeries R (HolonomyLieAlgebra R A) 1)
    (X : multipleRankTwoFlats A) :
    h.derivedEquivDirectSumFree basepoint u X =
      LocalHolonomyLieAlgebra.derivedEquivFree R (basepoint X)
        (HolonomyLieAlgebra.derivedHolonomyProj R A u X) := by
  rfl

/-- Explicit sum formula for `(h.derivedEquivDirectSumFree basepoint).symm w`. -/
@[simp]
theorem IsDecomposable.derivedEquivDirectSumFree_symm_apply {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A)
    (basepoint : (X : multipleRankTwoFlats A) → localizedArrangement A X.1)
    (w : ⨁ X : multipleRankTwoFlats A,
      LieAlgebra.derivedSeries R
        (FreeLieAlgebra R {H : localizedArrangement A X.1 // H ≠ basepoint X}) 1) :
    (h.derivedEquivDirectSumFree basepoint).symm w =
      ∑ X : multipleRankTwoFlats A,
        HolonomyLieAlgebra.derivedLocalizationIncl R A
          (multipleRankTwoFlats_subset_rankTwoFlats A X.2)
          ((LocalHolonomyLieAlgebra.derivedEquivFree R (basepoint X)).symm (w X)) := by
  change h.derivedLieEquiv.symm
      (DFinsupp.equivFunOnFintype.symm fun X ↦
        (LocalHolonomyLieAlgebra.derivedEquivFree R (basepoint X)).symm (w X)) = _
  rw [h.derivedLieEquiv_symm_apply, HolonomyLieAlgebra.derivedHolonomySection_apply]
  exact Finset.sum_congr rfl fun X _ ↦ rfl

/-- Evaluating `(h.derivedEquivDirectSumFree basepoint).symm` on `DirectSum.of _ X y` recovers
the local derived inclusion of `(LocalHolonomyLieAlgebra.derivedEquivFree R _).symm y`. -/
theorem IsDecomposable.derivedEquivDirectSumFree_symm_of {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A)
    (basepoint : (X : multipleRankTwoFlats A) → localizedArrangement A X.1)
    [DecidableEq (multipleRankTwoFlats A)] (X : multipleRankTwoFlats A)
    (y : LieAlgebra.derivedSeries R
      (FreeLieAlgebra R {H : localizedArrangement A X.1 // H ≠ basepoint X}) 1) :
    (h.derivedEquivDirectSumFree basepoint).symm
        (DirectSum.of
          (fun Y : multipleRankTwoFlats A ↦
            ↥(LieAlgebra.derivedSeries R
              (FreeLieAlgebra R {H : localizedArrangement A Y.1 // H ≠ basepoint Y}) 1))
          X y) =
      HolonomyLieAlgebra.derivedLocalizationIncl R A
        (multipleRankTwoFlats_subset_rankTwoFlats A X.2)
        ((LocalHolonomyLieAlgebra.derivedEquivFree R (basepoint X)).symm y) := by
  rw [h.derivedEquivDirectSumFree_symm_apply, Finset.sum_eq_single X]
  · simp
  · intro Y _ hne
    rw [DirectSum.of_apply, dite_eq_right_iff.mpr fun hXY ↦ absurd hXY.symm hne, map_zero,
      map_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ X))

end Definition

/-! ### Part 2: The five-way Papadima–Suciu characterization -/

section PapadimaSuciu

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Since `derivedHolonomyProj R A` is unconditionally surjective, `A` is `R`-decomposable if and
only if `derivedHolonomyProj R A` is injective. -/
theorem isDecomposable_iff_injective (R : Type*) [CommRing R]
    (A : Finset (ℙ K (Module.Dual K V))) :
    IsDecomposable R A ↔ Function.Injective (HolonomyLieAlgebra.derivedHolonomyProj R A) := by
  rw [isDecomposable_iff]
  exact ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, HolonomyLieAlgebra.derivedHolonomyProj_surjective R A⟩⟩

/-- `A` is `R`-decomposable if and only if `derivedHolonomySection R A` is a left inverse to
`derivedHolonomyProj R A`. -/
theorem isDecomposable_iff_section_comp_proj_eq_id (R : Type*) [CommRing R]
    (A : Finset (ℙ K (Module.Dual K V))) :
    IsDecomposable R A ↔
      (HolonomyLieAlgebra.derivedHolonomySection R A).comp
        (HolonomyLieAlgebra.derivedHolonomyProj R A).toLinearMap = LinearMap.id := by
  rw [isDecomposable_iff_injective]
  refine ⟨fun hinj ↦ LinearMap.ext fun u ↦ hinj ?_, fun hcomp u v huv ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LinearMap.id_apply,
      HolonomyLieAlgebra.derivedHolonomyProj_section_apply]
  · have hu := LinearMap.congr_fun hcomp u
    have hv := LinearMap.congr_fun hcomp v
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LinearMap.id_apply] at hu hv
    rw [← hu, ← hv, huv]

/-- `A` is `R`-decomposable if and only if the linear section `derivedHolonomySection R A` is
surjective. -/
theorem isDecomposable_iff_surjective_section (R : Type*) [CommRing R]
    (A : Finset (ℙ K (Module.Dual K V))) :
    IsDecomposable R A ↔ Function.Surjective (HolonomyLieAlgebra.derivedHolonomySection R A) := by
  rw [isDecomposable_iff_section_comp_proj_eq_id]
  refine ⟨fun h u ↦ ⟨HolonomyLieAlgebra.derivedHolonomyProj R A u, LinearMap.congr_fun h u⟩,
    fun hsurj ↦ LinearMap.ext fun u ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hsurj u
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LinearMap.id_apply,
    HolonomyLieAlgebra.derivedHolonomyProj_section_apply]

private lemma derivedSeries_one_le_of_lie_generators {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {G : Set L} (hgen : LieSubalgebra.lieSpan R L G = ⊤)
    (N : Submodule R L) (hN_le : N ≤ (LieAlgebra.derivedSeries R L 1).toSubmodule)
    (hpair : ∀ g₁ ∈ G, ∀ g₂ ∈ G, ⁅g₁, g₂⁆ ∈ N)
    (hstab : ∀ g ∈ G, ∀ u ∈ N, ⁅g, u⁆ ∈ N) :
    N = (LieAlgebra.derivedSeries R L 1).toSubmodule := by
  let S : LieSubalgebra R L :=
    { toSubmodule :=
        { carrier := {z : L | ∀ u ∈ N, ⁅z, u⁆ ∈ N}
          add_mem' := fun {x y} hx hy u hu ↦ by rw [add_lie]; exact N.add_mem (hx u hu) (hy u hu)
          zero_mem' := fun u _ ↦ by rw [zero_lie]; exact N.zero_mem
          smul_mem' := fun c {x} hx u hu ↦ by rw [smul_lie]; exact N.smul_mem c (hx u hu) }
      lie_mem' := fun {x y} hx hy u hu ↦ by
        rw [lie_lie]; exact N.sub_mem (hx _ (hy u hu)) (hy _ (hx u hu)) }
  have hGS : S = ⊤ := by
    rw [← top_le_iff, ← hgen, LieSubalgebra.lieSpan_le]
    exact fun g hg u hu ↦ hstab g hg u hu
  let I : LieIdeal R L := { N with lie_mem := fun {x m} hm ↦ (hGS ▸ trivial : x ∈ S) m hm }
  have hab : IsLieAbelian (L ⧸ I) := by
    have htop : LieSubalgebra.lieSpan R (L ⧸ I) (I.mkQ '' G) = ⊤ := by
      rw [← LieSubalgebra.map_lieSpan, hgen, ← LieHom.range_eq_map, LieHom.range_eq_top]
      exact I.surjective_mkQ
    have hS : IsLieAbelian (LieSubalgebra.lieSpan R (L ⧸ I) (I.mkQ '' G)) := by
      rw [LieSubalgebra.isLieAbelian_lieSpan_iff]
      rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
      rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
      exact hpair g₁ hg₁ g₂ hg₂
    rw [htop] at hS
    exact (lie_abelian_iff_equiv_lie_abelian LieSubalgebra.topEquiv).mp hS
  have hbot : LieAlgebra.derivedSeries R (L ⧸ I) 1 = ⊥ := by
    rw [LieAlgebra.derivedSeries_def, ← LieAlgebra.abelian_iff_derived_one_eq_bot,
      lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv]
    exact hab
  refine le_antisymm hN_le fun x hx ↦ ?_
  have hmem : I.mkQ x ∈ LieAlgebra.derivedSeries R (L ⧸ I) 1 :=
    LieIdeal.derivedSeries_map_le (f := I.mkQ) 1 (LieIdeal.mem_map hx)
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact (LieIdeal.mkQ_eq_zero I).mp hmem

private lemma lie_lie_eq_zero_of_injective {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))}
    (hinj : Function.Injective (HolonomyLieAlgebra.derivedHolonomyProj R A))
    {X : Submodule K (Module.Dual K V)} (hX : X ∈ multipleRankTwoFlats A)
    {H₁ : ℙ K (Module.Dual K V)} (h₁ : H₁ ∈ localizedArrangement A X)
    {H₂ : ℙ K (Module.Dual K V)} (h₂ : H₂ ∈ localizedArrangement A X)
    {M : ℙ K (Module.Dual K V)} (hM : M ∈ A) (hMX : M ∉ localizedArrangement A X) :
    ⁅HolonomyLieAlgebra.of R A ⟨M, hM⟩,
      ⁅HolonomyLieAlgebra.of R A ⟨H₁, localizedArrangement_subset A X h₁⟩,
        HolonomyLieAlgebra.of R A ⟨H₂, localizedArrangement_subset A X h₂⟩⁆⁆ = 0 := by
  let hX2 := multipleRankTwoFlats_subset_rankTwoFlats A hX
  let u₀ : LieAlgebra.derivedSeries R (HolonomyLieAlgebra R A) 1 :=
    ⟨⁅HolonomyLieAlgebra.of R A ⟨M, hM⟩,
        ⁅HolonomyLieAlgebra.of R A ⟨H₁, localizedArrangement_subset A X h₁⟩,
          HolonomyLieAlgebra.of R A ⟨H₂, localizedArrangement_subset A X h₂⟩⁆⁆,
      (LieAlgebra.derivedSeries R (HolonomyLieAlgebra R A) 1).lie_mem
        (HolonomyLieAlgebra.mem_derivedSeries_one_lie_of R A _ _)⟩
  suffices hu₀ : u₀ = 0 from congr_arg Subtype.val hu₀
  apply hinj
  rw [map_zero]
  refine DFinsupp.ext fun Y ↦ Subtype.ext ?_
  rw [DFinsupp.zero_apply, LieSubmodule.coe_zero, HolonomyLieAlgebra.derivedHolonomyProj_apply,
    HolonomyLieAlgebra.coe_derivedLocalizationProj_apply]
  change HolonomyLieAlgebra.localizationProj R A
    (multipleRankTwoFlats_subset_rankTwoFlats A Y.2)
    ⁅HolonomyLieAlgebra.of R A ⟨M, hM⟩,
      ⁅HolonomyLieAlgebra.of R A ⟨H₁, localizedArrangement_subset A X h₁⟩,
        HolonomyLieAlgebra.of R A ⟨H₂, localizedArrangement_subset A X h₂⟩⁆⁆ = 0
  rw [LieHom.map_lie]
  by_cases hYX : Y.1 = X
  · subst hYX
    rw [HolonomyLieAlgebra.localizationProj_of_notMem R A _ hMX, zero_lie]
  · let c_loc : LocalHolonomyLieAlgebra R (localizedArrangement A X) :=
      ⁅LocalHolonomyLieAlgebra.of R (⟨H₁, h₁⟩ : localizedArrangement A X),
        LocalHolonomyLieAlgebra.of R (⟨H₂, h₂⟩ : localizedArrangement A X)⁆
    have hc_eq : ⁅HolonomyLieAlgebra.of R A ⟨H₁, localizedArrangement_subset A X h₁⟩,
        HolonomyLieAlgebra.of R A ⟨H₂, localizedArrangement_subset A X h₂⟩⁆ =
        HolonomyLieAlgebra.localizationIncl R A hX2 c_loc := by
      simp [c_loc]
    have hc_mem : c_loc ∈ LieAlgebra.derivedSeries R
        (LocalHolonomyLieAlgebra R (localizedArrangement A X)) 1 :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    rw [hc_eq, HolonomyLieAlgebra.localizationProj_localizationIncl_eq_zero_of_mem_derived R A
      hX2 (multipleRankTwoFlats_subset_rankTwoFlats A Y.2) (Ne.symm hYX) hc_mem, lie_zero]

private lemma lie_of_derivedLocalizationIncl_eq_zero {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))}
    (h4 : ∀ X ∈ multipleRankTwoFlats A,
      ∀ (H₁ : ℙ K (Module.Dual K V)) (h₁ : H₁ ∈ localizedArrangement A X)
        (H₂ : ℙ K (Module.Dual K V)) (h₂ : H₂ ∈ localizedArrangement A X)
        (M : ℙ K (Module.Dual K V)) (hM : M ∈ A),
        M ∉ localizedArrangement A X →
          ⁅HolonomyLieAlgebra.of R A ⟨M, hM⟩,
            ⁅HolonomyLieAlgebra.of R A ⟨H₁, localizedArrangement_subset A X h₁⟩,
              HolonomyLieAlgebra.of R A ⟨H₂, localizedArrangement_subset A X h₂⟩⁆⁆ = 0)
    (X : multipleRankTwoFlats A)
    (w : LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1)
    (M : A) (hM : M.1 ∉ localizedArrangement A X.1) :
    ⁅HolonomyLieAlgebra.of R A M,
      (HolonomyLieAlgebra.derivedLocalizationIncl R A
        (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w : HolonomyLieAlgebra R A)⁆ = 0 := by
  let hX2 := multipleRankTwoFlats_subset_rankTwoFlats A X.2
  let L_X := LocalHolonomyLieAlgebra R (localizedArrangement A X.1)
  let N : Submodule R L_X :=
    { carrier := {u : L_X | u ∈ LieAlgebra.derivedSeries R L_X 1 ∧
        ∀ (M' : A), M'.1 ∉ localizedArrangement A X.1 →
          ⁅HolonomyLieAlgebra.of R A M', HolonomyLieAlgebra.localizationIncl R A hX2 u⁆ = 0}
      add_mem' := fun {u v} hu hv ↦ ⟨(LieAlgebra.derivedSeries R L_X 1).add_mem hu.1 hv.1,
        fun M' hMX ↦ by rw [map_add, lie_add, hu.2 M' hMX, hv.2 M' hMX, add_zero]⟩
      zero_mem' := ⟨(LieAlgebra.derivedSeries R L_X 1).zero_mem,
        fun M' _ ↦ by rw [map_zero, lie_zero]⟩
      smul_mem' := fun c {u} hu ↦ ⟨(LieAlgebra.derivedSeries R L_X 1).smul_mem c hu.1,
        fun M' hMX ↦ by rw [map_smul, lie_smul, hu.2 M' hMX, smul_zero]⟩ }
  have hN_eq : N = (LieAlgebra.derivedSeries R L_X 1).toSubmodule := by
    refine derivedSeries_one_le_of_lie_generators
      (LocalHolonomyLieAlgebra.lieSpan_range_of_eq_top R (localizedArrangement A X.1))
      N (fun _ hu ↦ hu.1) ?_ ?_
    · rintro _ ⟨H₁, rfl⟩ _ ⟨H₂, rfl⟩
      refine ⟨LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _),
        fun M' hM' ↦ ?_⟩
      rw [LieHom.map_lie, HolonomyLieAlgebra.localizationIncl_of,
        HolonomyLieAlgebra.localizationIncl_of]
      exact h4 X.1 X.2 H₁.1 H₁.2 H₂.1 H₂.2 M'.1 M'.2 hM'
    · rintro _ ⟨H₃, rfl⟩ u ⟨hu_der, hu_comm⟩
      refine ⟨(LieAlgebra.derivedSeries R L_X 1).lie_mem hu_der, fun M' hM' ↦ ?_⟩
      rw [LieHom.map_lie, HolonomyLieAlgebra.localizationIncl_of, leibniz_lie,
        hu_comm M' hM', lie_zero, add_zero]
      have hneMH : M'.1 ≠ H₃.1 := fun heq ↦ hM' (heq ▸ H₃.2)
      let Z := lineSpan M'.1 H₃.1
      have hZ : Z ∈ rankTwoFlats A :=
        lineSpan_mem_rankTwoFlats M'.2 (localizedArrangement_subset A X.1 H₃.2) hneMH
      have hMZ : M'.1 ∈ localizedArrangement A Z :=
        mem_localizedArrangement_iff.mpr ⟨M'.2, submodule_le_lineSpan_left M'.1 H₃.1⟩
      have hH₃Z : H₃.1 ∈ localizedArrangement A Z :=
        mem_localizedArrangement_iff.mpr
          ⟨localizedArrangement_subset A X.1 H₃.2, submodule_le_lineSpan_right M'.1 H₃.1⟩
      have hZX : Z ≠ X.1 := fun heq ↦ hM' (heq ▸ hMZ)
      classical
      have hsum_zero := HolonomyLieAlgebra.lie_of_sum_localizedArrangement R hZ hMZ
      rw [← Finset.add_sum_erase (localizedArrangement A Z).attach _
        (Finset.mem_attach _ ⟨H₃.1, hH₃Z⟩), lie_add, lie_sum] at hsum_zero
      rw [eq_neg_of_add_eq_zero_left hsum_zero, neg_lie, sum_lie, neg_eq_zero]
      refine Finset.sum_eq_zero fun H' hH' ↦ ?_
      have hH'_ne : H'.1 ≠ H₃.1 := fun hv ↦ (Finset.mem_erase.mp hH').1 (Subtype.ext hv)
      have hH'_notMem : H'.1 ∉ localizedArrangement A X.1 := fun hH'X ↦
        hH'_ne (eq_of_mem_localizedArrangement_of_ne hH'X H'.2 H₃.2 hH₃Z hX2 hZ hZX.symm)
      have h₁ : ⁅HolonomyLieAlgebra.localizationIncl R A hX2 u, HolonomyLieAlgebra.of R A M'⁆ =
          0 := by rw [← lie_skew, hu_comm M' hM', neg_zero]
      have h₂ : ⁅HolonomyLieAlgebra.localizationIncl R A hX2 u,
          HolonomyLieAlgebra.of R A ⟨H'.1, localizedArrangement_subset A Z H'.2⟩⁆ = 0 := by
        rw [← lie_skew, hu_comm ⟨H'.1, localizedArrangement_subset A Z H'.2⟩ hH'_notMem, neg_zero]
      rw [← lie_skew _ (HolonomyLieAlgebra.localizationIncl R A hX2 u), leibniz_lie, h₁, h₂,
        zero_lie, lie_zero, add_zero, neg_zero]
  have hwN : w.1 ∈ N := hN_eq.symm ▸ w.2
  rw [HolonomyLieAlgebra.coe_derivedLocalizationIncl_apply]
  exact hwN.2 M hM

private lemma local_ideals_commute_of_lie_of_zero {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))}
    (hcomm_of : ∀ (X : multipleRankTwoFlats A)
      (w : LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1)
      (M : A), M.1 ∉ localizedArrangement A X.1 →
        ⁅HolonomyLieAlgebra.of R A M,
          (HolonomyLieAlgebra.derivedLocalizationIncl R A
            (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w : HolonomyLieAlgebra R A)⁆ = 0) :
    (∀ (X : multipleRankTwoFlats A) (g : HolonomyLieAlgebra R A)
      (w : LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1),
      ∃ w' : LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1,
        ⁅g, (HolonomyLieAlgebra.derivedLocalizationIncl R A
          (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w : HolonomyLieAlgebra R A)⁆ =
          (HolonomyLieAlgebra.derivedLocalizationIncl R A
            (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w' : HolonomyLieAlgebra R A)) ∧
    (∀ (X Y : multipleRankTwoFlats A), X ≠ Y →
      ∀ (u : LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1)
        (v : LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A Y.1)) 1),
        ⁅(HolonomyLieAlgebra.derivedLocalizationIncl R A
            (multipleRankTwoFlats_subset_rankTwoFlats A X.2) u : HolonomyLieAlgebra R A),
          (HolonomyLieAlgebra.derivedLocalizationIncl R A
            (multipleRankTwoFlats_subset_rankTwoFlats A Y.2) v : HolonomyLieAlgebra R A)⁆ = 0) := by
  refine ⟨fun X g w ↦ ?_, fun X Y hXY u v ↦ ?_⟩
  · let hX2 := multipleRankTwoFlats_subset_rankTwoFlats A X.2
    let I_X : Submodule R (HolonomyLieAlgebra R A) :=
      (LinearMap.range (HolonomyLieAlgebra.derivedLocalizationIncl R A hX2).toLinearMap).map
        (LieAlgebra.derivedSeries R (HolonomyLieAlgebra R A) 1).toSubmodule.subtype
    let S : LieSubalgebra R (HolonomyLieAlgebra R A) :=
      { toSubmodule :=
          { carrier := {z | ∀ x ∈ I_X, ⁅z, x⁆ ∈ I_X}
            add_mem' := fun {a b} ha hb x hx ↦ by
              rw [add_lie]; exact I_X.add_mem (ha x hx) (hb x hx)
            zero_mem' := fun x _ ↦ by rw [zero_lie]; exact I_X.zero_mem
            smul_mem' := fun c {a} ha x hx ↦ by rw [smul_lie]; exact I_X.smul_mem c (ha x hx) }
        lie_mem' := fun {a b} ha hb x hx ↦ by
          rw [lie_lie]; exact I_X.sub_mem (ha _ (hb x hx)) (hb _ (ha x hx)) }
    have hS_top : S = ⊤ := by
      rw [← top_le_iff, ← HolonomyLieAlgebra.lieSpan_range_of_eq_top R A,
        LieSubalgebra.lieSpan_le]
      rintro _ ⟨M, rfl⟩ _ ⟨_, ⟨u₀, rfl⟩, rfl⟩
      by_cases hMX : M.1 ∈ localizedArrangement A X.1
      · let u₁ : LieAlgebra.derivedSeries R
            (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1 :=
          ⟨⁅LocalHolonomyLieAlgebra.of R ⟨M.1, hMX⟩, u₀.1⁆,
            (LieAlgebra.derivedSeries R _ 1).lie_mem u₀.2⟩
        refine ⟨HolonomyLieAlgebra.derivedLocalizationIncl R A hX2 u₁, ⟨u₁, rfl⟩, ?_⟩
        simp only [Submodule.coe_subtype, LieHom.coe_toLinearMap,
          HolonomyLieAlgebra.coe_derivedLocalizationIncl_apply, u₁, LieHom.map_lie,
          HolonomyLieAlgebra.localizationIncl_of]
      · simp only [Submodule.coe_subtype, LieHom.coe_toLinearMap, hcomm_of X u₀ M hMX]
        exact I_X.zero_mem
    have hgS : g ∈ S := hS_top ▸ trivial
    rcases hgS _ ⟨_, ⟨w, rfl⟩, rfl⟩ with ⟨_, ⟨w', rfl⟩, hw'⟩
    exact ⟨w', hw'.symm⟩
  · classical
    let hX2 := multipleRankTwoFlats_subset_rankTwoFlats A X.2
    let hY2 := multipleRankTwoFlats_subset_rankTwoFlats A Y.2
    have hXY_val : X.1 ≠ Y.1 := fun hv ↦ hXY (Subtype.ext hv)
    have hs₀_ex : ∃ s₀ : localizedArrangement A Y.1,
        ∀ s : localizedArrangement A Y.1, s ≠ s₀ → s.1 ∉ localizedArrangement A X.1 := by
      by_cases hinter : (localizedArrangement A X.1 ∩ localizedArrangement A Y.1).Nonempty
      · obtain ⟨H₀, hH₀⟩ := hinter
        rcases Finset.mem_inter.mp hH₀ with ⟨h₀X, h₀Y⟩
        refine ⟨⟨H₀, h₀Y⟩, fun s hs hsX ↦ hs (Subtype.ext ?_)⟩
        exact eq_of_mem_localizedArrangement_of_ne hsX s.2 h₀X h₀Y hX2 hY2 hXY_val
      · rw [Finset.not_nonempty_iff_eq_empty] at hinter
        have hY_pos : 0 < (localizedArrangement A Y.1).card := by
          have := two_le_card_localizedArrangement_of_mem_rankTwoFlats hY2
          omega
        obtain ⟨H₀, h₀Y⟩ := Finset.card_pos.mp hY_pos
        refine ⟨⟨H₀, h₀Y⟩, fun s _ hsX ↦ ?_⟩
        have hmem := Finset.mem_inter.mpr ⟨hsX, s.2⟩
        rw [hinter] at hmem
        exact Finset.notMem_empty _ hmem
    obtain ⟨s₀, hs₀⟩ := hs₀_ex
    let target := (HolonomyLieAlgebra.derivedLocalizationIncl R A hX2 u : HolonomyLieAlgebra R A)
    let C : LieSubalgebra R (LocalHolonomyLieAlgebra R (localizedArrangement A Y.1)) :=
      { toSubmodule :=
          { carrier := {z | ⁅target, HolonomyLieAlgebra.localizationIncl R A hY2 z⁆ = 0}
            add_mem' := fun {a b} ha hb ↦ by
              change ⁅target, HolonomyLieAlgebra.localizationIncl R A hY2 (a + b)⁆ = 0
              rw [map_add, lie_add, ha, hb, add_zero]
            zero_mem' := by
              change ⁅target, HolonomyLieAlgebra.localizationIncl R A hY2 0⁆ = 0
              rw [map_zero, lie_zero]
            smul_mem' := fun c {a} ha ↦ by
              change ⁅target, HolonomyLieAlgebra.localizationIncl R A hY2 (c • a)⁆ = 0
              rw [map_smul, lie_smul, ha, smul_zero] }
        lie_mem' := fun {a b} ha hb ↦ by
          change ⁅target, HolonomyLieAlgebra.localizationIncl R A hY2 ⁅a, b⁆⁆ = 0
          rw [LieHom.map_lie, leibniz_lie, ha, hb, zero_lie, lie_zero, add_zero] }
    have hle : LieSubalgebra.lieSpan R (LocalHolonomyLieAlgebra R (localizedArrangement A Y.1))
        (LocalHolonomyLieAlgebra.of R '' {s : localizedArrangement A Y.1 | s ≠ s₀}) ≤ C := by
      rw [LieSubalgebra.lieSpan_le]
      rintro _ ⟨s, hs, rfl⟩
      change ⁅target, HolonomyLieAlgebra.localizationIncl R A hY2
        (LocalHolonomyLieAlgebra.of R s)⁆ = 0
      rw [HolonomyLieAlgebra.localizationIncl_of, ← lie_skew,
        hcomm_of X u ⟨s.1, localizedArrangement_subset A Y.1 s.2⟩ (hs₀ s hs), neg_zero]
    have hvC : v.1 ∈ C := hle (LocalHolonomyLieAlgebra.derivedSeries_one_le_lieSpan_ne R s₀ v.2)
    rw [HolonomyLieAlgebra.coe_derivedLocalizationIncl_apply R A hY2 v]
    exact hvC

private lemma surjective_section_of_local_ideals {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))}
    (hideal : ∀ (X : multipleRankTwoFlats A) (g : HolonomyLieAlgebra R A)
      (w : LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1),
      ∃ w' : LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1,
        ⁅g, (HolonomyLieAlgebra.derivedLocalizationIncl R A
          (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w : HolonomyLieAlgebra R A)⁆ =
          (HolonomyLieAlgebra.derivedLocalizationIncl R A
            (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w' : HolonomyLieAlgebra R A)) :
    Function.Surjective (HolonomyLieAlgebra.derivedHolonomySection R A) := by
  let L := HolonomyLieAlgebra R A
  let D := LieAlgebra.derivedSeries R L 1
  let Msub := LinearMap.range (HolonomyLieAlgebra.derivedHolonomySection R A)
  let N : Submodule R L := Msub.map D.toSubmodule.subtype
  have hN_eq : N = D.toSubmodule := by
    refine derivedSeries_one_le_of_lie_generators
      (HolonomyLieAlgebra.lieSpan_range_of_eq_top R A) N
      (by rintro _ ⟨u, -, rfl⟩; exact u.2) ?_ ?_
    · rintro _ ⟨H₁, rfl⟩ _ ⟨H₂, rfl⟩
      exact ⟨⟨⁅HolonomyLieAlgebra.of R A H₁, HolonomyLieAlgebra.of R A H₂⁆,
        HolonomyLieAlgebra.mem_derivedSeries_one_lie_of R A H₁ H₂⟩,
        HolonomyLieAlgebra.lie_of_mem_range_derivedHolonomySection R A H₁ H₂, rfl⟩
    · rintro _ ⟨H₀, rfl⟩ _ ⟨_, ⟨w, rfl⟩, rfl⟩
      rw [HolonomyLieAlgebra.derivedHolonomySection_apply]
      have hcoe : ((∑ X : multipleRankTwoFlats A,
          HolonomyLieAlgebra.derivedLocalizationIncl R A
            (multipleRankTwoFlats_subset_rankTwoFlats A X.2) (w X) : D) : L) =
          ∑ X : multipleRankTwoFlats A,
            (HolonomyLieAlgebra.derivedLocalizationIncl R A
              (multipleRankTwoFlats_subset_rankTwoFlats A X.2) (w X) : L) :=
        map_sum D.incl _ _
      rw [Submodule.coe_subtype, hcoe, lie_sum]
      refine N.sum_mem fun X _ ↦ ?_
      obtain ⟨w', hw'⟩ := hideal X (HolonomyLieAlgebra.of R A H₀) (w X)
      rw [hw']
      classical
      exact ⟨HolonomyLieAlgebra.derivedLocalizationIncl R A
        (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w',
        ⟨DirectSum.of (fun Y : multipleRankTwoFlats A ↦
          ↥(LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A Y.1)) 1))
          X w', HolonomyLieAlgebra.derivedHolonomySection_of R A X w'⟩, rfl⟩
  intro u
  have huN : u.1 ∈ N := hN_eq.symm ▸ u.2
  rcases huN with ⟨u', ⟨w, rfl⟩, heq⟩
  exact ⟨w, Subtype.ext heq⟩

/-- Papadima–Suciu transverse degree-three bracket criterion: `A` is `R`-decomposable if and only
if `⁅x_M, ⁅x_{H₁}, x_{H₂}⁆⁆ = 0` in `HolonomyLieAlgebra R A` for every `X ∈ multipleRankTwoFlats A`,
every `H₁, H₂ ∈ localizedArrangement A X`, and every `M ∈ A` outside `localizedArrangement A X`. -/
theorem isDecomposable_iff_lie_lie_eq_zero (R : Type*) [CommRing R]
    (A : Finset (ℙ K (Module.Dual K V))) :
    IsDecomposable R A ↔
      ∀ X ∈ multipleRankTwoFlats A,
        ∀ (H₁ : ℙ K (Module.Dual K V)) (h₁ : H₁ ∈ localizedArrangement A X)
          (H₂ : ℙ K (Module.Dual K V)) (h₂ : H₂ ∈ localizedArrangement A X)
          (M : ℙ K (Module.Dual K V)) (hM : M ∈ A),
          M ∉ localizedArrangement A X →
            ⁅HolonomyLieAlgebra.of R A ⟨M, hM⟩,
              ⁅HolonomyLieAlgebra.of R A ⟨H₁, localizedArrangement_subset A X h₁⟩,
                HolonomyLieAlgebra.of R A ⟨H₂, localizedArrangement_subset A X h₂⟩⁆⁆ = 0 := by
  refine ⟨fun h X hX H₁ h₁ H₂ h₂ M hM hMX ↦
    lie_lie_eq_zero_of_injective h.1 hX h₁ h₂ hM hMX, fun h4 ↦ ?_⟩
  rw [isDecomposable_iff_surjective_section]
  exact surjective_section_of_local_ideals
    (local_ideals_commute_of_lie_of_zero (lie_of_derivedLocalizationIncl_eq_zero h4)).1

/-- Local derived Lie-ideal invariance and pairwise commutativity characterization of
`R`-decomposable arrangements. -/
theorem isDecomposable_iff_local_ideals_commute (R : Type*) [CommRing R]
    (A : Finset (ℙ K (Module.Dual K V))) :
    IsDecomposable R A ↔
      (∀ (X : multipleRankTwoFlats A) (g : HolonomyLieAlgebra R A)
        (w : LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1),
        ∃ w' :
          LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1,
          ⁅g, (HolonomyLieAlgebra.derivedLocalizationIncl R A
            (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w : HolonomyLieAlgebra R A)⁆ =
            (HolonomyLieAlgebra.derivedLocalizationIncl R A
              (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w' : HolonomyLieAlgebra R A)) ∧
      (∀ (X Y : multipleRankTwoFlats A), X ≠ Y →
        ∀ (u :
            LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1)
          (v :
            LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A Y.1)) 1),
          ⁅(HolonomyLieAlgebra.derivedLocalizationIncl R A
              (multipleRankTwoFlats_subset_rankTwoFlats A X.2) u : HolonomyLieAlgebra R A),
            (HolonomyLieAlgebra.derivedLocalizationIncl R A
              (multipleRankTwoFlats_subset_rankTwoFlats A Y.2) v : HolonomyLieAlgebra R A)⁆ =
            0) := by
  refine ⟨fun h ↦ local_ideals_commute_of_lie_of_zero
    (lie_of_derivedLocalizationIncl_eq_zero
      ((isDecomposable_iff_lie_lie_eq_zero R A).mp h)),
    fun h5 ↦ (isDecomposable_iff_surjective_section R A).mpr
      (surjective_section_of_local_ideals h5.1)⟩

/-- When `A` is `R`-decomposable, the `R`-linear section `derivedHolonomySection R A` upgrades to
an `R`-Lie algebra homomorphism inverse to `derivedHolonomyProj R A`. -/
def IsDecomposable.derivedSectionLieHom {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A) :
    (⨁ X : multipleRankTwoFlats A,
        LieAlgebra.derivedSeries R
          (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1) →ₗ⁅R⁆
      LieAlgebra.derivedSeries R (HolonomyLieAlgebra R A) 1 :=
  h.derivedLieEquiv.symm.toLieHom

/-- Evaluation of `h.derivedSectionLieHom` agrees with
`HolonomyLieAlgebra.derivedHolonomySection`. -/
@[simp]
theorem IsDecomposable.derivedSectionLieHom_apply {R : Type*} [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A)
    (w : ⨁ X : multipleRankTwoFlats A,
      LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1) :
    h.derivedSectionLieHom w = HolonomyLieAlgebra.derivedHolonomySection R A w :=
  h.derivedLieEquiv_symm_apply w

/-- Five-way Papadima–Suciu `List.TFAE` characterization of `R`-decomposable central hyperplane
arrangements. -/
theorem isDecomposable_tfae (R : Type*) [CommRing R]
    (A : Finset (ℙ K (Module.Dual K V))) :
    [ IsDecomposable R A,
      Function.Injective (HolonomyLieAlgebra.derivedHolonomyProj R A),
      Function.Surjective (HolonomyLieAlgebra.derivedHolonomySection R A),
      ∀ X ∈ multipleRankTwoFlats A,
        ∀ (H₁ : ℙ K (Module.Dual K V)) (h₁ : H₁ ∈ localizedArrangement A X)
          (H₂ : ℙ K (Module.Dual K V)) (h₂ : H₂ ∈ localizedArrangement A X)
          (M : ℙ K (Module.Dual K V)) (hM : M ∈ A),
          M ∉ localizedArrangement A X →
            ⁅HolonomyLieAlgebra.of R A ⟨M, hM⟩,
              ⁅HolonomyLieAlgebra.of R A ⟨H₁, localizedArrangement_subset A X h₁⟩,
                HolonomyLieAlgebra.of R A ⟨H₂, localizedArrangement_subset A X h₂⟩⁆⁆ = 0,
      (∀ (X : multipleRankTwoFlats A) (g : HolonomyLieAlgebra R A)
        (w : LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1),
        ∃ w' :
          LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1,
          ⁅g, (HolonomyLieAlgebra.derivedLocalizationIncl R A
            (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w : HolonomyLieAlgebra R A)⁆ =
            (HolonomyLieAlgebra.derivedLocalizationIncl R A
              (multipleRankTwoFlats_subset_rankTwoFlats A X.2) w' : HolonomyLieAlgebra R A)) ∧
      (∀ (X Y : multipleRankTwoFlats A), X ≠ Y →
        ∀ (u :
            LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A X.1)) 1)
          (v :
            LieAlgebra.derivedSeries R (LocalHolonomyLieAlgebra R (localizedArrangement A Y.1)) 1),
          ⁅(HolonomyLieAlgebra.derivedLocalizationIncl R A
              (multipleRankTwoFlats_subset_rankTwoFlats A X.2) u : HolonomyLieAlgebra R A),
            (HolonomyLieAlgebra.derivedLocalizationIncl R A
              (multipleRankTwoFlats_subset_rankTwoFlats A Y.2) v : HolonomyLieAlgebra R A)⁆ =
            0) ].TFAE := by
  refine List.tfae_of_forall (b := IsDecomposable R A) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isDecomposable_iff_injective R A).symm
  · exact (isDecomposable_iff_surjective_section R A).symm
  · exact (isDecomposable_iff_lie_lie_eq_zero R A).symm
  · exact (isDecomposable_iff_local_ideals_commute R A).symm

end PapadimaSuciu

/-! ### Part 3: Persistence of decomposability under ring homomorphisms -/

section BaseChange

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If `A` is `R`-decomposable and `φ : R →+* S` is any ring homomorphism, then `A` is
`S`-decomposable. -/
theorem IsDecomposable.of_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A) :
    IsDecomposable S A := by
  rw [isDecomposable_iff_lie_lie_eq_zero] at h ⊢
  intro X hX H₁ h₁ H₂ h₂ M hM hMX
  have hzero := congr_arg (HolonomyLieAlgebra.mapRingHom φ A) (h X hX H₁ h₁ H₂ h₂ M hM hMX)
  simpa only [map_zero, HolonomyLieAlgebra.mapRingHom_lie, HolonomyLieAlgebra.mapRingHom_of]
    using hzero

/-- If `A` is `R`-decomposable and `S` is any commutative `R`-algebra, then `A` is
`S`-decomposable. -/
theorem IsDecomposable.of_algebra (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable R A) :
    IsDecomposable S A :=
  h.of_ringHom (algebraMap R S)

/-- Integral decomposability implies `S`-decomposability over every commutative ring `S`. -/
theorem IsDecomposable.of_int (S : Type*) [CommRing S]
    {A : Finset (ℙ K (Module.Dual K V))} (h : IsDecomposable ℤ A) :
    IsDecomposable S A :=
  h.of_ringHom (Int.castRingHom S)

end BaseChange

/-! ### Part 4: Apex-transverse, Boolean, pencil, and chordal bouquet decomposability -/

section ApexTransverse

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Apex-transverse sufficient criterion for decomposability: if every multiple rank-two flat
`X ∈ multipleRankTwoFlats A` admits an apex hyperplane `H₀ ∈ localizedArrangement A X` such that
every cross-line `lineSpan M H` joining `H ∈ localizedArrangement A X \ {H₀}` to
`M ∈ A \ localizedArrangement A X` has localized cardinality `2`, then `A` is `R`-decomposable
over every commutative ring `R`. -/
theorem isDecomposable_of_apex_transverse (R : Type*) [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))}
    (hapex : ∀ X ∈ multipleRankTwoFlats A, ∃ H₀ ∈ localizedArrangement A X,
      ∀ H ∈ localizedArrangement A X, H ≠ H₀ →
        ∀ M ∈ A, M ∉ localizedArrangement A X →
          (localizedArrangement A (lineSpan M H)).card = 2) :
    IsDecomposable R A := by
  rw [isDecomposable_iff_lie_lie_eq_zero]
  intro X hX H₁ h₁ H₂ h₂ M hM hMX
  obtain ⟨H₀, h₀, hcross⟩ := hapex X hX
  have hX2 : X ∈ rankTwoFlats A := multipleRankTwoFlats_subset_rankTwoFlats A hX
  have hcomm : ∀ (H : ℙ K (Module.Dual K V)) (hH : H ∈ localizedArrangement A X), H ≠ H₀ →
      ⁅HolonomyLieAlgebra.of R A ⟨M, hM⟩,
        HolonomyLieAlgebra.of R A ⟨H, localizedArrangement_subset A X hH⟩⁆ = 0 :=
    fun H hH hne₀ ↦ HolonomyLieAlgebra.lie_of_eq_zero_of_card_localizedArrangement_eq_two R
      hM (localizedArrangement_subset A X hH) (hcross H hH hne₀ M hM hMX)
  have htriple_away : ∀ (A₁ : ℙ K (Module.Dual K V)) (hA₁ : A₁ ∈ localizedArrangement A X),
      A₁ ≠ H₀ → ∀ (A₂ : ℙ K (Module.Dual K V)) (hA₂ : A₂ ∈ localizedArrangement A X), A₂ ≠ H₀ →
      ⁅HolonomyLieAlgebra.of R A ⟨M, hM⟩,
        ⁅HolonomyLieAlgebra.of R A ⟨A₁, localizedArrangement_subset A X hA₁⟩,
          HolonomyLieAlgebra.of R A ⟨A₂, localizedArrangement_subset A X hA₂⟩⁆⁆ = 0 := by
    intro A₁ hA₁ hne₁ A₂ hA₂ hne₂
    rw [leibniz_lie, hcomm A₁ hA₁ hne₁, hcomm A₂ hA₂ hne₂, zero_lie, lie_zero, add_zero]
  by_cases h12 : H₁ = H₂
  · subst h12; rw [lie_self, lie_zero]
  · by_cases h10 : H₁ = H₀
    · subst h10
      have h20 : H₂ ≠ H₁ := Ne.symm h12
      classical
      have hrel := HolonomyLieAlgebra.lie_of_sum_localizedArrangement R hX2 h₂
      rw [← Finset.add_sum_erase (localizedArrangement A X).attach _
        (Finset.mem_attach _ ⟨H₁, h₁⟩), lie_add, lie_sum] at hrel
      have hbr : ⁅HolonomyLieAlgebra.of R A ⟨H₁, localizedArrangement_subset A X h₁⟩,
          HolonomyLieAlgebra.of R A ⟨H₂, localizedArrangement_subset A X h₂⟩⁆ =
          ∑ H' ∈ (localizedArrangement A X).attach.erase ⟨H₁, h₁⟩,
            ⁅HolonomyLieAlgebra.of R A ⟨H₂, localizedArrangement_subset A X h₂⟩,
              HolonomyLieAlgebra.of R A ⟨H'.1, localizedArrangement_subset A X H'.2⟩⁆ := by
        rw [← lie_skew _ (HolonomyLieAlgebra.of R A ⟨H₂, _⟩), eq_neg_of_add_eq_zero_left hrel,
          neg_neg]
      rw [hbr, lie_sum]
      refine Finset.sum_eq_zero fun H' hH' ↦ ?_
      exact htriple_away H₂ h₂ h20 H'.1 H'.2
        (fun hv ↦ (Finset.mem_erase.mp hH').1 (Subtype.ext hv))
    · by_cases h20 : H₂ = H₀
      · subst h20
        classical
        have hrel := HolonomyLieAlgebra.lie_of_sum_localizedArrangement R hX2 h₁
        rw [← Finset.add_sum_erase (localizedArrangement A X).attach _
          (Finset.mem_attach _ ⟨H₂, h₂⟩), lie_add, lie_sum] at hrel
        rw [eq_neg_of_add_eq_zero_left hrel, lie_neg, lie_sum, neg_eq_zero]
        refine Finset.sum_eq_zero fun H' hH' ↦ ?_
        exact htriple_away H₁ h₁ h10 H'.1 H'.2
          (fun hv ↦ (Finset.mem_erase.mp hH').1 (Subtype.ext hv))
      · exact htriple_away H₁ h₁ h10 H₂ h₂ h20

/-- Any arrangement with `multipleRankTwoFlats A = ∅` is `R`-decomposable over every commutative
ring `R`. -/
theorem isDecomposable_of_multipleRankTwoFlats_eq_empty (R : Type*) [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (hA : multipleRankTwoFlats A = ∅) :
    IsDecomposable R A :=
  isDecomposable_of_apex_transverse R fun X hX ↦ by simp [hA] at hX

/-- The empty central hyperplane arrangement is `R`-decomposable. -/
@[simp]
theorem isDecomposable_empty (R : Type*) [CommRing R] :
    IsDecomposable R (∅ : Finset (ℙ K (Module.Dual K V))) :=
  isDecomposable_of_multipleRankTwoFlats_eq_empty R multipleRankTwoFlats_empty

/-- Any arrangement whose multiple rank-two flats have pairwise disjoint localizations is
`R`-decomposable over every commutative ring `R`. -/
theorem isDecomposable_of_pairwiseDisjoint_multipleRankTwoFlats (R : Type*) [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))}
    (hdisj : Set.PairwiseDisjoint
      (multipleRankTwoFlats A : Set (Submodule K (Module.Dual K V)))
      (localizedArrangement A)) :
    IsDecomposable R A := by
  refine isDecomposable_of_apex_transverse R fun X hX ↦ ?_
  have hX2 : X ∈ rankTwoFlats A := multipleRankTwoFlats_subset_rankTwoFlats A hX
  have hpos : 0 < (localizedArrangement A X).card := by
    have := two_le_card_localizedArrangement_of_mem_rankTwoFlats hX2
    omega
  obtain ⟨H₀, h₀⟩ := Finset.card_pos.mp hpos
  refine ⟨H₀, h₀, fun H hH _ M hM hMX ↦ ?_⟩
  have hneMH : M ≠ H := fun heq ↦ hMX (heq ▸ hH)
  have hZ : lineSpan M H ∈ rankTwoFlats A :=
    lineSpan_mem_rankTwoFlats hM (localizedArrangement_subset A X hH) hneMH
  apply card_localizedArrangement_eq_two_of_notMem_multipleRankTwoFlats hZ
  intro hZmult
  have hZX : lineSpan M H ≠ X := fun heq ↦
    hMX (heq ▸ mem_localizedArrangement_iff.mpr ⟨hM, submodule_le_lineSpan_left M H⟩)
  have hd := hdisj hX hZmult hZX.symm
  exact Finset.disjoint_left.mp hd hH
    (mem_localizedArrangement_iff.mpr
      ⟨localizedArrangement_subset A X hH, submodule_le_lineSpan_right M H⟩)

/-- Any arrangement with at most one multiple rank-two flat is `R`-decomposable over every
commutative ring `R`. -/
theorem isDecomposable_of_card_multipleRankTwoFlats_le_one (R : Type*) [CommRing R]
    {A : Finset (ℙ K (Module.Dual K V))} (hcard : (multipleRankTwoFlats A).card ≤ 1) :
    IsDecomposable R A := by
  refine isDecomposable_of_pairwiseDisjoint_multipleRankTwoFlats R fun X hX Y hY hne ↦ ?_
  exact False.elim (hne (Finset.card_le_one.mp hcard X hX Y hY))

end ApexTransverse

section ChordalDecomposability

/-- Over every commutative ring `R` and every field `K`, the `5`-hyperplane chordal `K₄ \ e`
arrangement `chordalArrangement K` is `R`-decomposable. -/
theorem isDecomposable_chordalArrangement (R K : Type*) [CommRing R] [Field K] :
    IsDecomposable R (chordalArrangement K) :=
  isDecomposable_of_apex_transverse R fun _ hX ↦
    ⟨chordalPoint K 0, chordalArrangement_apex_transverse K hX⟩

/-- Over any nontrivial commutative ring `R` and field `K`, the global holonomy Lie algebra of
`chordalArrangement K` is non-abelian. -/
theorem not_isLieAbelian_holonomy_chordalArrangement (R K : Type*) [CommRing R] [Nontrivial R]
    [Field K] :
    ¬ IsLieAbelian (HolonomyLieAlgebra R (chordalArrangement K)) := by
  intro hab
  have hmult : lineSpan (chordalPoint K 0) (chordalPoint K 1) ∈
      multipleRankTwoFlats (chordalArrangement K) :=
    mem_multipleRankTwoFlats_chordalArrangement_iff.mpr (Or.inl rfl)
  rcases mem_multipleRankTwoFlats_iff.mp hmult with ⟨hX2, h3⟩
  have hloc :=
    (HolonomyLieAlgebra.localizationProj_surjective R (chordalArrangement K) hX2).isLieAbelian hab
  exact LocalHolonomyLieAlgebra.not_isLieAbelian_of_three_le_card R
    (by simpa [Fintype.card_coe] using h3) hloc

end ChordalDecomposability

/-! ### Part 5: Indecomposability of the projectivized `A₃` braid arrangement -/

section BraidObstruction

/-- Over every nontrivial commutative ring `R` and every field `K`, the transverse degree-three
bracket `⁅x_{[e₂]}, ⁅x_{[e₀]}, x_{[e₁]}⁆⁆` in `HolonomyLieAlgebra R (braidArrangementA3 K)` is
nonzero. -/
theorem braidArrangementA3_triple_lie_ne_zero (R K : Type*) [CommRing R] [Nontrivial R] [Field K] :
    ⁅HolonomyLieAlgebra.of R (braidArrangementA3 K)
        ⟨braidA3Point K 2, braidA3Point_mem_braidArrangementA3 2⟩,
      ⁅HolonomyLieAlgebra.of R (braidArrangementA3 K)
          ⟨braidA3Point K 0, braidA3Point_mem_braidArrangementA3 0⟩,
        HolonomyLieAlgebra.of R (braidArrangementA3 K)
          ⟨braidA3Point K 1, braidA3Point_mem_braidArrangementA3 1⟩⁆⁆ ≠ 0 := by
  let Ψ := HolonomyLieAlgebra.lift R (braidArrangementA3 K) (braidObstructionGen R)
    (fun _ hX _ hH ↦ braidObstructionGen_lie_sum_eq_zero R hX hH)
  intro hzero
  have himg : Ψ ⁅HolonomyLieAlgebra.of R (braidArrangementA3 K)
      ⟨braidA3Point K 2, braidA3Point_mem_braidArrangementA3 2⟩,
    ⁅HolonomyLieAlgebra.of R (braidArrangementA3 K)
        ⟨braidA3Point K 0, braidA3Point_mem_braidArrangementA3 0⟩,
      HolonomyLieAlgebra.of R (braidArrangementA3 K)
        ⟨braidA3Point K 1, braidA3Point_mem_braidArrangementA3 1⟩⁆⁆ = 0 := by
    rw [hzero, map_zero]
  simp only [Ψ, LieHom.map_lie, HolonomyLieAlgebra.lift_of_apply, braidObstructionGen_point]
    at himg
  exact braidObstructionBasis_triple_lie_ne_zero R himg

/-- Over every nontrivial commutative ring `R` and every field `K`, the projectivized `A₃` braid
arrangement `braidArrangementA3 K` is not `R`-decomposable. -/
theorem not_isDecomposable_braidArrangementA3 (R K : Type*) [CommRing R] [Nontrivial R] [Field K] :
    ¬ IsDecomposable R (braidArrangementA3 K) := by
  intro hdec
  have hzero := (isDecomposable_iff_lie_lie_eq_zero R (braidArrangementA3 K)).mp hdec
    (lineSpan (braidA3Point K 0) (braidA3Point K 1))
    (braidA3_firstTriangle_mem_multipleRankTwoFlats K)
    (braidA3Point K 0) (braidA3Point_zero_mem_firstTriangle K)
    (braidA3Point K 1) (braidA3Point_one_mem_firstTriangle K)
    (braidA3Point K 2) (braidA3Point_mem_braidArrangementA3 2)
    (braidA3Point_two_notMem_firstTriangle K)
  exact braidArrangementA3_triple_lie_ne_zero R K hzero

/-- Exact ring dichotomy for the projectivized `A₃` braid arrangement: over any field `K` and
commutative ring `R`, `braidArrangementA3 K` is `R`-decomposable if and only if `R` is
trivial (`Subsingleton R`). -/
@[simp]
theorem isDecomposable_braidArrangementA3_iff (R K : Type*) [CommRing R] [Field K] :
    IsDecomposable R (braidArrangementA3 K) ↔ Subsingleton R := by
  refine ⟨fun h ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hnot
    have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hnot
    exact not_isDecomposable_braidArrangementA3 R K h
  · have : Subsingleton (HolonomyLieAlgebra R (braidArrangementA3 K)) :=
      Module.subsingleton R _
    have : Subsingleton
        (LieAlgebra.derivedSeries R (HolonomyLieAlgebra R (braidArrangementA3 K)) 1) :=
      inferInstance
    rw [isDecomposable_iff_injective]
    exact fun _ _ _ ↦ Subsingleton.elim _ _

end BraidObstruction

end PaperLib.Projectivization

end
