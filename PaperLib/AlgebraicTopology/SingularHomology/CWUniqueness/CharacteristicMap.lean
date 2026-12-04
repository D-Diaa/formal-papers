module

public import PaperLib.AlgebraicTopology.SingularHomology.EilenbergSteenrod
public import TauCeti.AlgebraicTopology.Cellular.CharacteristicMap
public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.AlgebraicTopology.EilenbergSteenrod
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

/-!
# Characteristic Pair Maps and Sphere CW Models in Extraordinary Homology

This module builds universe-polymorphic closed-ball/sphere and disjoint-union disk pair models,
proves that the characteristic pair map `TauCeti.characteristicPairMap C m` of any relative CW
complex in a Hausdorff space induces an isomorphism on relative homology in every
homotopy-invariant excisive homology pretheory, and sets up the two-cell CW presentation of the
`(m + 1)`-sphere used in disk–sphere dimension shifting.

## Main declarations

- `TauCeti.closedBallSpherePair`, `TauCeti.closedBallSpherePairZero`,
  `TauCeti.diskBoundaryPairToClosedBallSphere`, `TauCeti.diskBoundaryPairIsoClosedBallSphere`,
  `TauCeti.diskBoundaryPairIsoClosedBallSphereZero`: closed-ball/sphere topological pairs and
  canonical pair isomorphisms from `TauCeti.diskBoundaryPair d`.
- `TauCeti.sigmaToSigmaDiskPair`, `TauCeti.sigmaDiskPairIsoSigma`, `TauCeti.sigmaUniquePairIso`:
  disjoint-union identifications for `TauCeti.sigmaDiskPair J d` and singleton-indexed pair
  coproducts.
- `TauCeti.isIso_Hₚ_map_skeletonPairToNeighborhood`,
  `TauCeti.isIso_Hₚ_map_characteristicPairMap`: invertibility of the radial neighborhood thickening
  and the characteristic pair map `TauCeti.characteristicPairMap C m` in every homotopy-invariant
  excisive homology pretheory.
- `TauCeti.sphereCWAmbient`, `TauCeti.sphereCWSet`, `TauCeti.instCWComplexSphereCWSet`,
  `TauCeti.instUniqueCellSphereCWSet`, `TauCeti.sphereCWSet_skeletonLT_bot`,
  `TauCeti.instSubsingletonSphereCWSkeletonSnd`, `TauCeti.instNonemptySphereCWSkeletonSnd`,
  `TauCeti.sphereCWSkeletonFstIso`: universe-polymorphic CW-complex presentation of the
  `(m + 1)`-sphere with one `0`-cell pole and one `(m + 1)`-cell, together with the skeletal
  identification `(S^{m+1})^{(m+1)} ≅ TopCat.diskBoundary (m + 2)`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex unitInterval

universe w v u

/-! ### Disk, closed-ball, and characteristic pair maps in extraordinary homology -/

namespace TauCeti

/-- Universe-polymorphic closed-ball/sphere topological pair
`(closedBall (0 : Fin d → ℝ) 1, sphere (0 : Fin d → ℝ) 1)`. -/
abbrev closedBallSpherePair (d : ℕ) : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (ULift.{w} (closedBall (0 : Fin d → ℝ) 1)))
    {p | (p.down : Fin d → ℝ) ∈ sphere (0 : Fin d → ℝ) 1}

/-- Direct `TopPair.{0}` closed-ball/sphere topological pair
`(closedBall (0 : Fin d → ℝ) 1, sphere (0 : Fin d → ℝ) 1)`. -/
abbrev closedBallSpherePairZero (d : ℕ) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (closedBall (0 : Fin d → ℝ) 1))
    {p | (p : Fin d → ℝ) ∈ sphere (0 : Fin d → ℝ) 1}

private def diskIsoClosedBallULift (d : ℕ) :
    TopCat.disk.{w} d ≅ TopCat.of (ULift.{w} (closedBall (0 : Fin d → ℝ) 1)) :=
  TopCat.isoOfHomeo ((diskHomeomorphClosedBall.{w} d).trans Homeomorph.ulift.{w}.symm)

/-- Forward map of pairs `(D^d, S^{d-1}) ⟶ closedBallSpherePair d` induced by
`TauCeti.diskHomeomorphClosedBall`. -/
def diskBoundaryPairToClosedBallSphere (d : ℕ) :
    diskBoundaryPair.{w} d ⟶ closedBallSpherePair.{w} d :=
  TopPair.ofHom (diskIsoClosedBallULift.{w} d).hom
    (TopCat.ofHom ⟨fun s ↦
      ⟨ULift.up (diskHomeomorphClosedBall d (TopCat.diskBoundaryInclusion d s)),
        mem_sphere_zero_iff_norm.mpr ((norm_diskHomeomorphClosedBall_eq_one_iff _).mpr ⟨s, rfl⟩)⟩,
      (continuous_uliftUp.comp ((diskHomeomorphClosedBall d).continuous.comp
        (TopCat.diskBoundaryInclusion d).hom.continuous)).subtype_mk _⟩)
    (by ext s; rfl)

/-- Unlifting the ambient-space component of `diskBoundaryPairToClosedBallSphere d` recovers
`diskHomeomorphClosedBall d`. -/
@[simp]
lemma diskBoundaryPairToClosedBallSphere_fst_apply_down (d : ℕ)
    (z : TopCat.disk.{w} d) :
    (ConcreteCategory.hom (X := TopCat.disk.{w} d)
        (TopPair.Hom.fst (diskBoundaryPairToClosedBallSphere.{w} d)) z).down =
      diskHomeomorphClosedBall d z := by
  dsimp [diskBoundaryPairToClosedBallSphere, diskIsoClosedBallULift]
  rfl

private lemma surjective_snd_diskBoundaryPairToClosedBallSphere (d : ℕ) :
    Function.Surjective (TopPair.Hom.snd (diskBoundaryPairToClosedBallSphere.{w} d)) := by
  rintro ⟨⟨y⟩, hy⟩
  have hnorm : ‖(y : Fin d → ℝ)‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  obtain ⟨s, hs⟩ := (norm_diskHomeomorphClosedBall_eq_one_iff
    ((diskHomeomorphClosedBall.{w} d).symm y)).mp (by rwa [Homeomorph.apply_symm_apply])
  refine ⟨s, Subtype.ext (ULift.ext ?_)⟩
  change diskHomeomorphClosedBall d (TopCat.diskBoundaryInclusion d s) = y
  rw [hs, Homeomorph.apply_symm_apply]

/-- Isomorphism of topological pairs `diskBoundaryPair d ≅ closedBallSpherePair d`. -/
def diskBoundaryPairIsoClosedBallSphere (d : ℕ) :
    diskBoundaryPair.{w} d ≅ closedBallSpherePair.{w} d := by
  have : IsIso (TopPair.Hom.fst (diskBoundaryPairToClosedBallSphere.{w} d)) :=
    inferInstanceAs (IsIso (diskIsoClosedBallULift.{w} d).hom)
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd
    (diskBoundaryPairToClosedBallSphere.{w} d)
    (surjective_snd_diskBoundaryPairToClosedBallSphere d)
  exact asIso (diskBoundaryPairToClosedBallSphere.{w} d)

/-- The forward morphism of `diskBoundaryPairIsoClosedBallSphere d` is
`diskBoundaryPairToClosedBallSphere d`. -/
@[simp]
lemma diskBoundaryPairIsoClosedBallSphere_hom (d : ℕ) :
    (diskBoundaryPairIsoClosedBallSphere.{w} d).hom =
      diskBoundaryPairToClosedBallSphere.{w} d := by
  rw [diskBoundaryPairIsoClosedBallSphere.eq_def]
  rfl

/-- Direct `TopPair.{0}` isomorphism from `diskBoundaryPair d` onto `closedBallSpherePairZero d`. -/
def diskBoundaryPairIsoClosedBallSphereZero (d : ℕ) :
    diskBoundaryPair.{0} d ≅ closedBallSpherePairZero d := by
  let eFst : TopCat.disk.{0} d ≅ TopCat.of (closedBall (0 : Fin d → ℝ) 1) :=
    TopCat.isoOfHomeo (diskHomeomorphClosedBall.{0} d)
  let f : diskBoundaryPair.{0} d ⟶ closedBallSpherePairZero d :=
    TopPair.ofHom eFst.hom
      (TopCat.ofHom ⟨fun s ↦
        ⟨diskHomeomorphClosedBall d (TopCat.diskBoundaryInclusion d s),
          mem_sphere_zero_iff_norm.mpr
            ((norm_diskHomeomorphClosedBall_eq_one_iff _).mpr ⟨s, rfl⟩)⟩,
        ((diskHomeomorphClosedBall d).continuous.comp
          (TopCat.diskBoundaryInclusion d).hom.continuous).subtype_mk _⟩)
      (by ext s; rfl)
  have : IsIso (TopPair.Hom.fst f) := inferInstanceAs (IsIso eFst.hom)
  have hsnd : Function.Surjective (TopPair.Hom.snd f) := by
    rintro ⟨y, hy⟩
    have hnorm : ‖(y : Fin d → ℝ)‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    obtain ⟨s, hs⟩ := (norm_diskHomeomorphClosedBall_eq_one_iff
      ((diskHomeomorphClosedBall.{0} d).symm y)).mp (by rwa [Homeomorph.apply_symm_apply])
    refine ⟨s, Subtype.ext ?_⟩
    change diskHomeomorphClosedBall d (TopCat.diskBoundaryInclusion d s) = y
    rw [hs, Homeomorph.apply_symm_apply]
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd f hsnd
  exact asIso f

private def sigmaDiskHomeomorph (J : Type w) (d : ℕ) :
    (Σ _ : J, TopCat.disk.{w} d) ≃ₜ (Σ _ : J, closedBall (0 : Fin d → ℝ) 1) where
  toFun := Sigma.map id fun _ ↦ diskHomeomorphClosedBall.{w} d
  invFun := Sigma.map id fun _ ↦ (diskHomeomorphClosedBall.{w} d).symm
  left_inv := fun ⟨_, x⟩ ↦
    Sigma.ext rfl (heq_of_eq ((diskHomeomorphClosedBall.{w} d).symm_apply_apply x))
  right_inv := fun ⟨_, y⟩ ↦
    Sigma.ext rfl (heq_of_eq ((diskHomeomorphClosedBall.{w} d).apply_symm_apply y))
  continuous_toFun :=
    (continuous_sigma_map (f₁ := id)).mpr fun _ ↦ (diskHomeomorphClosedBall.{w} d).continuous
  continuous_invFun :=
    (continuous_sigma_map (f₁ := id)).mpr fun _ ↦ (diskHomeomorphClosedBall.{w} d).symm.continuous

private def sigmaDiskTopIso (J : Type w) (d : ℕ) :
    TopCat.of (Σ _ : J, TopCat.disk.{w} d) ≅
      TopCat.of (Σ _ : J, closedBall (0 : Fin d → ℝ) 1) :=
  TopCat.isoOfHomeo (sigmaDiskHomeomorph J d)

/-- Map of pairs `TopPair.sigma (fun _ : J ↦ diskBoundaryPair d) ⟶ sigmaDiskPair J d` applying
`diskHomeomorphClosedBall` on every summand. -/
def sigmaToSigmaDiskPair (J : Type w) (d : ℕ) :
    TopPair.sigma (fun _ : J ↦ diskBoundaryPair.{w} d) ⟶ sigmaDiskPair J d :=
  TopPair.ofHom (sigmaDiskTopIso J d).hom
    (TopCat.ofHom ⟨fun q ↦
      ⟨Sigma.map id (fun _ ↦ diskHomeomorphClosedBall d ∘ TopCat.diskBoundaryInclusion d) q,
        (norm_diskHomeomorphClosedBall_eq_one_iff _).mpr ⟨q.2, rfl⟩⟩,
      ((continuous_sigma_map (f₁ := id)).mpr fun _ ↦ (diskHomeomorphClosedBall d).continuous.comp
        (TopCat.diskBoundaryInclusion d).hom.continuous).subtype_mk _⟩)
    (by ext ⟨j, s⟩; rfl)

private lemma surjective_snd_sigmaToSigmaDiskPair (J : Type w) (d : ℕ) :
    Function.Surjective (TopPair.Hom.snd (sigmaToSigmaDiskPair J d)) := by
  rintro ⟨⟨j, y⟩, hy⟩
  obtain ⟨s, hs⟩ := (norm_diskHomeomorphClosedBall_eq_one_iff
    ((diskHomeomorphClosedBall.{w} d).symm y)).mp (by rwa [Homeomorph.apply_symm_apply])
  refine ⟨⟨j, s⟩, ?_⟩
  rw [sigmaToSigmaDiskPair]
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
  change diskHomeomorphClosedBall d (TopCat.diskBoundaryInclusion d s) = y
  rw [hs, Homeomorph.apply_symm_apply]

/-- Canonical isomorphism `sigmaDiskPair J d ≅ TopPair.sigma (fun _ : J ↦ diskBoundaryPair d)`. -/
def sigmaDiskPairIsoSigma (J : Type w) (d : ℕ) :
    sigmaDiskPair J d ≅ TopPair.sigma (fun _ : J ↦ diskBoundaryPair.{w} d) := by
  have : IsIso (TopPair.Hom.fst (sigmaToSigmaDiskPair J d)) := by
    rw [sigmaToSigmaDiskPair]
    exact inferInstanceAs (IsIso (sigmaDiskTopIso J d).hom)
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd
    (sigmaToSigmaDiskPair J d) (surjective_snd_sigmaToSigmaDiskPair J d)
  exact (asIso (sigmaToSigmaDiskPair J d)).symm

/-- The inverse morphism of `sigmaDiskPairIsoSigma J d` is `sigmaToSigmaDiskPair J d`. -/
@[simp]
lemma sigmaDiskPairIsoSigma_inv (J : Type w) (d : ℕ) :
    (sigmaDiskPairIsoSigma J d).inv = sigmaToSigmaDiskPair J d := by
  rw [sigmaDiskPairIsoSigma.eq_def]
  rfl

/-- When the index type `J` has a unique element, the constant disjoint union
`TopPair.sigma (fun _ : J ↦ Q)` is canonically isomorphic to `Q`. -/
def sigmaUniquePairIso (J : Type w) [Unique J] (Q : TopPair.{w}) :
    Q ≅ TopPair.sigma (fun _ : J ↦ Q) where
  hom := TopPair.sigmaι (fun _ : J ↦ Q) default
  inv := TopPair.ofHom
    (TopCat.ofHom ⟨fun p ↦ p.2, continuous_sigma fun _ ↦ continuous_id⟩)
    (TopCat.ofHom ⟨fun p ↦ p.2, continuous_sigma fun _ ↦ continuous_id⟩) rfl
  hom_inv_id := by ext x : 2 <;> rfl
  inv_hom_id := by
    ext ⟨j, x⟩ : 2 <;> exact Sigma.ext (Unique.eq_default j).symm (heq_of_eq rfl)

section CharacteristicMapExtraordinary

private abbrev cwSigmaShellPair (ι : Type w) (n : ℕ) : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
    {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖}

private abbrev cwSigmaOpenShellPair (ι : Type w) (n : ℕ) : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (Σ _ : ι, ball (0 : Fin n → ℝ) 1))
    {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖}

private lemma cw_continuous_norm_sigma_snd (ι : Type w) (n : ℕ) :
    Continuous fun p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 ↦ ‖(p.2 : Fin n → ℝ)‖ :=
  continuous_sigma fun _ ↦ continuous_norm.comp continuous_subtype_val

private lemma mapsTo_cw_shell_sphere (ι : Type w) (n : ℕ) :
    MapsTo (TopCat.ofHom (X := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1))
        (Y := TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)) ((sigmaRadialPush ι n).curry 1))
      {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} {p | ‖(p.2 : Fin n → ℝ)‖ = 1} := by
  intro x hx
  change ‖(((sigmaRadialPush ι n).curry 1 x).2 : Fin n → ℝ)‖ = 1
  rw [← (sigmaRadialHomotopy ι n).apply_one x]
  exact norm_sigmaRadialHomotopy_one ι n hx

private lemma mapsTo_cw_sphere_shell (ι : Type w) (n : ℕ) :
    MapsTo (𝟙 (TopCat.of (Σ _ : ι, closedBall (0 : Fin n → ℝ) 1)))
      {p | ‖(p.2 : Fin n → ℝ)‖ = 1} {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} :=
  fun _ hp ↦ sigma_sphere_subset_shell ι n hp

private def cwSigmaDiskPairToShell (ι : Type w) (n : ℕ) :
    sigmaDiskPair ι n ⟶ cwSigmaShellPair ι n :=
  TopPair.ofSubsetMap (𝟙 _) (mapsTo_cw_sphere_shell ι n)

private def cwSigmaShellToDiskPair (ι : Type w) (n : ℕ) :
    cwSigmaShellPair ι n ⟶ sigmaDiskPair ι n :=
  TopPair.ofSubsetMap (TopCat.ofHom ((sigmaRadialPush ι n).curry 1))
    (mapsTo_cw_shell_sphere ι n)

private lemma isIso_Hₚ_cwSigmaDiskPairToShell {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {κ : Type*} {c : ComplexShape κ} (HP : TopPair.HomologyPretheory.{w} C c)
    [HP.IsHomotopyInvariant] (ι : Type w) (n : ℕ) (i : κ) :
    IsIso ((HP.Hₚ i).map (cwSigmaDiskPairToShell ι n)) := by
  have h₁ : MapsTo (𝟙 _ ≫ TopCat.ofHom ((sigmaRadialPush ι n).curry 1))
      {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | ‖(p.2 : Fin n → ℝ)‖ = 1}
      {p | ‖(p.2 : Fin n → ℝ)‖ = 1} :=
    fun _ hp ↦ mapsTo_cw_shell_sphere ι n (sigma_sphere_subset_shell ι n hp)
  have h₂ : MapsTo (TopCat.ofHom ((sigmaRadialPush ι n).curry 1) ≫ 𝟙 _)
      {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖}
      {p | 2⁻¹ ≤ ‖(p.2 : Fin n → ℝ)‖} :=
    fun _ hp ↦ sigma_sphere_subset_shell ι n (mapsTo_cw_shell_sphere ι n hp)
  refine HP.isIso_Hₚ_map_of_homotopy (cwSigmaDiskPairToShell ι n)
    (cwSigmaShellToDiskPair ι n) ?_ ?_ i
  · rw [cwSigmaDiskPairToShell, cwSigmaShellToDiskPair, ← TopPair.ofSubsetMap_comp _ _ _ _ h₁,
      ← TopPair.ofSubsetMap_id (fun _ hx ↦ hx)]
    refine TopPair.ofSubsetHomotopy (sigmaRadialHomotopy ι n).symm fun t p hp ↦ ?_
    change ‖((sigmaRadialHomotopy ι n (σ t, p)).2 : Fin n → ℝ)‖ = 1
    rw [coe_sigmaRadialHomotopy_apply, radialPush_of_norm_eq_one (by norm_num) (by norm_num) _ hp]
    exact hp
  · rw [cwSigmaDiskPairToShell, cwSigmaShellToDiskPair, ← TopPair.ofSubsetMap_comp _ _ _ _ h₂,
      ← TopPair.ofSubsetMap_id (fun _ hx ↦ hx)]
    refine TopPair.ofSubsetHomotopy (sigmaRadialHomotopy ι n).symm fun t p hp ↦ ?_
    change 2⁻¹ ≤ ‖((sigmaRadialHomotopy ι n (σ t, p)).2 : Fin n → ℝ)‖
    rw [Set.mem_ofPred_eq] at hp
    exact hp.trans (norm_le_norm_sigmaRadialHomotopy ι n _ p)

private def cwSigmaOpenShellToShell (ι : Type w) (n : ℕ) :
    cwSigmaOpenShellPair ι n ⟶ cwSigmaShellPair ι n :=
  TopPair.ofHom (TopCat.ofHom ⟨Sigma.map id fun _ ↦ inclusion ball_subset_closedBall,
      continuous_sigma_map.mpr fun _ ↦ continuous_inclusion ball_subset_closedBall⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨Sigma.map id (fun _ ↦ inclusion ball_subset_closedBall) p.1, p.2⟩,
      ((continuous_sigma_map.mpr fun _ ↦ continuous_inclusion ball_subset_closedBall).comp
        continuous_subtype_val).subtype_mk _⟩)
    rfl

private lemma isExcisive_cwSigmaOpenShellToShell (ι : Type w) (n : ℕ) :
    TopPair.IsExcisive (cwSigmaOpenShellToShell ι n) := by
  have hemb : IsEmbedding (@Sigma.map ι ι (fun _ ↦ ball (0 : Fin n → ℝ) 1)
      (fun _ ↦ closedBall (0 : Fin n → ℝ) 1) id fun _ ↦ inclusion ball_subset_closedBall) :=
    (isEmbedding_sigmaMap Function.injective_id).mpr fun _ ↦ IsEmbedding.inclusion _
  have hcompl : (Set.range (TopPair.Hom.fst (cwSigmaOpenShellToShell ι n)))ᶜ =
      {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | ‖(p.2 : Fin n → ℝ)‖ = 1} := by
    ext ⟨j, y⟩
    constructor
    · intro h
      have hle : ‖(y : Fin n → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
      rcases hle.lt_or_eq with hlt | heq
      · exact (h ⟨⟨j, ⟨y.1, mem_ball_zero_iff.mpr hlt⟩⟩, rfl⟩).elim
      · exact heq
    · rintro (heq : ‖(y : Fin n → ℝ)‖ = 1) ⟨⟨i, z⟩, hiz⟩
      have hyz : (z : Fin n → ℝ) = y.1 :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp hiz).2)
      have hlt : ‖(z : Fin n → ℝ)‖ < 1 := mem_ball_zero_iff.mp z.2
      rw [hyz, heq] at hlt
      exact lt_irrefl 1 hlt
  refine TopPair.isExcisive_of_isClosed_compl _ hemb ?_ ?_ ?_
  · rintro ⟨j, y⟩ ⟨⟨q, hqS⟩, hq⟩
    have hq' : q = ⟨j, inclusion ball_subset_closedBall y⟩ := hq
    have hy : (2 : ℝ)⁻¹ ≤ ‖(y : Fin n → ℝ)‖ := by
      rw [hq'] at hqS
      exact hqS
    exact ⟨⟨⟨j, y⟩, hy⟩, rfl⟩
  · rw [hcompl]
    exact isClosed_eq (cw_continuous_norm_sigma_snd ι n) continuous_const
  · rw [hcompl]
    have hopen : IsOpen {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖} :=
      isOpen_lt continuous_const (cw_continuous_norm_sigma_snd ι n)
    have hsub : {p : Σ _ : ι, closedBall (0 : Fin n → ℝ) 1 | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖} ⊆
        Set.range (cwSigmaShellPair ι n).map := by
      rintro p (hp : 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖)
      exact ⟨⟨p, hp.le⟩, rfl⟩
    intro p (hp : ‖(p.2 : Fin n → ℝ)‖ = 1)
    have hp' : (2 : ℝ)⁻¹ < ‖(p.2 : Fin n → ℝ)‖ := by
      rw [hp]
      norm_num
    exact interior_maximal hsub hopen hp'

section RelCW

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- In any homotopy-invariant homology pretheory, the radial neighborhood thickening
`TauCeti.skeletonPairToNeighborhood C m` induces an isomorphism on relative homology in every
degree. -/
theorem isIso_Hₚ_map_skeletonPairToNeighborhood {A : Type u} [Category.{v} A]
    [HasZeroMorphisms A] {κ : Type*} {c : ComplexShape κ}
    (HP : TopPair.HomologyPretheory.{w} A c) [HP.IsHomotopyInvariant] (m : ℕ) (i : κ) :
    IsIso ((HP.Hₚ i).map (skeletonPairToNeighborhood C m)) :=
  HP.isIso_Hₚ_map_of_homotopy (skeletonPairToNeighborhood C m)
    (skeletonNeighborhoodToPair C m)
    (skeletonPairToNeighborhoodHomotopy C m)
    (skeletonNeighborhoodToPairHomotopy C m) i

private def cwSigmaCharacteristicMap (n : ℕ) :
    C(Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1, skeletonLT C ((n + 1 : ℕ) : ℕ∞)) where
  toFun p := ⟨map n p.1 p.2, map_mem_skeletonLT_succ p.1 (mem_closedBall_zero_iff.mp p.2.2)⟩
  continuous_toFun := (continuous_sigma fun i ↦ (continuousOn n i).domRestrict).subtype_mk _

private def cwSigmaShellToNeighborhood (n : ℕ) :
    cwSigmaShellPair (cell C n) n ⟶ skeletonNeighborhoodPair C n :=
  TopPair.ofHom (TopCat.ofHom (cwSigmaCharacteristicMap C n))
    (TopCat.ofHom ⟨fun p ↦ ⟨map n p.1.1 p.1.2,
      (map_mem_skeletonNeighborhood_iff p.1.1 (mem_closedBall_zero_iff.mp p.1.2.2)).mpr p.2⟩,
      (continuous_subtype_val.comp ((cwSigmaCharacteristicMap C n).continuous.comp
        continuous_subtype_val)).subtype_mk _⟩)
    rfl

private lemma isExcisive_cwSigmaOpenShellToNeighborhood (n : ℕ) :
    TopPair.IsExcisive
      (cwSigmaOpenShellToShell (cell C n) n ≫ cwSigmaShellToNeighborhood C n) := by
  have hsub : (⋃ j : cell C n, openCell (C := C) n j) ⊆
      (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
    rw [← skeletonLT_succ_diff_skeletonLT n]
    exact sdiff_subset
  have hfst_eq : ⇑(ConcreteCategory.hom (TopPair.Hom.fst
      (cwSigmaOpenShellToShell (cell C n) n ≫ cwSigmaShellToNeighborhood C n))) =
      inclusion hsub ∘ iUnionOpenCellHomeomorph (C := C) n := by
    funext p
    exact Subtype.ext (iUnionOpenCellHomeomorph_apply n p).symm
  have hemb : IsEmbedding (TopPair.Hom.fst
      (cwSigmaOpenShellToShell (cell C n) n ≫ cwSigmaShellToNeighborhood C n)) := by
    rw [hfst_eq]
    exact (IsEmbedding.inclusion hsub).comp (iUnionOpenCellHomeomorph (C := C) n).isEmbedding
  have hcompl : (Set.range (TopPair.Hom.fst
      (cwSigmaOpenShellToShell (cell C n) n ≫ cwSigmaShellToNeighborhood C n)))ᶜ =
      (Subtype.val ⁻¹' (skeletonLT C n : Set X) :
        Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) := by
    ext x
    constructor
    · intro hx
      obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_or_exists_map x.2
      · exact hx'
      · exact (hx ⟨⟨j, ⟨y, mem_ball_zero_iff.mpr hy⟩⟩, Subtype.ext hxy⟩).elim
    · rintro (hx : x.1 ∈ (skeletonLT C n : Set X)) ⟨⟨j, y⟩, hxy⟩
      have hxmap : map n j y = x.1 := congrArg Subtype.val hxy
      exact map_notMem_skeletonLT j (mem_ball_zero_iff.mp y.2) (hxmap.symm ▸ hx)
  have hrange_map : Set.range (skeletonNeighborhoodPair C n).map =
      (Subtype.val ⁻¹' skeletonNeighborhood C n :
        Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
  refine TopPair.isExcisive_of_isClosed_compl _ hemb ?_ ?_ ?_
  · rintro ⟨j, y⟩ ⟨⟨q, hqN⟩, hq⟩
    have hqy : q = map n j y :=
      congrArg (fun z : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) ↦ z.1) hq
    have hy : map n j y ∈ skeletonNeighborhood C n := hqy ▸ hqN
    exact ⟨⟨⟨j, y⟩, (map_mem_skeletonNeighborhood_iff j (mem_ball_zero_iff.mp y.2).le).mp hy⟩, rfl⟩
  · rw [hcompl]
    exact (skeletonLT C n).closed.preimage continuous_subtype_val
  · rw [hcompl, hrange_map]
    exact skeletonLT_subset_interior_skeletonNeighborhood C n

/-- In every homotopy-invariant homology pretheory satisfying categorical excision (in particular,
in every extraordinary Eilenberg–Steenrod homology theory), the characteristic pair map
`TauCeti.characteristicPairMap C m : ∐ⱼ (Dᵐ, Sᵐ⁻¹) ⟶ (Cᵐ, Cᵐ⁻¹)` of any relative CW complex in a
Hausdorff space induces an isomorphism on relative homology in every degree `i`. -/
theorem isIso_Hₚ_map_characteristicPairMap {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    {κ : Type*} {c : ComplexShape κ} (HP : TopPair.HomologyPretheory.{w} A c)
    [HP.IsHomotopyInvariant] [HP.HasExcisionIso] (m : ℕ) (i : κ) :
    IsIso ((HP.Hₚ i).map (characteristicPairMap C m)) := by
  have hsq : characteristicPairMap C m ≫ skeletonPairToNeighborhood C m =
      cwSigmaDiskPairToShell (cell C m) m ≫ cwSigmaShellToNeighborhood C m := by
    ext x : 2
    · obtain ⟨⟨j, y⟩, hy⟩ := x
      have ha : (TopPair.Hom.snd (cwSigmaDiskPairToShell (cell C m) m) ⟨⟨j, y⟩, hy⟩).1 =
          ⟨j, y⟩ := TopPair.ofSubsetMap_snd_apply _ _ _
      refine Subtype.ext ?_
      have h1 := skeletonPairToNeighborhood_snd_apply C m
        (TopPair.Hom.snd (characteristicPairMap C m) ⟨⟨j, y⟩, hy⟩)
      have h2 := characteristicPairMap_snd_apply C m ⟨⟨j, y⟩, hy⟩
      exact (h1.trans h2).trans
        (congrArg (fun p : Σ _ : cell C m, closedBall (0 : Fin m → ℝ) 1 ↦ map m p.1 p.2) ha.symm)
    · have h1 : (ConcreteCategory.hom (Y := TopCat.of (skeletonLT C (m + 1)))
          (TopPair.Hom.fst (skeletonPairToNeighborhood C m))
          (TopPair.Hom.fst (characteristicPairMap C m) x)).1 =
          (ConcreteCategory.hom (Y := TopCat.of (skeletonLT C (m + 1)))
            (TopPair.Hom.fst (characteristicPairMap C m)) x).1 :=
        congrArg Subtype.val (skeletonPairToNeighborhood_fst_apply C m _)
      have h2 := characteristicPairMap_fst_apply C m x
      have h3 : TopPair.Hom.fst (cwSigmaDiskPairToShell (cell C m) m) x = x :=
        TopPair.ofSubsetMap_fst_apply _ (mapsTo_cw_sphere_shell (cell C m) m) x
      exact Subtype.ext ((h1.trans h2).trans
        (congrArg (fun z ↦ (TopPair.Hom.fst (cwSigmaShellToNeighborhood C m) z).1) h3).symm)
  have := isExcisive_cwSigmaOpenShellToShell (cell C m) m
  have := isExcisive_cwSigmaOpenShellToNeighborhood C m
  have hcomp_open : IsIso ((HP.Hₚ i).map (cwSigmaOpenShellToShell (cell C m) m) ≫
      (HP.Hₚ i).map (cwSigmaShellToNeighborhood C m)) := by
    rw [← CategoryTheory.Functor.map_comp]
    exact HP.isIso_of_isExcisive _ i
  have := HP.isIso_of_isExcisive (cwSigmaOpenShellToShell (cell C m) m) i
  have := IsIso.of_isIso_comp_left ((HP.Hₚ i).map (cwSigmaOpenShellToShell (cell C m) m))
    ((HP.Hₚ i).map (cwSigmaShellToNeighborhood C m))
  have := isIso_Hₚ_cwSigmaDiskPairToShell HP (cell C m) m i
  have := isIso_Hₚ_map_skeletonPairToNeighborhood C HP m i
  have hcomp : IsIso ((HP.Hₚ i).map (characteristicPairMap C m) ≫
      (HP.Hₚ i).map (skeletonPairToNeighborhood C m)) := by
    rw [← CategoryTheory.Functor.map_comp, hsq, CategoryTheory.Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right ((HP.Hₚ i).map (characteristicPairMap C m))
    ((HP.Hₚ i).map (skeletonPairToNeighborhood C m))

end RelCW

end CharacteristicMapExtraordinary

section SphereCWHelpers

/-- Ambient `(m + 2)`-dimensional Euclidean space in universe `w` carrying the CW presentation
`TauCeti.sphereCWSet m` of the `(m + 1)`-sphere. -/
abbrev sphereCWAmbient (m : ℕ) : Type w :=
  EuclideanSpace ℝ (ULift.{w} (Fin (m + 2)))

/-- Unit `(m + 1)`-sphere in `TauCeti.sphereCWAmbient m`, equipped with the canonical two-cell CW
structure from `TauCeti.sphereCWComplex`. -/
abbrev sphereCWSet (m : ℕ) : Set (sphereCWAmbient.{w} m) :=
  sphere (0 : sphereCWAmbient.{w} m) 1

/-- Canonical CW-complex structure on `TauCeti.sphereCWSet m` with one `0`-cell and one
`(m + 1)`-cell. -/
instance instCWComplexSphereCWSet (m : ℕ) : CWComplex (sphereCWSet.{w} m) :=
  sphereCWComplex (by simp : Fintype.card (ULift.{w} (Fin (m + 2))) = m + 2)

/-- `TauCeti.sphereCWSet m` has a unique `(m + 1)`-cell. -/
instance instUniqueCellSphereCWSet (m : ℕ) :
    Unique (cell (sphereCWSet.{w} m) (m + 1)) := by
  have hncard : Nat.card (cell (sphereCWSet.{w} m) (m + 1)) = 1 := by
    simpa [sphereCWSet] using nat_card_cell_sphereCWComplex
      (by simp : Fintype.card (ULift.{w} (Fin (m + 2))) = m + 2) (m + 1)
  obtain ⟨hsub, hne⟩ := Nat.card_eq_one_iff_unique.mp hncard
  exact @Unique.mk' _ ⟨hne.some⟩ hsub

/-- The `m`-skeleton (`skeletonLT` at `m + 1`) of `TauCeti.sphereCWSet m` consists solely of the
`0`-cell pole `TauCeti.spherePole`. -/
lemma sphereCWSet_skeletonLT_bot (m : ℕ) :
    (skeletonLT (sphereCWSet.{w} m) ((m + 1 : ℕ) : ℕ∞) : Set (sphereCWAmbient.{w} m)) =
      {spherePole (by simp : Fintype.card (ULift.{w} (Fin (m + 2))) = m + 2)} :=
  skeletonLT_sphereCWComplex
    (by simp : Fintype.card (ULift.{w} (Fin (m + 2))) = m + 2)
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)) le_rfl

/-- The subcomplex `skeletonLT (m + 1)` of `TauCeti.sphereCWSet m` is a subsingleton. -/
instance instSubsingletonSphereCWSkeletonSnd (m : ℕ) :
    Subsingleton (skeletonPair (sphereCWSet.{w} m) (m + 1)).snd := by
  change Subsingleton ↥(skeletonLT (sphereCWSet.{w} m) ((m + 1 : ℕ) : ℕ∞) :
    Set (sphereCWAmbient.{w} m))
  rw [sphereCWSet_skeletonLT_bot m]
  infer_instance

/-- The subcomplex `skeletonLT (m + 1)` of `TauCeti.sphereCWSet m` is nonempty (containing the
pole). -/
instance instNonemptySphereCWSkeletonSnd (m : ℕ) :
    Nonempty (skeletonPair (sphereCWSet.{w} m) (m + 1)).snd :=
  ⟨⟨spherePole (by simp : Fintype.card (ULift.{w} (Fin (m + 2))) = m + 2),
    (sphereCWSet_skeletonLT_bot m).symm ▸ Set.mem_singleton _⟩⟩

/-- Canonical isomorphism identifying the total space of `skeletonPair (sphereCWSet m) (m + 1)`
with the Euclidean sphere `TopCat.diskBoundary (m + 2)`. -/
def sphereCWSkeletonFstIso (m : ℕ) :
    (skeletonPair (sphereCWSet.{w} m) (m + 1)).fst ≅ TopCat.diskBoundary.{w} (m + 2) := by
  have htop : (skeletonLT (sphereCWSet.{w} m) ((m + 2 : ℕ) : ℕ∞) :
      Set (sphereCWAmbient.{w} m)) = sphereCWSet.{w} m :=
    skeletonLT_eq_complex_of_isEmpty_cell (sphereCWSet.{w} m) (m + 2)
      fun j hj ↦ isEmpty_cell_sphereCWComplex
        (by simp : Fintype.card (ULift.{w} (Fin (m + 2))) = m + 2) hj
  exact TopCat.isoOfHomeo
    (X := (skeletonPair (sphereCWSet.{w} m) (m + 1)).fst)
    (Y := TopCat.diskBoundary.{w} (m + 2))
    ((Homeomorph.setCongr htop).trans (diskBoundaryHomeomorph (m + 2)).symm)

end SphereCWHelpers

end TauCeti
