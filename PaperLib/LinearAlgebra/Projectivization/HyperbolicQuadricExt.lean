module

public import PaperLib.LinearAlgebra.Projectivization.QuadricOvoid
public import PaperLib.LinearAlgebra.QuadraticForm.CharTwoClassification
public import PaperLib.LinearAlgebra.QuadraticForm.PolarNeutral
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Projective Hyperbolic Quadrics, Generators, Ovoids, and Orthogonal Sections

This module develops coordinate-free projective geometry on hyperbolic quadrics and neutral
quadratic spaces over arbitrary fields `K` (including characteristic `2`), building on
`PaperLib.LinearAlgebra.Projectivization.QuadricOvoid`,
`PaperLib.LinearAlgebra.QuadraticForm.CharTwoClassification`, and
`PaperLib.LinearAlgebra.QuadraticForm.PolarNeutral`:

1. **Projective polar orthogonal complements and standard hyperbolic generators**:
   `Projectivization.polarOrthogonal`, its dimension identity
   `Projectivization.finrank_submodule_add_finrank_polarOrthogonal`, and the canonical left
   generator `Projectivization.stdHyperbolicLeft` of `QuadraticForm.hyperbolicSpace K m`.
2. **Generators of projective quadrics and characteristic-free normal form**:
   `Projectivization.IsQuadricGenerator`, equivalence with quadratic Lagrangians and
   half-dimension totally isotropic subspaces in neutral spaces, extension of any totally isotropic
   subspace to a generator, and mapping any generator onto `stdHyperbolicLeft` via an isometry.
3. **Concrete non-vacuity witnesses**: positive and negative witnesses for `IsQuadricGenerator`
   over `ℚ`.

## Main declarations

* `Projectivization.polarOrthogonal`,
  `Projectivization.finrank_submodule_add_finrank_polarOrthogonal`,
  `Projectivization.stdHyperbolicLeftSubmodule`, `Projectivization.stdHyperbolicLeft`.
* `Projectivization.subset_projectiveQuadric_iff_isTotallyIsotropic`,
  `Projectivization.IsQuadricGenerator`, `Projectivization.isQuadricGenerator_stdHyperbolicLeft`,
  `Projectivization.isQuadricGenerator_iff_isQuadraticLagrangian`,
  `Projectivization.isQuadricGenerator_iff_finrank_eq`,
  `Projectivization.exists_isQuadricGenerator_le_of_isTotallyIsotropic`,
  `Projectivization.exists_compl_and_isometryEquiv_hyperbolicSpace_of_isQuadricGenerator`,
  `Projectivization.exists_isometryEquiv_hyperbolicSpace_of_isQuadricGenerator`.
* `Projectivization.exists_isQuadricGenerator_and_not_rat`.
-/

public section

open scoped LinearAlgebra.Projectivization
open QuadraticMap

namespace Projectivization

/-! ### 1. Projective polar orthogonal complements and standard hyperbolic spaces -/

section PolarOrthogonal

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The projective polar-orthogonal complement `L^⊥ ⊆ ℙ K V` of a projective subspace
`L : Subspace K V` with respect to a quadratic form `Q : QuadraticForm K V`. -/
def polarOrthogonal (Q : QuadraticForm K V) (L : Subspace K V) : Subspace K V :=
  (LinearMap.BilinForm.orthogonal Q.polarBilin L.submodule).projectivization

/-- Definitional unfolding of `Projectivization.polarOrthogonal`. -/
theorem polarOrthogonal_def (Q : QuadraticForm K V) (L : Subspace K V) :
    polarOrthogonal Q L =
      (LinearMap.BilinForm.orthogonal Q.polarBilin L.submodule).projectivization := by rfl

/-- The underlying submodule of `polarOrthogonal Q L` is `Q.polarBilin.orthogonal L.submodule`. -/
@[simp, grind =]
theorem submodule_polarOrthogonal (Q : QuadraticForm K V) (L : Subspace K V) :
    (polarOrthogonal Q L).submodule = LinearMap.BilinForm.orthogonal Q.polarBilin L.submodule :=
  Subspace.submodule.apply_symm_apply _

/-- Membership characterization of `polarOrthogonal Q L`. -/
@[simp, grind =]
theorem mem_polarOrthogonal_iff {Q : QuadraticForm K V} {L : Subspace K V} {p : ℙ K V} :
    p ∈ polarOrthogonal Q L ↔ ∀ r ∈ L, ArePolarOrthogonal Q r p := by
  induction p using ind with | h v hv =>
  rw [polarOrthogonal_def, Submodule.mk_mem_projectivization_iff,
    LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h r hr
    induction r using ind with | h u hu =>
    rw [arePolarOrthogonal_mk_iff hu hv]
    exact h u ((Subspace.mem_submodule_iff L hu).mpr hr)
  · intro h u hu
    by_cases hu0 : u = 0
    · subst hu0; simp
    · exact (arePolarOrthogonal_mk_iff hu0 hv).mp (h (mk K u hu0)
        ((Subspace.mem_submodule_iff L hu0).mp hu))

/-- Point-orthogonality characterization of `polarOrthogonal Q (Subspace.span {r})`. -/
@[grind =]
theorem mem_polarOrthogonal_span_singleton_iff {Q : QuadraticForm K V} {r p : ℙ K V} :
    p ∈ polarOrthogonal Q (Subspace.span {r}) ↔ ArePolarOrthogonal Q r p := by
  rw [mem_polarOrthogonal_iff]
  refine ⟨fun h ↦ h r (Subspace.subset_span {r} rfl), fun h x hx ↦ ?_⟩
  have hsub : x.submodule ≤ r.submodule := by
    have := (Submodule.mem_projectivization_iff_submodule_le (Subspace.span {r}).submodule x).mp
      (by rwa [Subspace.submodule.symm_apply_apply])
    rwa [Subspace.submodule_span_singleton] at this
  exact fun u hu v hv ↦ h u (hsub hu) v hv

/-- Complementary dimension identity `finrank L + finrank (polarOrthogonal Q L) = finrank V`
for a finite-dimensional polar-regular quadratic form `Q`. -/
theorem finrank_submodule_add_finrank_polarOrthogonal [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular) (L : Subspace K V) :
    Module.finrank K L.submodule + Module.finrank K (polarOrthogonal Q L).submodule =
      Module.finrank K V := by
  rw [submodule_polarOrthogonal]
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := Q.polarBilin) L.submodule
  have hker : LinearMap.ker Q.polarBilin = ⊥ := LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ.1
  rw [hker, inf_bot_eq, finrank_bot, add_zero] at h
  exact h

/-- Double polar-orthogonal recovery `polarOrthogonal Q (polarOrthogonal Q L) = L` in finite
dimensions for a polar-regular quadratic form `Q`. -/
@[simp]
theorem polarOrthogonal_polarOrthogonal [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.IsPolarRegular) (L : Subspace K V) :
    polarOrthogonal Q (polarOrthogonal Q L) = L := by
  apply Subspace.submodule.injective
  rw [submodule_polarOrthogonal, submodule_polarOrthogonal]
  exact LinearMap.BilinForm.orthogonal_orthogonal hQ Q.isSymm_polarBilin.isRefl L.submodule

end PolarOrthogonal

section StandardHyperbolic

/-- The standard totally isotropic left submodule `{(x, 0)}` in `(Fin m → K) × (Fin m → K)`. -/
def stdHyperbolicLeftSubmodule (K : Type*) [Field K] (m : ℕ) :
    Submodule K ((Fin m → K) × (Fin m → K)) :=
  LinearMap.range (LinearMap.inl K (Fin m → K) (Fin m → K))

/-- Definitional unfolding of `stdHyperbolicLeftSubmodule`. -/
theorem stdHyperbolicLeftSubmodule_def (K : Type*) [Field K] (m : ℕ) :
    stdHyperbolicLeftSubmodule K m = LinearMap.range (LinearMap.inl K (Fin m → K) (Fin m → K)) := by
  rfl

/-- Membership characterization of `stdHyperbolicLeftSubmodule`. -/
@[simp, grind =]
theorem mem_stdHyperbolicLeftSubmodule_iff {K : Type*} [Field K] {m : ℕ}
    {v : (Fin m → K) × (Fin m → K)} :
    v ∈ stdHyperbolicLeftSubmodule K m ↔ v.2 = 0 := by
  simp only [stdHyperbolicLeftSubmodule_def, LinearMap.mem_range, LinearMap.coe_inl]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ rfl, fun hv ↦ ⟨v.1, Prod.ext rfl hv.symm⟩⟩

/-- Dimension of `stdHyperbolicLeftSubmodule K m`. -/
@[simp]
theorem finrank_stdHyperbolicLeftSubmodule (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (stdHyperbolicLeftSubmodule K m) = m := by
  rw [stdHyperbolicLeftSubmodule_def, LinearMap.finrank_range_of_inj]
  · simp
  · intro x y h; exact congrArg Prod.fst h

/-- The standard generator `stdHyperbolicLeft K m` of `QuadraticForm.hyperbolicSpace K m`,
consisting of all projective points `[(x, 0)]`. -/
def stdHyperbolicLeft (K : Type*) [Field K] (m : ℕ) :
    Subspace K ((Fin m → K) × (Fin m → K)) :=
  (stdHyperbolicLeftSubmodule K m).projectivization

/-- Definitional unfolding of `Projectivization.stdHyperbolicLeft`. -/
theorem stdHyperbolicLeft_def (K : Type*) [Field K] (m : ℕ) :
    stdHyperbolicLeft K m = (stdHyperbolicLeftSubmodule K m).projectivization := by rfl

/-- The underlying submodule of `stdHyperbolicLeft K m` is `stdHyperbolicLeftSubmodule K m`. -/
@[simp, grind =]
theorem submodule_stdHyperbolicLeft (K : Type*) [Field K] (m : ℕ) :
    (stdHyperbolicLeft K m).submodule = stdHyperbolicLeftSubmodule K m :=
  Subspace.submodule.apply_symm_apply _

/-- Homogeneous-representative membership criterion for `stdHyperbolicLeft K m`. -/
@[simp, grind =]
theorem mk_mem_stdHyperbolicLeft_iff {K : Type*} [Field K] {m : ℕ}
    {v : (Fin m → K) × (Fin m → K)} (hv : v ≠ 0) :
    mk K v hv ∈ stdHyperbolicLeft K m ↔ v.2 = 0 := by
  rw [stdHyperbolicLeft_def, Submodule.mk_mem_projectivization_iff,
    mem_stdHyperbolicLeftSubmodule_iff]

/-- The standard left subspace `stdHyperbolicLeft K m` lies on
`projectiveQuadric (QuadraticForm.hyperbolicSpace K m)`. -/
theorem stdHyperbolicLeft_subset_projectiveQuadric (K : Type*) [Field K] (m : ℕ) :
    (stdHyperbolicLeft K m : Set _) ⊆ projectiveQuadric (QuadraticForm.hyperbolicSpace K m) := by
  intro p hp v hv
  have hv_mem : v ∈ stdHyperbolicLeftSubmodule K m := by
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · rw [← submodule_stdHyperbolicLeft K m, Subspace.mem_submodule_iff _ hv0]
      have hp_sub : p.submodule ≤ (stdHyperbolicLeft K m).submodule := by
        have := (Submodule.mem_projectivization_iff_submodule_le
          (stdHyperbolicLeft K m).submodule p).mp (by rwa [Subspace.submodule.symm_apply_apply])
        exact this
      exact (Subspace.mem_submodule_iff _ hv0).mp (hp_sub hv)
  rw [QuadraticForm.hyperbolicSpace_apply, mem_stdHyperbolicLeftSubmodule_iff.mp hv_mem]
  simp

/-- `stdHyperbolicLeftSubmodule K m` is a quadratic Lagrangian of `hyperbolicSpace K m`. -/
theorem isQuadraticLagrangian_stdHyperbolicLeftSubmodule (K : Type*) [Field K] (m : ℕ) :
    (QuadraticForm.hyperbolicSpace K m).IsQuadraticLagrangian (stdHyperbolicLeftSubmodule K m) := by
  refine ⟨isTotallyIsotropic_iff.mpr fun v hv ↦ ?_, ?_⟩
  · rw [QuadraticForm.hyperbolicSpace_apply, mem_stdHyperbolicLeftSubmodule_iff.mp hv]; simp
  · rw [PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq]
    ext ⟨x, y⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_stdHyperbolicLeftSubmodule_iff]
    constructor
    · intro hx
      ext j
      simpa [QuadraticForm.polarBilin_hyperbolicSpace_apply, Pi.single_apply] using
        hx (Pi.single j 1, 0) (mem_stdHyperbolicLeftSubmodule_iff.mpr rfl)
    · intro hy v hv
      rw [QuadraticForm.polarBilin_hyperbolicSpace_apply,
        mem_stdHyperbolicLeftSubmodule_iff.mp hv, hy]
      simp

/-- Every hyperbolic space `QuadraticForm.hyperbolicSpace K m` is polar-regular and neutral in
arbitrary characteristic. -/
theorem isNeutral_hyperbolicSpace (K : Type*) [Field K] (m : ℕ) :
    (QuadraticForm.hyperbolicSpace K m).IsNeutral :=
  ⟨QuadraticForm.nondegenerate_polarBilin_hyperbolicSpace K m,
    ⟨stdHyperbolicLeftSubmodule K m, isQuadraticLagrangian_stdHyperbolicLeftSubmodule K m⟩⟩

/-- Isometric equivalence between `QuadraticForm.polarHyperbolicPlane R` (`x 0 * x 1`) and
`QuadraticForm.hyperbolicPlaneForm R` (`x.1 * x.2`). -/
def polarHyperbolicPlaneEquivHyperbolicPlaneForm (R : Type*) [CommRing R] :
    (QuadraticForm.polarHyperbolicPlane R).IsometryEquiv
      (QuadraticForm.hyperbolicPlaneForm R) where
  toLinearEquiv := LinearEquiv.finTwoArrow R R
  map_app' _ := rfl

/-- Isometric equivalence between `QuadraticMap.pi (fun _ : Fin m ↦ polarHyperbolicPlane R)` and
`QuadraticForm.hyperbolicSpace R m`. -/
def piPolarHyperbolicPlaneEquivHyperbolicSpace (R : Type*) [CommRing R] (m : ℕ) :
    (QuadraticMap.pi fun _ : Fin m ↦ QuadraticForm.polarHyperbolicPlane R).IsometryEquiv
      (QuadraticForm.hyperbolicSpace R m) :=
  (QuadraticMap.IsometryEquiv.pi fun _ ↦ polarHyperbolicPlaneEquivHyperbolicPlaneForm R).trans
    (QuadraticForm.hyperbolicSpaceEquivPi R m).symm

/-- A finite-dimensional quadratic space `(V, Q)` over any field `K` is neutral iff it is
equivalent to `QuadraticForm.hyperbolicSpace K m` for some `m : ℕ`. -/
theorem isNeutral_iff_exists_equivalent_hyperbolicSpace {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V} :
    Q.IsNeutral ↔ ∃ m : ℕ, Q.Equivalent (QuadraticForm.hyperbolicSpace K m) := by
  rw [QuadraticForm.isNeutral_iff_exists_pi_polarHyperbolicPlane]
  exact exists_congr fun m ↦
    ⟨fun h ↦ h.trans ⟨piPolarHyperbolicPlaneEquivHyperbolicSpace K m⟩,
      fun h ↦ h.trans ⟨(piPolarHyperbolicPlaneEquivHyperbolicSpace K m).symm⟩⟩

/-- If `Q : QuadraticForm K V` is neutral and `Module.finrank K V = 2 * m`, then `Q` is
isometrically equivalent to `QuadraticForm.hyperbolicSpace K m`. -/
theorem exists_isometryEquiv_hyperbolicSpace_of_isNeutral {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V} (hN : Q.IsNeutral) {m : ℕ}
    (hdim : Module.finrank K V = 2 * m) :
    Nonempty (Q.IsometryEquiv (QuadraticForm.hyperbolicSpace K m)) := by
  obtain ⟨k, ⟨e⟩⟩ := isNeutral_iff_exists_equivalent_hyperbolicSpace.mp hN
  have hrank : Module.finrank K V = 2 * k := by
    simpa [Module.finrank_prod, Module.finrank_fin_fun, two_mul] using e.toLinearEquiv.finrank_eq
  have hkm : k = m := by omega
  subst hkm
  exact ⟨e⟩

end StandardHyperbolic

/-! ### 2. Generators of projective quadrics and characteristic-free normal form -/

section Generators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A projective subspace `L : Subspace K V` is contained in `projectiveQuadric Q` iff
`L.submodule` is totally isotropic for `Q`. -/
theorem subset_projectiveQuadric_iff_isTotallyIsotropic {Q : QuadraticForm K V}
    (L : Subspace K V) :
    ((L : Set (ℙ K V)) ⊆ projectiveQuadric Q) ↔ Q.IsTotallyIsotropic L.submodule := by
  rw [isTotallyIsotropic_iff]
  refine ⟨fun hL v hv ↦ ?_, fun hL p hp v hv ↦ ?_⟩
  · by_cases hv0 : v = 0
    · subst hv0; simp
    · exact (mk_mem_projectiveQuadric_iff hv0).mp (hL ((Subspace.mem_submodule_iff L hv0).mp hv))
  · by_cases hv0 : v = 0
    · subst hv0; simp
    · exact hL v ((Subspace.mem_submodule_iff L hv0).mpr (by
        have hsub : p.submodule ≤ L.submodule :=
          (Submodule.mem_projectivization_iff_submodule_le L.submodule p).mp
            (by rwa [Subspace.submodule.symm_apply_apply])
        exact (Subspace.mem_submodule_iff L hv0).mp (hsub hv)))

/-- A projective subspace `G : Subspace K V` is a *generator* of `projectiveQuadric Q` if its
underlying submodule `G.submodule` is maximal among totally isotropic submodules of `Q`. -/
def IsQuadricGenerator (Q : QuadraticForm K V) (G : Subspace K V) : Prop :=
  Maximal Q.IsTotallyIsotropic G.submodule

/-- Definitional unfolding of `Projectivization.IsQuadricGenerator`. -/
theorem isQuadricGenerator_def (Q : QuadraticForm K V) (G : Subspace K V) :
    IsQuadricGenerator Q G = Maximal Q.IsTotallyIsotropic G.submodule := by rfl

/-- Characterization of `Projectivization.IsQuadricGenerator`. -/
@[grind =]
theorem isQuadricGenerator_iff {Q : QuadraticForm K V} {G : Subspace K V} :
    IsQuadricGenerator Q G ↔
      Q.IsTotallyIsotropic G.submodule ∧
        ∀ W : Submodule K V, Q.IsTotallyIsotropic W → G.submodule ≤ W → W ≤ G.submodule :=
  Iff.rfl

/-- Projective-subspace containment characterization of `IsQuadricGenerator`: `G` is a generator
of `projectiveQuadric Q` iff `G` is maximal among projective subspaces contained in
`projectiveQuadric Q`. -/
theorem isQuadricGenerator_iff_subspace {Q : QuadraticForm K V} {G : Subspace K V} :
    IsQuadricGenerator Q G ↔
      Maximal (fun L : Subspace K V ↦ (L : Set (ℙ K V)) ⊆ projectiveQuadric Q) G := by
  constructor
  · rintro ⟨hG, hmax⟩
    refine ⟨(subset_projectiveQuadric_iff_isTotallyIsotropic G).mpr hG, fun L hL hGL ↦ ?_⟩
    exact Subspace.submodule.map_rel_iff.mp
      (hmax ((subset_projectiveQuadric_iff_isTotallyIsotropic L).mp hL)
        (Subspace.submodule.monotone hGL))
  · rintro ⟨hG, hmax⟩
    refine ⟨(subset_projectiveQuadric_iff_isTotallyIsotropic G).mp hG, fun W hW hGW ↦ ?_⟩
    have hle : G ≤ W.projectivization := by
      rw [← Subspace.submodule.map_rel_iff, Subspace.submodule.apply_symm_apply]
      exact hGW
    have hW_sub : (W.projectivization : Set (ℙ K V)) ⊆ projectiveQuadric Q :=
      (subset_projectiveQuadric_iff_isTotallyIsotropic W.projectivization).mpr
        (by rwa [Subspace.submodule.apply_symm_apply])
    have hres := hmax hW_sub hle
    rw [← Subspace.submodule.map_rel_iff, Subspace.submodule.apply_symm_apply] at hres
    exact hres

/-- Every generator of `projectiveQuadric Q` is contained in `projectiveQuadric Q`. -/
theorem IsQuadricGenerator.subset_projectiveQuadric {Q : QuadraticForm K V} {G : Subspace K V}
    (hG : IsQuadricGenerator Q G) : (G : Set (ℙ K V)) ⊆ projectiveQuadric Q :=
  (subset_projectiveQuadric_iff_isTotallyIsotropic G).mpr hG.1

/-- Linear-equivalence similitudes transport `IsQuadricGenerator` to `IsQuadricGenerator`. -/
theorem isQuadricGenerator_map_of_isSimilitudeWith_iff {W : Type*} [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} {e : V ≃ₗ[K] W} {u : Kˣ}
    (he : QuadraticMap.IsSimilitudeWith Q₁ Q₂ (u : K) e.toLinearMap) (G : Subspace K V) :
    IsQuadricGenerator Q₂ (Subspace.map e.toLinearMap e.injective G) ↔ IsQuadricGenerator Q₁ G := by
  rw [isQuadricGenerator_iff_subspace, isQuadricGenerator_iff_subspace]
  constructor
  · rintro ⟨hG, hmax⟩
    refine ⟨fun p hp ↦ (mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith he p).mp
        (hG ((Subspace.mem_map_iff e.toLinearMap e.injective G).mpr ⟨p, hp, rfl⟩)),
      fun L hL hGL ↦ ?_⟩
    have hL2 : ((Subspace.map e.toLinearMap e.injective L : Subspace K W) : Set _) ⊆
        projectiveQuadric Q₂ := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := (Subspace.mem_map_iff e.toLinearMap e.injective L).mp hq
      exact (mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith he p).mpr (hL hp)
    have hGL2 : Subspace.map e.toLinearMap e.injective G ≤
        Subspace.map e.toLinearMap e.injective L := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := (Subspace.mem_map_iff e.toLinearMap e.injective G).mp hq
      exact (Subspace.mem_map_iff e.toLinearMap e.injective L).mpr ⟨p, hGL hp, rfl⟩
    have hres := hmax hL2 hGL2
    intro p hpL
    have hpIm : mapEquiv e p ∈ Subspace.map e.toLinearMap e.injective G :=
      hres ((Subspace.mem_map_iff e.toLinearMap e.injective L).mpr ⟨p, hpL, rfl⟩)
    obtain ⟨q, hqG, hqp⟩ := (Subspace.mem_map_iff e.toLinearMap e.injective G).mp hpIm
    exact (mapEquiv e).injective hqp ▸ hqG
  · rintro ⟨hG, hmax⟩
    refine ⟨?_, fun M hM hGM ↦ ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := (Subspace.mem_map_iff e.toLinearMap e.injective G).mp hq
      exact (mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith he p).mpr (hG hp)
    · let L : Subspace K V := Subspace.comap e.toLinearMap e.injective M
      have hL : (L : Set (ℙ K V)) ⊆ projectiveQuadric Q₁ := fun p hp ↦ by
        refine (mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith he p).mp (hM ?_)
        change Projectivization.map e.toLinearMap e.injective p ∈ M
        exact (Subspace.mem_comap_iff e.toLinearMap e.injective M).mp hp
      have hGL : G ≤ L := fun p hpG ↦
        (Subspace.mem_comap_iff e.toLinearMap e.injective M).mpr
          (hGM ((Subspace.mem_map_iff e.toLinearMap e.injective G).mpr ⟨p, hpG, rfl⟩))
      have hres := hmax hL hGL
      intro q hqM
      have hpre : (mapEquiv e).symm q ∈ L := by
        rw [Subspace.mem_comap_iff]
        have hcomp : Projectivization.map e.toLinearMap e.injective ((mapEquiv e).symm q) = q :=
          (mapEquiv e).apply_symm_apply q
        rwa [hcomp]
      exact (Subspace.mem_map_iff e.toLinearMap e.injective G).mpr
        ⟨(mapEquiv e).symm q, hres hpre, (mapEquiv e).apply_symm_apply q⟩

/-- An `IsometryEquiv` preserves and reflects `IsQuadricGenerator`. -/
theorem IsometryEquiv.isQuadricGenerator_map_iff {W : Type*} [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} (e : Q₁.IsometryEquiv Q₂)
    (G : Subspace K V) :
    IsQuadricGenerator Q₂ (Subspace.map e.toLinearEquiv.toLinearMap e.injective G) ↔
      IsQuadricGenerator Q₁ G := by
  refine isQuadricGenerator_map_of_isSimilitudeWith_iff (u := (1 : Kˣ)) ?_ G
  intro x; simp [e.map_app]

/-- Every totally isotropic submodule of a finite-dimensional polar-regular form `Q` has
dimension at most `finrank K V / 2`. -/
theorem two_mul_finrank_le_of_isTotallyIsotropic [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.IsPolarRegular) {W : Submodule K V} (hW : Q.IsTotallyIsotropic W) :
    2 * Module.finrank K W ≤ Module.finrank K V :=
  LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal hQ
    (fun _ hx _ hy ↦ hW.polar_eq_zero hy hx)

/-- If `Q` admits a quadratic Lagrangian `M`, then every totally isotropic submodule `W` embeds into
a quadratic Lagrangian `W ⊔ (M ⊓ Q.polarBilin.orthogonal W)`. -/
theorem exists_isQuadraticLagrangian_le_of_isTotallyIsotropic [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hN : Q.IsNeutral) {W : Submodule K V}
    (hW : Q.IsTotallyIsotropic W) :
    ∃ L : Submodule K V, W ≤ L ∧ Q.IsQuadraticLagrangian L := by
  obtain ⟨M, hMTI, hMLag⟩ := hN.2
  have hQ : Q.IsPolarRegular := hN.1
  let WPerp := LinearMap.BilinForm.orthogonal Q.polarBilin W
  let L : Submodule K V := W ⊔ (M ⊓ WPerp)
  have hL_TI : Q.IsTotallyIsotropic L := isTotallyIsotropic_iff.mpr fun z hz ↦ by
    obtain ⟨w, hw, u, ⟨huM, huW⟩, rfl⟩ := Submodule.mem_sup.mp hz
    have hpol : polar Q w u = 0 := by
      rw [← polarBilin_apply_apply]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp huW) w hw
    rw [QuadraticMap.map_add Q, hW.apply_eq_zero hw, hMTI.apply_eq_zero huM, hpol, add_zero,
      add_zero]
  have hM_inf_WPerp : M ⊓ WPerp = LinearMap.BilinForm.orthogonal Q.polarBilin (M ⊔ W) := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff, WPerp]
    constructor
    · rintro ⟨hxM, hxW⟩ z hz
      obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add, LinearMap.add_apply, hMLag.apply_eq_zero hm hxM, hxW w hw, add_zero]
    · intro h
      refine ⟨?_, fun w hw ↦ h w (Submodule.mem_sup_right hw)⟩
      rw [← hMLag.orthogonal_eq]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun m hm ↦
        h m (Submodule.mem_sup_left hm)
  have hdimM : 2 * Module.finrank K M = Module.finrank K V := hMLag.two_mul_finrank hQ
  have hdim_sup : Module.finrank K ↥(M ⊔ W) + Module.finrank K ↥(M ⊓ W) =
      Module.finrank K M + Module.finrank K W :=
    Submodule.finrank_sup_add_finrank_inf_eq M W
  have hdim_orth : Module.finrank K ↥(M ⊓ WPerp) + Module.finrank K ↥(M ⊔ W) =
      Module.finrank K V := by
    rw [hM_inf_WPerp, LinearMap.BilinForm.finrank_orthogonal hQ (M ⊔ W)]
    have hle := Submodule.finrank_le (M ⊔ W)
    omega
  have hinf_eq : W ⊓ (M ⊓ WPerp) = M ⊓ W := by
    apply le_antisymm
    · exact le_inf (inf_le_right.trans inf_le_left) inf_le_left
    · refine le_inf inf_le_right (le_inf inf_le_left fun w hw ↦ ?_)
      exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun u hu ↦ hW.polar_eq_zero hu hw.2
  have hdimL_sum : Module.finrank K L + Module.finrank K ↥(M ⊓ W) =
      Module.finrank K W + Module.finrank K ↥(M ⊓ WPerp) := by
    rw [← hinf_eq]
    exact Submodule.finrank_sup_add_finrank_inf_eq W (M ⊓ WPerp)
  have hdimL : 2 * Module.finrank K L = Module.finrank K V := by omega
  have hisoL : PaperLib.LinearMap.BilinForm.IsIsotropic Q.polarBilin L :=
    PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mpr fun _ hx _ hy ↦
      hL_TI.polar_eq_zero hx hy
  exact ⟨L, le_sup_left, hL_TI, hisoL.isLagrangian_of_two_mul_finrank_eq hQ hdimL⟩

/-- In a finite-dimensional neutral quadratic space, `G` is a generator iff `G.submodule` is a
quadratic Lagrangian of `Q`. -/
theorem isQuadricGenerator_iff_isQuadraticLagrangian [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hN : Q.IsNeutral) {G : Subspace K V} :
    IsQuadricGenerator Q G ↔ Q.IsQuadraticLagrangian G.submodule := by
  constructor
  · intro hG
    obtain ⟨L, hGL, hLag⟩ := exists_isQuadraticLagrangian_le_of_isTotallyIsotropic hN hG.1
    have hLG : L ≤ G.submodule := hG.2 hLag.1 hGL
    have heq : G.submodule = L := le_antisymm hGL hLG
    rwa [heq]
  · intro hLag
    refine ⟨hLag.1, fun W hW hGW ↦ ?_⟩
    have h2G : 2 * Module.finrank K G.submodule = Module.finrank K V := hLag.2.two_mul_finrank hN.1
    have h2W : 2 * Module.finrank K W ≤ Module.finrank K V :=
      two_mul_finrank_le_of_isTotallyIsotropic hN.1 hW
    have hle : Module.finrank K G.submodule ≤ Module.finrank K W := Submodule.finrank_mono hGW
    exact (Submodule.eq_of_le_of_finrank_eq hGW (by omega)).ge

/-- In a finite-dimensional neutral quadratic space of dimension `2 * m`, `G` is a generator iff
`G.submodule` is totally isotropic of dimension `m`. -/
theorem isQuadricGenerator_iff_finrank_eq [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hN : Q.IsNeutral) {m : ℕ} (hdim : Module.finrank K V = 2 * m) {G : Subspace K V} :
    IsQuadricGenerator Q G ↔
      Q.IsTotallyIsotropic G.submodule ∧ Module.finrank K G.submodule = m := by
  rw [isQuadricGenerator_iff_isQuadraticLagrangian hN]
  refine ⟨fun hLag ↦ ⟨hLag.1, ?_⟩, fun ⟨hTI, hm⟩ ↦ ⟨hTI, ?_⟩⟩
  · have := hLag.2.two_mul_finrank hN.1; omega
  · exact (PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mpr fun _ hx _ hy ↦
      hTI.polar_eq_zero hx hy).isLagrangian_of_two_mul_finrank_eq hN.1 (by omega)

/-- In a finite-dimensional neutral quadratic space, every totally isotropic projective subspace
`L` extends to a generator `G ≥ L`. -/
theorem exists_isQuadricGenerator_le_of_isTotallyIsotropic [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hN : Q.IsNeutral) {L : Subspace K V}
    (hL : Q.IsTotallyIsotropic L.submodule) :
    ∃ G : Subspace K V, L ≤ G ∧ IsQuadricGenerator Q G := by
  obtain ⟨W, hLW, hWLag⟩ := exists_isQuadraticLagrangian_le_of_isTotallyIsotropic hN hL
  refine ⟨W.projectivization, ?_, ?_⟩
  · rw [← Subspace.submodule.map_rel_iff, Subspace.submodule.apply_symm_apply]; exact hLW
  · rw [isQuadricGenerator_iff_isQuadraticLagrangian hN, Subspace.submodule.apply_symm_apply]
    exact hWLag

/-- In a finite-dimensional neutral quadratic space, every totally isotropic subspace contained in
`projectiveQuadric Q` extends to a generator `G ≥ L`. -/
theorem exists_isQuadricGenerator_le_of_subset [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hN : Q.IsNeutral) {L : Subspace K V} (hL : (L : Set (ℙ K V)) ⊆ projectiveQuadric Q) :
    ∃ G : Subspace K V, L ≤ G ∧ IsQuadricGenerator Q G :=
  exists_isQuadricGenerator_le_of_isTotallyIsotropic hN
    ((subset_projectiveQuadric_iff_isTotallyIsotropic L).mp hL)

private theorem exists_totallyIsotropic_compl_aux (m : ℕ) :
    ∀ {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (Q : QuadraticForm K W), Q.IsPolarRegular →
      ∀ L : Submodule K W, Q.IsQuadraticLagrangian L → Module.finrank K L = m →
      ∃ L' : Submodule K W, IsCompl L L' ∧ Q.IsTotallyIsotropic L' ∧
        ∃ e : Q.IsometryEquiv (QuadraticForm.hyperbolicSpace K m),
          L.map e.toLinearEquiv.toLinearMap = stdHyperbolicLeftSubmodule K m := by
  induction m with
  | zero =>
    intro W _ _ _ Q hQ L hLag hm
    have hW0 : Module.finrank K W = 0 := by have := hLag.2.two_mul_finrank hQ; omega
    have : Subsingleton W := Module.finrank_zero_iff.mp hW0
    have hLbot : L = ⊥ := Submodule.finrank_eq_zero.mp hm
    refine ⟨⊥, isCompl_iff.mpr ⟨disjoint_bot_right, codisjoint_iff.mpr (Subsingleton.elim _ _)⟩,
      isTotallyIsotropic_bot, ?_, ?_⟩
    · exact ⟨LinearEquiv.ofSubsingleton W _, fun x ↦ by simp [Subsingleton.elim x 0]⟩
    · ext ⟨x, y⟩
      simp [Subsingleton.elim x Fin.elim0, Subsingleton.elim y Fin.elim0,
        mem_stdHyperbolicLeftSubmodule_iff, hLbot]
  | succ m ih =>
    intro W _ _ _ Q hQ L hLag hm
    obtain ⟨e₁, he₁L, he₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L) fun hb ↦ by
      rw [hb, finrank_bot] at hm; omega
    have he₁Q : Q e₁ = 0 := hLag.1.apply_eq_zero he₁L
    have he₁_sub_ne : (⟨e₁, he₁L⟩ : L) ≠ 0 := fun h ↦ he₁0 (congrArg Subtype.val h)
    obtain ⟨L₀_sub, hL₀_compl⟩ := Submodule.exists_isCompl (K ∙ (⟨e₁, he₁L⟩ : L))
    let L₀ : Submodule K W := L₀_sub.map L.subtype
    have he₁_not_L₀ : e₁ ∉ L₀ := fun h ↦ by
      obtain ⟨z, hz, hze⟩ := Submodule.mem_map.mp h
      exact he₁_sub_ne (Submodule.disjoint_def.mp hL₀_compl.disjoint ⟨e₁, he₁L⟩
        (Submodule.mem_span_singleton_self _) ((Subtype.ext hze : z = ⟨e₁, he₁L⟩) ▸ hz))
    have hL_split : (K ∙ e₁) ⊔ L₀ = L ∧ Disjoint (K ∙ e₁) L₀ := by
      refine ⟨le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem e₁ L).mpr he₁L)
        (Submodule.map_subtype_le L L₀_sub)) fun x hxL ↦ ?_, Submodule.disjoint_def.mpr ?_⟩
      · have hx' : (⟨x, hxL⟩ : L) ∈ (K ∙ (⟨e₁, he₁L⟩ : L)) ⊔ L₀_sub :=
          hL₀_compl.sup_eq_top ▸ Submodule.mem_top
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx'
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        exact Submodule.mem_sup.mpr ⟨c • e₁, Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self _), v.1, Submodule.mem_map_of_mem hv,
          congrArg Subtype.val huv⟩
      · intro x hx1 hx0
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd ((inv_smul_smul₀ hc e₁) ▸ L₀.smul_mem c⁻¹ hx0) he₁_not_L₀
    let L₀Perp := LinearMap.BilinForm.orthogonal Q.polarBilin L₀
    have hex_y : ∃ y ∈ L₀Perp, polar Q e₁ y = 1 := by
      by_contra! hno
      have hall : ∀ y ∈ L₀Perp, Q.polarBilin e₁ y = 0 := fun y hy ↦ by
        by_contra hne
        have h1 : polar Q e₁ ((Q.polarBilin e₁ y)⁻¹ • y) = 1 := by
          change Q.polarBilin e₁ ((Q.polarBilin e₁ y)⁻¹ • y) = 1
          rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
        exact absurd h1 (hno _ (L₀Perp.smul_mem _ hy))
      have he₁_orth : e₁ ∈ LinearMap.BilinForm.orthogonal Q.polarBilin L₀Perp :=
        LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦
          Q.isSymm_polarBilin.isRefl e₁ y (hall y hy)
      rw [LinearMap.BilinForm.orthogonal_orthogonal hQ Q.isSymm_polarBilin.isRefl L₀] at he₁_orth
      exact he₁_not_L₀ he₁_orth
    obtain ⟨y, hyL₀, he₁y⟩ := hex_y
    set f₁ : W := y - Q y • e₁
    have hf₁L₀ : f₁ ∈ L₀Perp := L₀Perp.sub_mem hyL₀ (L₀Perp.smul_mem _ (by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      exact fun w hw ↦ hLag.1.polar_eq_zero ((Submodule.map_subtype_le L L₀_sub) hw) he₁L))
    have hf₁Q : Q f₁ = 0 := by
      rw [show f₁ = y + -(Q y • e₁) from sub_eq_add_neg y (Q y • e₁),
        QuadraticMap.map_add Q, Q.map_neg, Q.map_smul, he₁Q, smul_zero, add_zero,
        polar_neg_right, polar_smul_right, polar_comm Q y e₁, he₁y]
      simp [smul_eq_mul]
    have he₁f₁ : polar Q e₁ f₁ = 1 := by
      rw [show f₁ = y - Q y • e₁ from rfl, polar_sub_right, he₁y, polar_smul_right, polar_self,
        he₁Q, nsmul_zero, smul_zero, sub_zero]
    let P : Submodule K W := Submodule.span K ({e₁, f₁} : Set W)
    let U : Submodule K W := LinearMap.BilinForm.orthogonal Q.polarBilin P
    let eP := QuadraticForm.polarHyperbolicPairIsometryEquiv Q he₁Q hf₁Q he₁f₁
    have hP_dim : Module.finrank K P = 2 := by simpa using eP.toLinearEquiv.finrank_eq.symm
    have hP_bilin_nd : (LinearMap.BilinForm.restrict Q.polarBilin P).Nondegenerate := by
      change (Q.polarBilin.domRestrict₁₂ P P).Nondegenerate
      rw [← QuadraticMap.polarBilin_restrict]
      exact (eP.toPolarBilin).nondegenerate_iff.mp
        (QuadraticForm.isPolarRegular_polarHyperbolicPlane K)
    have hP_compl : IsCompl P U :=
      LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
        Q.isSymm_polarBilin.isRefl hP_bilin_nd
    have hU_reg : (Q.restrict U).IsPolarRegular := by
      rw [isPolarRegular_iff, QuadraticMap.polarBilin_restrict]
      exact LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl
        Q.isSymm_polarBilin.isRefl hQ hP_compl
    have hL₀_le_U : L₀ ≤ U := fun w hw ↦
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun z hz ↦ by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
        have hwe₁ : Q.polarBilin w e₁ = 0 :=
          hLag.1.polar_eq_zero (Submodule.map_subtype_le L L₀_sub hw) he₁L
        have hwf₁ : Q.polarBilin w f₁ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hf₁L₀) w hw
        rw [Q.isSymm_polarBilin.isRefl]
        simp [map_add, map_smul, hwe₁, hwf₁]
    let L₀U : Submodule K U := L₀.comap U.subtype
    have hL₀U_dim : Module.finrank K L₀U = m := by
      have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ e₁) L₀
      rw [hL_split.1, hL_split.2.eq_bot, finrank_bot, add_zero, hm,
        finrank_span_singleton he₁0] at hdim_sum
      have hmap : L₀U.map U.subtype = L₀ := Submodule.map_comap_eq_of_le (by simpa using hL₀_le_U)
      have hrank := LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective U.subtype U.injective_subtype L₀U)
      rw [hmap] at hrank; omega
    have hU_dim : Module.finrank K U + 2 = Module.finrank K W := by
      have := Submodule.finrank_add_eq_of_isCompl hP_compl; omega
    have hL_dim2 : 2 * Module.finrank K L = Module.finrank K W := hLag.2.two_mul_finrank hQ
    have hL₀U_TI : (Q.restrict U).IsTotallyIsotropic L₀U :=
      isTotallyIsotropic_iff.mpr fun x hx ↦
        hLag.1.apply_eq_zero ((Submodule.map_subtype_le L L₀_sub) hx)
    have hL₀U_lag : (Q.restrict U).IsQuadraticLagrangian L₀U :=
      ⟨hL₀U_TI, (PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mpr fun _ hx _ hy ↦
        hL₀U_TI.polar_eq_zero hx hy).isLagrangian_of_two_mul_finrank_eq hU_reg (by omega)⟩
    obtain ⟨L₀'U, hL₀'U_compl, hL₀'U_TI, eU, heU_map⟩ :=
      ih (Q.restrict U) hU_reg L₀U hL₀U_lag hL₀U_dim
    let L₀' : Submodule K W := L₀'U.map U.subtype
    let L' : Submodule K W := (K ∙ f₁) ⊔ L₀'
    have hL₀'_le_U : L₀' ≤ U := fun x ⟨u, _, hu⟩ ↦ hu ▸ u.2
    have hL'_TI : Q.IsTotallyIsotropic L' := isTotallyIsotropic_iff.mpr fun z hz ↦ by
      obtain ⟨_, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu1
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hu2
      have hpol : polar Q f₁ (u : W) = 0 := u.2 f₁ (Submodule.subset_span (by simp))
      have hQu : Q (u : W) = 0 := hL₀'U_TI.apply_eq_zero hu
      change Q (a • f₁ + (u : W)) = 0
      rw [QuadraticMap.map_add Q, Q.map_smul, hf₁Q, smul_zero, zero_add, hQu,
        polar_smul_left, hpol, smul_zero, add_zero]
    have hLL'_compl : IsCompl L L' := by
      refine ⟨Submodule.disjoint_def.mpr fun z hzL hzL' ↦ ?_,
        codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
      · rw [← hL_split.1] at hzL
        obtain ⟨_, ha, w, hw, hzw⟩ := Submodule.mem_sup.mp hzL
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨_, hb, w', hw', hzw'⟩ := Submodule.mem_sup.mp hzL'
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hb
        have hP_eq : a • e₁ - b • f₁ = w' - w := by
          calc a • e₁ - b • f₁ = (a • e₁ + w) - (b • f₁ + w') + (w' - w) := by abel
            _ = w' - w := by rw [hzw, hzw', sub_self, zero_add]
        have hP_mem : a • e₁ - b • f₁ ∈ P := Submodule.sub_mem P
          (Submodule.smul_mem P a (Submodule.subset_span (by simp)))
          (Submodule.smul_mem P b (Submodule.subset_span (by simp)))
        have h0PU : a • e₁ - b • f₁ = 0 := Submodule.disjoint_def.mp hP_compl.disjoint _ hP_mem
          (hP_eq ▸ Submodule.sub_mem U (hL₀'_le_U hw') (hL₀_le_U hw))
        have ha0 : a = 0 := by
          simpa [polar_sub_left, polar_smul_left, polar_self, hf₁Q, he₁f₁] using
            congrArg (polar Q · f₁) h0PU
        have hb0 : b = 0 := by
          simpa [polar_sub_right, polar_smul_right, polar_self, he₁Q, he₁f₁] using
            congrArg (polar Q e₁) h0PU
        have hw_eq : w = w' := by
          rw [ha0, hb0, zero_smul, zero_smul, sub_zero] at hP_eq
          exact (sub_eq_zero.mp hP_eq.symm).symm
        have hwU0 : (⟨w, hL₀_le_U hw⟩ : U) = 0 := Submodule.disjoint_def.mp hL₀'U_compl.disjoint
          ⟨w, hL₀_le_U hw⟩ hw <| by
            obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp (hw_eq ▸ hw')
            exact (Subtype.ext huw : u = ⟨w, hL₀_le_U hw⟩) ▸ hu
        rw [← hzw, ha0, zero_smul, zero_add]; exact congrArg Subtype.val hwU0
      · intro z _
        obtain ⟨p, hp, u, hu, rfl⟩ := Submodule.mem_sup.mp
          (hP_compl.sup_eq_top ▸ Submodule.mem_top : z ∈ P ⊔ U)
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hp
        obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.mp
          (hL₀'U_compl.sup_eq_top ▸ Submodule.mem_top : (⟨u, hu⟩ : U) ∈ L₀U ⊔ L₀'U)
        have hu_val : (u₁ : W) + (u₂ : W) = u := congrArg Subtype.val hu_eq
        have hsum : a • e₁ + b • f₁ + u = (a • e₁ + u₁.1) + (b • f₁ + u₂.1) := by
          rw [← hu_val]; abel
        rw [hsum]
        exact Submodule.add_mem_sup (hL_split.1 ▸ Submodule.add_mem_sup
          (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)) hu₁)
          (Submodule.add_mem_sup (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self _))
            (Submodule.mem_map_of_mem hu₂))
    let eFull : Q.IsometryEquiv ((QuadraticForm.hyperbolicSpace K m).prod
        (QuadraticForm.polarHyperbolicPlane K)) :=
      (QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q P hP_compl).symm.trans
        ((QuadraticMap.IsometryEquiv.prodComm _ _).trans (eU.prod eP.symm))
    let eCons : ((QuadraticForm.hyperbolicSpace K m).prod
        (QuadraticForm.polarHyperbolicPlane K)).IsometryEquiv
          (QuadraticForm.hyperbolicSpace K (m + 1)) :=
      ((QuadraticMap.IsometryEquiv.refl _).prod
        ((polarHyperbolicPlaneEquivHyperbolicPlaneForm K).trans
          (QuadraticForm.hyperbolicSpace_one_equiv_hyperbolicPlaneForm K).symm)).trans
        (QuadraticForm.hyperbolicSpace_add_equiv K m 1)
    let eFinal := eFull.trans eCons
    refine ⟨L', hLL'_compl, hL'_TI, eFinal, ?_⟩
    have hL_image :
        L.map eFinal.toLinearEquiv.toLinearMap ≤ stdHyperbolicLeftSubmodule K (m + 1) := by
      rintro _ ⟨w, hwL, rfl⟩
      rw [mem_stdHyperbolicLeftSubmodule_iff]
      rw [← hL_split.1] at hwL
      obtain ⟨_, ha, w₀, hw₀, rfl⟩ := Submodule.mem_sup.mp hwL
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
      have haP : a • e₁ ∈ P := Submodule.smul_mem P a (Submodule.subset_span (by simp))
      have hw₀U : w₀ ∈ U := hL₀_le_U hw₀
      have heq_pr : (QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q P hP_compl).symm
          (a • e₁ + w₀) = (⟨a • e₁, haP⟩, ⟨w₀, hw₀U⟩) :=
        (QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q P hP_compl).symm_apply_eq.mpr
          (QuadraticMap.IsometryEquiv.prodRestrictOrthogonal_apply Q P hP_compl
            (⟨a • e₁, haP⟩, ⟨w₀, hw₀U⟩)).symm
      have heFull_apply : eFull (a • e₁ + w₀) = (eU ⟨w₀, hw₀U⟩, eP.symm ⟨a • e₁, haP⟩) := by
        have hstep : eFull (a • e₁ + w₀) =
            (eU.prod eP.symm) ((QuadraticMap.IsometryEquiv.prodComm
              (Q.restrict P) (Q.restrict U))
              ((QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q P hP_compl).symm
                (a • e₁ + w₀))) := rfl
        rw [hstep, heq_pr]
        rfl
      have heP_val : eP.symm ⟨a • e₁, haP⟩ = ![a, 0] := by apply eP.injective; ext1; simp [eP]
      have heU_mem : eU ⟨w₀, hw₀U⟩ ∈ stdHyperbolicLeftSubmodule K m := by
        rw [← heU_map]; exact ⟨⟨w₀, hw₀U⟩, hw₀, rfl⟩
      have heU_snd : (eU ⟨w₀, hw₀U⟩).2 = 0 := mem_stdHyperbolicLeftSubmodule_iff.mp heU_mem
      change (eCons (eFull (a • e₁ + w₀))).2 = 0
      rw [heFull_apply, heP_val]; ext i
      change Fin.append (eU ⟨w₀, hw₀U⟩).2 (fun _ : Fin 1 ↦ (0 : K)) i = 0
      exact Fin.addCases (fun j ↦ by simp [heU_snd]) (fun j ↦ by simp) i
    refine Submodule.eq_of_le_of_finrank_eq hL_image ?_
    have hfin := (Submodule.equivMapOfInjective eFinal.toLinearEquiv.toLinearMap
      eFinal.injective L).finrank_eq
    rw [← hfin, hm, finrank_stdHyperbolicLeftSubmodule]

/-- **Complementary generator and hyperbolic normal form**: for any finite-dimensional neutral
quadratic space `(V, Q)` of dimension `2 * m` and any generator `G` of `projectiveQuadric Q`,
there exist a totally isotropic complementary submodule `G'` (`IsCompl G.submodule G'`) and an
isometric equivalence `e : Q.IsometryEquiv (QuadraticForm.hyperbolicSpace K m)` mapping `G` onto
`stdHyperbolicLeft K m`. -/
theorem exists_compl_and_isometryEquiv_hyperbolicSpace_of_isQuadricGenerator
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hN : Q.IsNeutral) {m : ℕ}
    (hdim : Module.finrank K V = 2 * m) {G : Subspace K V} (hG : IsQuadricGenerator Q G) :
    ∃ (G' : Submodule K V) (e : Q.IsometryEquiv (QuadraticForm.hyperbolicSpace K m)),
      IsCompl G.submodule G' ∧ Q.IsTotallyIsotropic G' ∧
      Subspace.map e.toLinearEquiv.toLinearMap e.injective G = stdHyperbolicLeft K m := by
  have hLag : Q.IsQuadraticLagrangian G.submodule :=
    (isQuadricGenerator_iff_isQuadraticLagrangian hN).mp hG
  have hGdim : Module.finrank K G.submodule = m :=
    ((isQuadricGenerator_iff_finrank_eq hN hdim).mp hG).2
  obtain ⟨G', hcompl, hTI, e, he⟩ :=
    exists_totallyIsotropic_compl_aux m Q hN.1 G.submodule hLag hGdim
  refine ⟨G', e, hcompl, hTI, Subspace.submodule.injective ?_⟩
  rw [Subspace.submodule_map, he, submodule_stdHyperbolicLeft]

/-- **Characteristic-free hyperbolic generator normal form**: for any finite-dimensional neutral
quadratic space `(V, Q)` of dimension `2 * m` and any generator `G` of `projectiveQuadric Q`,
there exists an isometric equivalence `e : Q.IsometryEquiv (QuadraticForm.hyperbolicSpace K m)`
mapping `G` onto `stdHyperbolicLeft K m`. -/
theorem exists_isometryEquiv_hyperbolicSpace_of_isQuadricGenerator [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hN : Q.IsNeutral) {m : ℕ} (hdim : Module.finrank K V = 2 * m)
    {G : Subspace K V} (hG : IsQuadricGenerator Q G) :
    ∃ e : Q.IsometryEquiv (QuadraticForm.hyperbolicSpace K m),
      Subspace.map e.toLinearEquiv.toLinearMap e.injective G = stdHyperbolicLeft K m :=
  let ⟨_, e, _, _, he⟩ :=
    exists_compl_and_isometryEquiv_hyperbolicSpace_of_isQuadricGenerator hN hdim hG
  ⟨e, he⟩

end Generators

/-- `stdHyperbolicLeft K m` is a generator of `projectiveQuadric (hyperbolicSpace K m)`. -/
theorem isQuadricGenerator_stdHyperbolicLeft (K : Type*) [Field K] (m : ℕ) :
    IsQuadricGenerator (QuadraticForm.hyperbolicSpace K m) (stdHyperbolicLeft K m) := by
  rw [isQuadricGenerator_iff_isQuadraticLagrangian (isNeutral_hyperbolicSpace K m),
    submodule_stdHyperbolicLeft]
  exact isQuadraticLagrangian_stdHyperbolicLeftSubmodule K m

/-! ### 3. Concrete non-vacuity witness -/

section Witnesses

/-- Positive and negative witnesses for `IsQuadricGenerator` on `hyperbolicSpace ℚ 1`:
`stdHyperbolicLeft ℚ 1` is a generator while the full projective line `⊤` is not. -/
theorem exists_isQuadricGenerator_and_not_rat :
    ∃ G₁ G₂ : Subspace ℚ ((Fin 1 → ℚ) × (Fin 1 → ℚ)),
      IsQuadricGenerator (QuadraticForm.hyperbolicSpace ℚ 1) G₁ ∧
      ¬ IsQuadricGenerator (QuadraticForm.hyperbolicSpace ℚ 1) G₂ := by
  refine ⟨stdHyperbolicLeft ℚ 1, ⊤, isQuadricGenerator_stdHyperbolicLeft ℚ 1, fun htop ↦ ?_⟩
  have hQ : (QuadraticForm.hyperbolicSpace ℚ 1) (fun _ ↦ 1, fun _ ↦ 1) = 0 :=
    htop.1.apply_eq_zero (by simp)
  simp at hQ

end Witnesses

end Projectivization
