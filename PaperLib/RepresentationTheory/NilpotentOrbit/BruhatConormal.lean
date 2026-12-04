module

public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.GroupTheory.TitsSystem.Bruhat.Basic

/-!
# Coadjoint Nilpotent Cones, Bruhat Conormal Spaces, and General Linear Trace Nilpotence

This module develops characteristic-free geometric representation theory infrastructure for
coadjoint nilpotent cones, Bruhat conormal spaces, invariant bilinear-form identifications,
Tits-system Bruhat orbit equivariance, and the universal $\mathrm{GL}_n(k)$ trace-pairing
realization:

1. **Coadjoint nilpotent cones and Bruhat conormal submodules** (arbitrary characteristic): for a
   field $k$, a $k$-Lie algebra $\mathfrak{g}$, a group $G$ acting linearly via
   $\mathrm{Ad} : G \to \mathrm{Aut}_k(\mathfrak{g})$, and a Lie subalgebra $\mathfrak{b} \le
   \mathfrak{g}$, we define `coadjointNilpotentCone`, `bruhatTangentSubmodule`, and
   `bruhatConormalSubmodule`, proving the intersection identity
   `bruhatConormalSubmodule_eq_inf`, containment in the Borel annihilator and coadjoint nilpotent
   cone, conical stability (`coadjointNilpotentCone_zero_mem`, `coadjointNilpotentCone_smul_mem`),
   and invariance under the coadjoint action (`coadjointNilpotentCone_coadjoint_invariant`).
2. **Invariant bilinear-form identification**: for a bilinear form $B$ on $\mathfrak{g}$, we define
   `bruhatOrthogonal`, prove equivariance `orthogonal_map_eq_map_orthogonal` and the intersection
   formula `bruhatOrthogonal_eq_inf` under $\mathrm{Ad}$-invariance, deduce containment in any
   ambient set containing $B(\mathfrak{b})^\perp$, and prove over a field $k$ with
   $\dim_k \mathfrak{g} < \infty$ and nondegenerate symmetric/invariant $B$ that `B.toDual` maps
   `bruhatOrthogonal` onto `bruhatConormalSubmodule` and the $\mathrm{Ad}(G)$-saturation of
   $\mathfrak{b}^\perp$ onto `coadjointNilpotentCone`.
3. **Tits-system Bruhat orbits and conormal equivariance**: bridging `TauCeti.TitsSystem` Bruhat
   cells with two-sided $(B \times B)$-orbits (`bruhatCell_eq_mul_orbit`) and proving that for an
   $\mathrm{Ad}(B)$-stable Lie subalgebra $\mathfrak{b} \le \mathfrak{g}$, all elements in a single
   Bruhat cell $B w B$ have $\mathrm{Ad}(B)$-conjugate Bruhat tangent submodules
   (`bruhatTangentSubmodule_eq_map_of_mem_bruhatCell`) and $\mathrm{Ad}^*(B)$-conjugate Bruhat
   conormal submodules (`bruhatConormalSubmodule_eq_image_of_mem_bruhatCell`).
4. **Universal $\mathrm{GL}_n(k)$ trace-pairing nilpotence** (all $n : \mathbb{N}$ and arbitrary
   characteristic): the trace bilinear form `matrixTraceBilinForm`, the conjugation adjoint action
   `glAdjointAction`, the upper and strictly upper triangular submodules and Lie subalgebras, the
   nilpotent matrix cone `nilpotentMatrixCone`, nondegeneracy and $\mathrm{GL}_n$-invariance of the
   trace pairing, the exact orthogonal identification $\mathfrak{b}_n^\perp = \mathfrak{n}_n$,
   the universal nilpotence bound $A^n = 0$ on $\mathfrak{n}_n$, conjugation invariance of
   nilpotence, the universal inclusion `bruhatOrthogonal_gl_subset_nilpotentMatrixCone`, and
   explicit nontrivial witnesses for $n = 2$ over every field $k$.

## Main definitions

All definitions below live in `PaperLib.RepresentationTheory.NilpotentOrbit`:

* `coadjointAction`, `coadjointNilpotentCone`, `bruhatTangentSubmodule`, `bruhatConormalSubmodule`,
  `bruhatOrthogonal`
* `matrixTraceBilinForm`, `glAdjointAction`, `upperTriangularSubmodule`,
  `upperTriangularLieSubalgebra`, `strictUpperTriangularSubmodule`,
  `strictUpperTriangularLieSubalgebra`, `nilpotentMatrixCone`

## Main results

All results below live in `PaperLib.RepresentationTheory.NilpotentOrbit`:

* `bruhatConormalSubmodule_eq_inf`, `iUnion_bruhatConormalSubmodule_subset_coadjointNilpotentCone`,
  `coadjointNilpotentCone_coadjoint_invariant`
* `orthogonal_map_eq_map_orthogonal`, `bruhatOrthogonal_eq_inf`,
  `bruhatOrthogonal_subset_of_orthogonal_subset`, `map_bruhatOrthogonal_toDual`,
  `image_toDual_iUnion_orthogonal_eq_coadjointNilpotentCone`
* `bruhatCell_eq_mul_orbit`, `bruhatTangentSubmodule_eq_map_of_mem_bruhatCell`,
  `bruhatConormalSubmodule_eq_image_of_mem_bruhatCell`
* `matrixTraceBilinForm_nondegenerate`, `matrixTraceBilinForm_glAdjoint_invariant`,
  `orthogonal_upperTriangular_eq_strictUpperTriangular`, `strictUpperTriangular_pow_eq_zero`,
  `isNilpotent_of_mem_strictUpperTriangular`, `isNilpotent_glAdjointAction`,
  `bruhatOrthogonal_gl_subset_nilpotentMatrixCone`,
  `exists_nontrivial_gl2_bruhatOrthogonal_and_nonNilpotent`

## References

* Neil Chriss and Victor Ginzburg, *Representation Theory and Complex Geometry*, Birkhäuser, 2009.
* James E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972.
* Nicolas Bourbaki, *Lie Groups and Lie Algebras. Chapters 1--3*, Springer, 1998.
* Robert Steinberg, *On the desingularization of the unipotent variety*, Inventiones mathematicae
  (1976).
-/

public section

namespace PaperLib.RepresentationTheory.NilpotentOrbit

section CoadjointConormal

universe u v w

variable {k : Type u} [Field k]
variable {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra k 𝔤]
variable {G : Type w} [Group G]

/-- The coadjoint action of `g : G` on a linear functional `ω : Module.Dual k 𝔤` induced by a
linear adjoint representation `Ad : G →* (𝔤 ≃ₗ[k] 𝔤)`, defined by
`(coadjointAction Ad g ω) x = ω (Ad g⁻¹ x)`. -/
@[expose] def coadjointAction (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (g : G) (ω : Module.Dual k 𝔤) :
    Module.Dual k 𝔤 :=
  ω.comp (Ad g⁻¹).toLinearMap

/-- Definitional formula for `coadjointAction`. -/
lemma coadjointAction_def (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (g : G) (ω : Module.Dual k 𝔤) :
    coadjointAction Ad g ω = ω.comp (Ad g⁻¹).toLinearMap := rfl

@[simp, grind =]
lemma coadjointAction_apply (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (g : G) (ω : Module.Dual k 𝔤)
    (x : 𝔤) :
    coadjointAction Ad g ω x = ω (Ad g⁻¹ x) := rfl

@[simp]
lemma coadjointAction_one (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (ω : Module.Dual k 𝔤) :
    coadjointAction Ad 1 ω = ω := by
  ext x
  simp [coadjointAction_apply]

lemma coadjointAction_mul (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (g h : G) (ω : Module.Dual k 𝔤) :
    coadjointAction Ad (g * h) ω = coadjointAction Ad g (coadjointAction Ad h ω) := by
  ext x
  simp [coadjointAction_apply, mul_inv_rev, map_mul]

/-- The coadjoint nilpotent cone $\mathcal{N}^* = \bigcup_{g \in G} (\mathrm{Ad}(g)\mathfrak{b})^0
\subseteq \mathfrak{g}^*$ associated to an adjoint action `Ad` and a Lie subalgebra `b`. -/
@[expose] def coadjointNilpotentCone (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (b : LieSubalgebra k 𝔤) :
    Set (Module.Dual k 𝔤) :=
  ⋃ g : G, ((Submodule.map (Ad g).toLinearMap b.toSubmodule).dualAnnihilator :
    Set (Module.Dual k 𝔤))

/-- Definitional formula for `coadjointNilpotentCone`. -/
lemma coadjointNilpotentCone_def (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (b : LieSubalgebra k 𝔤) :
    coadjointNilpotentCone Ad b =
      ⋃ g : G, ((Submodule.map (Ad g).toLinearMap b.toSubmodule).dualAnnihilator :
        Set (Module.Dual k 𝔤)) := rfl

/-- The Bruhat tangent submodule $\mathfrak{b} + \mathrm{Ad}(g)\mathfrak{b} \le \mathfrak{g}$
associated to `g : G`. -/
@[expose] def bruhatTangentSubmodule (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (b : LieSubalgebra k 𝔤) (g : G) :
    Submodule k 𝔤 :=
  b.toSubmodule ⊔ Submodule.map (Ad g).toLinearMap b.toSubmodule

/-- Definitional formula for `bruhatTangentSubmodule`. -/
lemma bruhatTangentSubmodule_def (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (b : LieSubalgebra k 𝔤)
    (g : G) :
    bruhatTangentSubmodule Ad b g =
      b.toSubmodule ⊔ Submodule.map (Ad g).toLinearMap b.toSubmodule := rfl

/-- The Bruhat conormal submodule $(\mathfrak{b} + \mathrm{Ad}(g)\mathfrak{b})^0 \le \mathfrak{g}^*$
associated to `g : G`. -/
@[expose] def bruhatConormalSubmodule (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (b : LieSubalgebra k 𝔤) (g : G) :
    Submodule k (Module.Dual k 𝔤) :=
  (bruhatTangentSubmodule Ad b g).dualAnnihilator

/-- Definitional formula for `bruhatConormalSubmodule`. -/
lemma bruhatConormalSubmodule_def (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (b : LieSubalgebra k 𝔤)
    (g : G) :
    bruhatConormalSubmodule Ad b g = (bruhatTangentSubmodule Ad b g).dualAnnihilator := rfl

@[simp, grind =]
lemma mem_coadjointNilpotentCone {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)} {b : LieSubalgebra k 𝔤}
    {ω : Module.Dual k 𝔤} :
    ω ∈ coadjointNilpotentCone Ad b ↔
      ∃ g : G, ∀ x ∈ b, ω (Ad g x) = 0 := by
  simp only [coadjointNilpotentCone, Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_dualAnnihilator,
    Submodule.mem_map, LieSubalgebra.mem_toSubmodule, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, fun x hx ↦ hg (Ad g x) ⟨x, hx, rfl⟩⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, fun y hy ↦ ?_⟩
    rcases hy with ⟨x, hx, rfl⟩
    exact hg x hx

@[simp, grind =]
lemma mem_bruhatConormalSubmodule {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)} {b : LieSubalgebra k 𝔤}
    {g : G} {ω : Module.Dual k 𝔤} :
    ω ∈ bruhatConormalSubmodule Ad b g ↔
      (∀ x ∈ b, ω x = 0) ∧ (∀ x ∈ b, ω (Ad g x) = 0) := by
  rw [bruhatConormalSubmodule, bruhatTangentSubmodule, Submodule.dualAnnihilator_sup_eq]
  simp only [Submodule.mem_inf, Submodule.mem_dualAnnihilator, Submodule.mem_map,
    LieSubalgebra.mem_toSubmodule, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x hx ↦ h2 (Ad g x) ⟨x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy ↦ ?_⟩
    rcases hy with ⟨x, hx, rfl⟩
    exact h2 x hx

/-- The Bruhat conormal submodule equals the intersection of the annihilators of $\mathfrak{b}$ and
$\mathrm{Ad}(g)\mathfrak{b}$. -/
theorem bruhatConormalSubmodule_eq_inf (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (b : LieSubalgebra k 𝔤) (g : G) :
    bruhatConormalSubmodule Ad b g =
      b.toSubmodule.dualAnnihilator ⊓
        (Submodule.map (Ad g).toLinearMap b.toSubmodule).dualAnnihilator :=
  Submodule.dualAnnihilator_sup_eq _ _

/-- Every Bruhat conormal submodule lies in the dual annihilator of $\mathfrak{b}$. -/
theorem bruhatConormalSubmodule_le_borelAnnihilator (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (b : LieSubalgebra k 𝔤) (g : G) :
    bruhatConormalSubmodule Ad b g ≤ b.toSubmodule.dualAnnihilator := by
  rw [bruhatConormalSubmodule_eq_inf]
  exact inf_le_left

/-- Every Bruhat conormal submodule is contained in the coadjoint nilpotent cone. -/
theorem bruhatConormalSubmodule_subset_coadjointNilpotentCone (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (b : LieSubalgebra k 𝔤) (g : G) :
    (bruhatConormalSubmodule Ad b g : Set (Module.Dual k 𝔤)) ⊆
      coadjointNilpotentCone Ad b := by
  intro ω hω
  exact mem_coadjointNilpotentCone.mpr ⟨g, (mem_bruhatConormalSubmodule.mp hω).2⟩

/-- The union of all Bruhat conormal submodules is contained in the coadjoint nilpotent cone. -/
theorem iUnion_bruhatConormalSubmodule_subset_coadjointNilpotentCone
    (Ad : G →* (𝔤 ≃ₗ[k] 𝔤)) (b : LieSubalgebra k 𝔤) :
    (⋃ g : G, (bruhatConormalSubmodule Ad b g : Set (Module.Dual k 𝔤))) ⊆
      coadjointNilpotentCone Ad b :=
  Set.iUnion_subset fun g ↦ bruhatConormalSubmodule_subset_coadjointNilpotentCone Ad b g

/-- The zero functional belongs to the coadjoint nilpotent cone. -/
theorem coadjointNilpotentCone_zero_mem (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (b : LieSubalgebra k 𝔤) :
    (0 : Module.Dual k 𝔤) ∈ coadjointNilpotentCone Ad b :=
  mem_coadjointNilpotentCone.mpr ⟨1, fun _ _ ↦ rfl⟩

/-- The coadjoint nilpotent cone is closed under scalar multiplication. -/
theorem coadjointNilpotentCone_smul_mem {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)}
    {b : LieSubalgebra k 𝔤} (c : k) {ω : Module.Dual k 𝔤}
    (hω : ω ∈ coadjointNilpotentCone Ad b) :
    c • ω ∈ coadjointNilpotentCone Ad b := by
  obtain ⟨g, hg⟩ := mem_coadjointNilpotentCone.mp hω
  refine mem_coadjointNilpotentCone.mpr ⟨g, fun x hx ↦ ?_⟩
  simp [hg x hx]

/-- The coadjoint nilpotent cone is stable under the coadjoint action of $G$. -/
theorem coadjointNilpotentCone_coadjoint_invariant {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)}
    {b : LieSubalgebra k 𝔤} (g : G) {ω : Module.Dual k 𝔤}
    (hω : ω ∈ coadjointNilpotentCone Ad b) :
    coadjointAction Ad g ω ∈ coadjointNilpotentCone Ad b := by
  obtain ⟨h, hh⟩ := mem_coadjointNilpotentCone.mp hω
  refine mem_coadjointNilpotentCone.mpr ⟨g * h, fun x hx ↦ ?_⟩
  have hact : Ad g⁻¹ (Ad (g * h) x) = Ad h x := by
    have hmul : Ad g⁻¹ * Ad (g * h) = Ad h := by
      rw [← map_mul, inv_mul_cancel_left]
    exact DFunLike.congr_fun hmul x
  rw [coadjointAction_apply, hact]
  exact hh x hx

end CoadjointConormal

section InvariantBilinForm

universe u v w

variable {k : Type u} [Field k]
variable {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra k 𝔤]
variable {G : Type w} [Group G]

/-- The Bruhat orthogonal submodule $(\mathfrak{b} + \mathrm{Ad}(g)\mathfrak{b})^\perp \le
\mathfrak{g}$ with respect to a bilinear form $B$ on $\mathfrak{g}$. -/
@[expose] def bruhatOrthogonal (B : LinearMap.BilinForm k 𝔤) (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (b : LieSubalgebra k 𝔤) (g : G) : Submodule k 𝔤 :=
  B.orthogonal (bruhatTangentSubmodule Ad b g)

/-- Definitional formula for `bruhatOrthogonal`. -/
lemma bruhatOrthogonal_def (B : LinearMap.BilinForm k 𝔤) (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (b : LieSubalgebra k 𝔤) (g : G) :
    bruhatOrthogonal B Ad b g = B.orthogonal (bruhatTangentSubmodule Ad b g) := rfl

@[simp, grind =]
lemma mem_bruhatOrthogonal {B : LinearMap.BilinForm k 𝔤} {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)}
    {b : LieSubalgebra k 𝔤} {g : G} {y : 𝔤} :
    y ∈ bruhatOrthogonal B Ad b g ↔
      (∀ x ∈ b, B x y = 0) ∧ (∀ x ∈ b, B (Ad g x) y = 0) := by
  rw [bruhatOrthogonal, bruhatTangentSubmodule, LinearMap.BilinForm.orthogonal,
    Submodule.orthogonalBilin_sup]
  simp only [Submodule.mem_inf, Submodule.mem_orthogonalBilin, Submodule.mem_map,
    LieSubalgebra.mem_toSubmodule, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x hx ↦ h2 (Ad g x) ⟨x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z hz ↦ ?_⟩
    rcases hz with ⟨x, hx, rfl⟩
    exact h2 x hx

/-- For an $\mathrm{Ad}(G)$-invariant bilinear form $B$, taking orthogonal complements commutes
with the linear automorphism $\mathrm{Ad}(g)$. -/
theorem orthogonal_map_eq_map_orthogonal {B : LinearMap.BilinForm k 𝔤}
    {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)} (hB : ∀ g x y, B (Ad g x) (Ad g y) = B x y)
    (g : G) (s : Submodule k 𝔤) :
    B.orthogonal (Submodule.map (Ad g).toLinearMap s) =
      Submodule.map (Ad g).toLinearMap (B.orthogonal s) := by
  ext y
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hy
    refine ⟨Ad g⁻¹ y, fun x hx ↦ ?_, ?_⟩
    · have hinv : Ad g (Ad g⁻¹ y) = y := by
        have hmul : Ad g * Ad g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        exact DFunLike.congr_fun hmul y
      rw [← hB g x (Ad g⁻¹ y), hinv]
      exact hy (Ad g x) ⟨x, hx, rfl⟩
    · have hmul : Ad g * Ad g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      exact DFunLike.congr_fun hmul y
  · rintro ⟨z, hz, rfl⟩ w ⟨x, hx, rfl⟩
    rw [hB g x z]
    exact hz x hx

/-- For an $\mathrm{Ad}(G)$-invariant bilinear form $B$, the Bruhat orthogonal submodule equals
$\mathfrak{b}^\perp \cap \mathrm{Ad}(g)(\mathfrak{b}^\perp)$. -/
theorem bruhatOrthogonal_eq_inf {B : LinearMap.BilinForm k 𝔤} {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)}
    (hB : ∀ g x y, B (Ad g x) (Ad g y) = B x y) (b : LieSubalgebra k 𝔤) (g : G) :
    bruhatOrthogonal B Ad b g =
      B.orthogonal b.toSubmodule ⊓
        Submodule.map (Ad g).toLinearMap (B.orthogonal b.toSubmodule) := by
  rw [bruhatOrthogonal, bruhatTangentSubmodule, LinearMap.BilinForm.orthogonal,
    Submodule.orthogonalBilin_sup]
  exact congrArg (B.orthogonal b.toSubmodule ⊓ ·)
    (orthogonal_map_eq_map_orthogonal hB g b.toSubmodule)

/-- If $\mathfrak{b}^\perp \subseteq N$, then every Bruhat orthogonal submodule is contained
in $N$. -/
theorem bruhatOrthogonal_subset_of_orthogonal_subset {B : LinearMap.BilinForm k 𝔤}
    {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)} {b : LieSubalgebra k 𝔤} {N : Set 𝔤}
    (hN : (B.orthogonal b.toSubmodule : Set 𝔤) ⊆ N) (g : G) :
    (bruhatOrthogonal B Ad b g : Set 𝔤) ⊆ N := by
  intro y hy
  exact hN (fun x hx ↦ (mem_bruhatOrthogonal.mp hy).1 x hx)

/-- If $\mathfrak{b}^\perp \subseteq N$, then the union of all Bruhat orthogonal submodules is
contained in $N$. -/
theorem iUnion_bruhatOrthogonal_subset_of_orthogonal_subset {B : LinearMap.BilinForm k 𝔤}
    {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)} {b : LieSubalgebra k 𝔤} {N : Set 𝔤}
    (hN : (B.orthogonal b.toSubmodule : Set 𝔤) ⊆ N) :
    (⋃ g : G, (bruhatOrthogonal B Ad b g : Set 𝔤)) ⊆ N :=
  Set.iUnion_subset fun g ↦ bruhatOrthogonal_subset_of_orthogonal_subset hN g

/-- On a finite-dimensional Lie algebra equipped with a reflexive nondegenerate bilinear form $B$,
the linear isomorphism `B.toDual hB` carries the Bruhat orthogonal submodule onto the Bruhat
conormal submodule. -/
theorem map_bruhatOrthogonal_toDual [Module.Finite k 𝔤] {B : LinearMap.BilinForm k 𝔤}
    (hB : B.Nondegenerate) (hRefl : B.IsRefl) (Ad : G →* (𝔤 ≃ₗ[k] 𝔤))
    (b : LieSubalgebra k 𝔤) (g : G) :
    Submodule.map (B.toDual hB).toLinearMap (bruhatOrthogonal B Ad b g) =
      bruhatConormalSubmodule Ad b g := by
  ext ω
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, bruhatOrthogonal, bruhatConormalSubmodule,
    LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨y, hy, rfl⟩ x hx
    exact hRefl x y (hy x hx)
  · intro hω
    refine ⟨(B.toDual hB).symm ω, fun x hx ↦ ?_, (B.toDual hB).apply_symm_apply ω⟩
    exact hRefl ((B.toDual hB).symm ω) x (by simpa using hω x hx)

/-- On a finite-dimensional Lie algebra equipped with a reflexive, nondegenerate,
$\mathrm{Ad}(G)$-invariant bilinear form $B$, the linear isomorphism `B.toDual hB` carries the
$\mathrm{Ad}(G)$-saturation of $\mathfrak{b}^\perp$ onto the coadjoint nilpotent cone. -/
theorem image_toDual_iUnion_orthogonal_eq_coadjointNilpotentCone [Module.Finite k 𝔤]
    {B : LinearMap.BilinForm k 𝔤} (hB : B.Nondegenerate) (hRefl : B.IsRefl)
    {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)} (hInv : ∀ g x y, B (Ad g x) (Ad g y) = B x y)
    (b : LieSubalgebra k 𝔤) :
    (B.toDual hB) ''
        (⋃ g : G, (Submodule.map (Ad g).toLinearMap (B.orthogonal b.toSubmodule) : Set 𝔤)) =
      coadjointNilpotentCone Ad b := by
  ext ω
  simp only [Set.mem_image, Set.mem_iUnion, SetLike.mem_coe, coadjointNilpotentCone]
  constructor
  · rintro ⟨y, ⟨g, hy⟩, rfl⟩
    rw [← orthogonal_map_eq_map_orthogonal hInv g b.toSubmodule,
      LinearMap.BilinForm.mem_orthogonal_iff] at hy
    refine ⟨g, (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦ ?_⟩
    exact hRefl x y (hy x hx)
  · rintro ⟨g, hω⟩
    refine ⟨(B.toDual hB).symm ω, ⟨g, ?_⟩, (B.toDual hB).apply_symm_apply ω⟩
    rw [← orthogonal_map_eq_map_orthogonal hInv g b.toSubmodule,
      LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    exact hRefl ((B.toDual hB).symm ω) x
      (by simpa using (Submodule.mem_dualAnnihilator ω).mp hω x hx)

end InvariantBilinForm

section TitsBruhatOrbit

section Orbit

variable {G : Type*} [Group G]

/-- Every Bruhat cell $B w B$ is a single $(B \times B)$-orbit under left-right multiplication
`(b₁, b₂) ↦ b₁ * n * b₂` for any representative $n \in N$ of $w$. -/
theorem bruhatCell_eq_mul_orbit (T : TauCeti.TitsSystem G) (w : T.WeylGroup) :
    ∃ n : T.subgroupN, QuotientGroup.mk n = w ∧
      T.bruhatCell w =
        Set.range (fun p : T.subgroupB × T.subgroupB ↦ (p.1 : G) * (n : G) * (p.2 : G)) := by
  obtain ⟨n, hn, _⟩ := T.exists_mem_bruhatCell w
  refine ⟨n, hn, ?_⟩
  rw [← hn, T.bruhatCell_mk]
  ext g
  simp only [DoubleCoset.mem_doubleCoset, Set.mem_range, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  · rintro ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact ⟨b₁, hb₁, b₂, hb₂, rfl⟩

end Orbit

section ConormalBridge

universe u v w

variable {k : Type u} [Field k]
variable {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra k 𝔤]
variable {G : Type w} [Group G]

private lemma map_borel_eq_of_mem_subgroupB (T : TauCeti.TitsSystem G)
    {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)} {b : LieSubalgebra k 𝔤}
    (hb : ∀ h ∈ T.subgroupB, ∀ x ∈ b, Ad h x ∈ b) {h : G} (hh : h ∈ T.subgroupB) :
    Submodule.map (Ad h).toLinearMap b.toSubmodule = b.toSubmodule := by
  ext y
  simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hb h hh x hx
  · intro hy
    refine ⟨Ad h⁻¹ y, hb h⁻¹ (T.subgroupB.inv_mem hh) y hy, ?_⟩
    have hmul : Ad h * Ad h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact DFunLike.congr_fun hmul y

private lemma bruhatTangentSubmodule_mul_left_right (T : TauCeti.TitsSystem G)
    {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)} {b : LieSubalgebra k 𝔤}
    (hb : ∀ h ∈ T.subgroupB, ∀ x ∈ b, Ad h x ∈ b)
    {h₁ h₂ : G} (hh₁ : h₁ ∈ T.subgroupB) (hh₂ : h₂ ∈ T.subgroupB) (g : G) :
    bruhatTangentSubmodule Ad b (h₁ * g * h₂) =
      Submodule.map (Ad h₁).toLinearMap (bruhatTangentSubmodule Ad b g) := by
  rw [bruhatTangentSubmodule_def, bruhatTangentSubmodule_def, Submodule.map_sup,
    map_borel_eq_of_mem_subgroupB T hb hh₁]
  congr 1
  have hAd : (Ad (h₁ * g * h₂)).toLinearMap =
      (Ad h₁).toLinearMap.comp ((Ad g).toLinearMap.comp (Ad h₂).toLinearMap) := by
    ext x
    simp [map_mul]
  rw [hAd, Submodule.map_comp, Submodule.map_comp,
    map_borel_eq_of_mem_subgroupB T hb hh₂]

/-- If $\mathfrak{b} \le \mathfrak{g}$ is $\mathrm{Ad}(B)$-stable in a Tits system on $G$, then
any two elements $g_1, g_2$ in the same Bruhat cell $B w B$ have $\mathrm{Ad}(B)$-conjugate Bruhat
tangent submodules. -/
theorem bruhatTangentSubmodule_eq_map_of_mem_bruhatCell (T : TauCeti.TitsSystem G)
    {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)} {b : LieSubalgebra k 𝔤}
    (hb : ∀ h ∈ T.subgroupB, ∀ x ∈ b, Ad h x ∈ b) {w : T.WeylGroup}
    {g₁ g₂ : G} (hg₁ : g₁ ∈ T.bruhatCell w) (hg₂ : g₂ ∈ T.bruhatCell w) :
    ∃ h ∈ T.subgroupB,
      bruhatTangentSubmodule Ad b g₂ =
        Submodule.map (Ad h).toLinearMap (bruhatTangentSubmodule Ad b g₁) := by
  have hg₂' : g₂ ∈ DoubleCoset.doubleCoset g₁ T.subgroupB T.subgroupB := by
    rwa [← T.bruhatCell_eq_doubleCoset hg₁]
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg₂'
  exact ⟨h₁, hh₁, bruhatTangentSubmodule_mul_left_right T hb hh₁ hh₂ g₁⟩

/-- If $\mathfrak{b} \le \mathfrak{g}$ is $\mathrm{Ad}(B)$-stable in a Tits system on $G$, then
any two elements $g_1, g_2$ in the same Bruhat cell $B w B$ have $\mathrm{Ad}^*(B)$-conjugate Bruhat
conormal submodules. -/
theorem bruhatConormalSubmodule_eq_image_of_mem_bruhatCell (T : TauCeti.TitsSystem G)
    {Ad : G →* (𝔤 ≃ₗ[k] 𝔤)} {b : LieSubalgebra k 𝔤}
    (hb : ∀ h ∈ T.subgroupB, ∀ x ∈ b, Ad h x ∈ b) {w : T.WeylGroup}
    {g₁ g₂ : G} (hg₁ : g₁ ∈ T.bruhatCell w) (hg₂ : g₂ ∈ T.bruhatCell w) :
    ∃ h ∈ T.subgroupB,
      (bruhatConormalSubmodule Ad b g₂ : Set (Module.Dual k 𝔤)) =
        (coadjointAction Ad h) ''
          (bruhatConormalSubmodule Ad b g₁ : Set (Module.Dual k 𝔤)) := by
  obtain ⟨h, hh, htan⟩ := bruhatTangentSubmodule_eq_map_of_mem_bruhatCell T hb hg₁ hg₂
  refine ⟨h, hh, ?_⟩
  have hmem : ∀ ω : Module.Dual k 𝔤,
      coadjointAction Ad h ω ∈ bruhatConormalSubmodule Ad b g₂ ↔
        ω ∈ bruhatConormalSubmodule Ad b g₁ := by
    intro ω
    rw [bruhatConormalSubmodule_def, bruhatConormalSubmodule_def, htan,
      Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
    have hinv : ∀ x : 𝔤, Ad h⁻¹ (Ad h x) = x := by
      have hmul : Ad h⁻¹ * Ad h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      exact DFunLike.congr_fun hmul
    constructor
    · intro hω x hx
      have h0 := hω (Ad h x) ⟨x, hx, rfl⟩
      rwa [coadjointAction_apply, hinv x] at h0
    · rintro hω y ⟨x, hx, rfl⟩
      rw [coadjointAction_apply, LinearEquiv.coe_coe, hinv x]
      exact hω x hx
  ext η
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hη
    refine ⟨coadjointAction Ad h⁻¹ η, ?_, ?_⟩
    · rw [← hmem, ← coadjointAction_mul, mul_inv_cancel, coadjointAction_one]
      exact hη
    · rw [← coadjointAction_mul, mul_inv_cancel, coadjointAction_one]
  · rintro ⟨ω, hω, rfl⟩
    exact (hmem ω).mpr hω

end ConormalBridge

end TitsBruhatOrbit

section GeneralLinearTraceNilpotence

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- The trace bilinear form $(A, B) \mapsto \mathrm{tr}(AB)$ on $n \times n$ matrices over a
commutative ring $k$. -/
@[expose] def matrixTraceBilinForm (n : ℕ) (k : Type u) [CommRing k] :
    LinearMap.BilinForm k (Matrix (Fin n) (Fin n) k) :=
  LinearMap.mk₂ k (fun A B : Matrix (Fin n) (Fin n) k ↦ (A * B).trace)
    (fun A₁ A₂ B ↦ by simp [Matrix.add_mul])
    (fun c A B ↦ by simp)
    (fun A B₁ B₂ ↦ by simp [Matrix.mul_add])
    (fun c A B ↦ by simp)

/-- Definitional formula for `matrixTraceBilinForm`. -/
lemma matrixTraceBilinForm_def (n : ℕ) (k : Type u) [CommRing k]
    (A B : Matrix (Fin n) (Fin n) k) :
    matrixTraceBilinForm n k A B = (A * B).trace := rfl

@[simp, grind =]
lemma matrixTraceBilinForm_apply (n : ℕ) (k : Type u) [CommRing k]
    (A B : Matrix (Fin n) (Fin n) k) :
    matrixTraceBilinForm n k A B = (A * B).trace := rfl

/-- The trace bilinear form on $n \times n$ matrices is symmetric. -/
theorem matrixTraceBilinForm_isSymm (n : ℕ) (k : Type u) [CommRing k] :
    (matrixTraceBilinForm n k).IsSymm :=
  ⟨fun A B ↦ Matrix.trace_mul_comm A B⟩

/-- The trace bilinear form on $n \times n$ matrices is reflexive. -/
theorem matrixTraceBilinForm_isRefl (n : ℕ) (k : Type u) [CommRing k] :
    (matrixTraceBilinForm n k).IsRefl :=
  (matrixTraceBilinForm_isSymm n k).isRefl

/-- The adjoint conjugation action of $\mathrm{GL}_n(k)$ on $\mathrm{Mat}_{n \times n}(k)$ given by
`g ↦ (A ↦ g A g⁻¹)`. -/
@[expose] noncomputable def glAdjointAction (n : ℕ) (k : Type u) [CommRing k] :
    Matrix.GeneralLinearGroup (Fin n) k →*
      (Matrix (Fin n) (Fin n) k ≃ₗ[k] Matrix (Fin n) (Fin n) k) where
  toFun g :=
    { toFun := fun A ↦ (g : Matrix (Fin n) (Fin n) k) * A * ((g⁻¹ : Matrix.GeneralLinearGroup
        (Fin n) k) : Matrix (Fin n) (Fin n) k)
      invFun := fun A ↦
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) *
          A * (g : Matrix (Fin n) (Fin n) k)
      left_inv := fun A ↦ by
        simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      right_inv := fun A ↦ by
        simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by simp }
  map_one' := by
    ext A i j
    simp
  map_mul' g h := by
    ext A i j
    simp only [mul_apply_eq_comp, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Units.val_mul, mul_inv_rev, Matrix.mul_assoc]

/-- Definitional formula for `glAdjointAction`. -/
lemma glAdjointAction_def (n : ℕ) (k : Type u) [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin n) k) (A : Matrix (Fin n) (Fin n) k) :
    glAdjointAction n k g A =
      (g : Matrix (Fin n) (Fin n) k) * A *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) := rfl

@[simp, grind =]
lemma glAdjointAction_apply (n : ℕ) (k : Type u) [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin n) k) (A : Matrix (Fin n) (Fin n) k) :
    glAdjointAction n k g A =
      (g : Matrix (Fin n) (Fin n) k) * A *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) := rfl

/-- The $k$-submodule of upper triangular $n \times n$ matrices over $k$. -/
@[expose] def upperTriangularSubmodule (n : ℕ) (k : Type u) [CommRing k] :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := { A | ∀ i j : Fin n, j < i → A i j = 0 }
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun ha hb i j hij ↦ by simp [ha i j hij, hb i j hij]
  smul_mem' := fun c _ ha i j hij ↦ by simp [ha i j hij]

/-- Definitional carrier of `upperTriangularSubmodule`. -/
lemma upperTriangularSubmodule_def (n : ℕ) (k : Type u) [CommRing k] :
    (upperTriangularSubmodule n k : Set (Matrix (Fin n) (Fin n) k)) =
      { A | ∀ i j : Fin n, j < i → A i j = 0 } := rfl

@[simp, grind =]
lemma mem_upperTriangularSubmodule {n : ℕ} {k : Type u} [CommRing k]
    {A : Matrix (Fin n) (Fin n) k} :
    A ∈ upperTriangularSubmodule n k ↔ ∀ i j : Fin n, j < i → A i j = 0 := Iff.rfl

private lemma mul_mem_upperTriangularSubmodule {n : ℕ} {k : Type u} [CommRing k]
    {A B : Matrix (Fin n) (Fin n) k}
    (hA : A ∈ upperTriangularSubmodule n k) (hB : B ∈ upperTriangularSubmodule n k) :
    A * B ∈ upperTriangularSubmodule n k := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hli : l < i
  · rw [hA i l hli, zero_mul]
  · have hjl : j < l := lt_of_lt_of_le hij (not_lt.mp hli)
    rw [hB l j hjl, mul_zero]

/-- The Lie subalgebra of upper triangular $n \times n$ matrices over $k$. -/
@[expose] def upperTriangularLieSubalgebra (n : ℕ) (k : Type u) [CommRing k] :
    LieSubalgebra k (Matrix (Fin n) (Fin n) k) where
  __ := upperTriangularSubmodule n k
  lie_mem' := fun {A B} hA hB ↦ by
    change A * B - B * A ∈ upperTriangularSubmodule n k
    exact (upperTriangularSubmodule n k).sub_mem
      (mul_mem_upperTriangularSubmodule hA hB) (mul_mem_upperTriangularSubmodule hB hA)

@[simp, grind =]
lemma toSubmodule_upperTriangularLieSubalgebra (n : ℕ) (k : Type u) [CommRing k] :
    (upperTriangularLieSubalgebra n k).toSubmodule = upperTriangularSubmodule n k := rfl

@[simp, grind =]
lemma mem_upperTriangularLieSubalgebra {n : ℕ} {k : Type u} [CommRing k]
    {A : Matrix (Fin n) (Fin n) k} :
    A ∈ upperTriangularLieSubalgebra n k ↔ ∀ i j : Fin n, j < i → A i j = 0 := Iff.rfl

/-- The $k$-submodule of strictly upper triangular $n \times n$ matrices over $k$. -/
@[expose] def strictUpperTriangularSubmodule (n : ℕ) (k : Type u) [CommRing k] :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := { A | ∀ i j : Fin n, j ≤ i → A i j = 0 }
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun ha hb i j hij ↦ by simp [ha i j hij, hb i j hij]
  smul_mem' := fun c _ ha i j hij ↦ by simp [ha i j hij]

/-- Definitional carrier of `strictUpperTriangularSubmodule`. -/
lemma strictUpperTriangularSubmodule_def (n : ℕ) (k : Type u) [CommRing k] :
    (strictUpperTriangularSubmodule n k : Set (Matrix (Fin n) (Fin n) k)) =
      { A | ∀ i j : Fin n, j ≤ i → A i j = 0 } := rfl

@[simp, grind =]
lemma mem_strictUpperTriangularSubmodule {n : ℕ} {k : Type u} [CommRing k]
    {A : Matrix (Fin n) (Fin n) k} :
    A ∈ strictUpperTriangularSubmodule n k ↔ ∀ i j : Fin n, j ≤ i → A i j = 0 := Iff.rfl

private lemma mul_mem_strictUpperTriangularSubmodule {n : ℕ} {k : Type u} [CommRing k]
    {A B : Matrix (Fin n) (Fin n) k}
    (hA : A ∈ strictUpperTriangularSubmodule n k)
    (hB : B ∈ strictUpperTriangularSubmodule n k) :
    A * B ∈ strictUpperTriangularSubmodule n k := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hli : l ≤ i
  · rw [hA i l hli, zero_mul]
  · have hjl : j ≤ l := le_trans hij (le_of_lt (not_le.mp hli))
    rw [hB l j hjl, mul_zero]

/-- The Lie subalgebra of strictly upper triangular $n \times n$ matrices over $k$. -/
@[expose] def strictUpperTriangularLieSubalgebra (n : ℕ) (k : Type u) [CommRing k] :
    LieSubalgebra k (Matrix (Fin n) (Fin n) k) where
  __ := strictUpperTriangularSubmodule n k
  lie_mem' := fun {A B} hA hB ↦ by
    change A * B - B * A ∈ strictUpperTriangularSubmodule n k
    exact (strictUpperTriangularSubmodule n k).sub_mem
      (mul_mem_strictUpperTriangularSubmodule hA hB) (mul_mem_strictUpperTriangularSubmodule hB hA)

@[simp, grind =]
lemma toSubmodule_strictUpperTriangularLieSubalgebra (n : ℕ) (k : Type u) [CommRing k] :
    (strictUpperTriangularLieSubalgebra n k).toSubmodule =
      strictUpperTriangularSubmodule n k := rfl

@[simp, grind =]
lemma mem_strictUpperTriangularLieSubalgebra {n : ℕ} {k : Type u} [CommRing k]
    {A : Matrix (Fin n) (Fin n) k} :
    A ∈ strictUpperTriangularLieSubalgebra n k ↔
      ∀ i j : Fin n, j ≤ i → A i j = 0 := Iff.rfl

/-- The nilpotent cone $\{ A \in \mathrm{Mat}_{n \times n}(k) \mid A \text{ is nilpotent} \}$. -/
@[expose] def nilpotentMatrixCone (n : ℕ) (k : Type u) [CommRing k] :
    Set (Matrix (Fin n) (Fin n) k) :=
  { A | IsNilpotent A }

/-- Definitional formula for `nilpotentMatrixCone`. -/
lemma nilpotentMatrixCone_def (n : ℕ) (k : Type u) [CommRing k] :
    nilpotentMatrixCone n k = { A | IsNilpotent A } := rfl

@[simp, grind =]
lemma mem_nilpotentMatrixCone {n : ℕ} {k : Type u} [CommRing k]
    {A : Matrix (Fin n) (Fin n) k} :
    A ∈ nilpotentMatrixCone n k ↔ IsNilpotent A := Iff.rfl

private lemma trace_single_mul {n : ℕ} {k : Type u} [CommRing k]
    (i j : Fin n) (A : Matrix (Fin n) (Fin n) k) :
    (Matrix.single i j (1 : k) * A).trace = A j i := by
  rw [Matrix.trace]
  have hdiag : ∀ r : Fin n, (Matrix.single i j (1 : k) * A) r r = if r = i then A j i else 0 := by
    intro r
    rw [Matrix.mul_apply]
    by_cases hri : r = i
    · subst hri
      rw [ite_eq_left rfl, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [hlj.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · rw [ite_eq_right hri]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm hri]
  simp_rw [Matrix.diag_apply, hdiag, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The trace bilinear form on $n \times n$ matrices over any commutative ring $k$ (in particular,
over any field of arbitrary characteristic) is nondegenerate. -/
theorem matrixTraceBilinForm_nondegenerate (n : ℕ) (k : Type u) [CommRing k] :
    (matrixTraceBilinForm n k).Nondegenerate := by
  refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · ext i j
    have h0 := hA (Matrix.single j i (1 : k))
    rw [matrixTraceBilinForm_apply, Matrix.trace_mul_comm, trace_single_mul] at h0
    exact h0
  · ext i j
    have h0 := hA (Matrix.single j i (1 : k))
    rw [matrixTraceBilinForm_apply, trace_single_mul] at h0
    exact h0

/-- The trace bilinear form on $n \times n$ matrices is $\mathrm{GL}_n(k)$-invariant. -/
theorem matrixTraceBilinForm_glAdjoint_invariant (n : ℕ) (k : Type u) [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin n) k) (A B : Matrix (Fin n) (Fin n) k) :
    matrixTraceBilinForm n k (glAdjointAction n k g A) (glAdjointAction n k g B) =
      matrixTraceBilinForm n k A B := by
  simp only [matrixTraceBilinForm_apply, glAdjointAction_apply]
  have hprod :
      ((g : Matrix (Fin n) (Fin n) k) * A * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1) *
        ((g : Matrix (Fin n) (Fin n) k) * B * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1) =
      (g : Matrix (Fin n) (Fin n) k) * (A * B) *
        (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1 := by
    calc
      ((g : Matrix (Fin n) (Fin n) k) * A * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1) *
          ((g : Matrix (Fin n) (Fin n) k) * B * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1)
          = (g : Matrix (Fin n) (Fin n) k) * A *
              (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1 *
                (g : Matrix (Fin n) (Fin n) k)) * B) *
              (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1 := by
            simp only [Matrix.mul_assoc]
      _ = (g : Matrix (Fin n) (Fin n) k) * (A * B) *
            (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1 := by
            rw [Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc]
  rw [hprod]
  exact Matrix.trace_units_conj g (A * B)

/-- Under the trace bilinear form on $\mathrm{Mat}_{n \times n}(k)$, the orthogonal complement of
the upper triangular matrices is precisely the strictly upper triangular matrices, in arbitrary
characteristic. -/
theorem orthogonal_upperTriangular_eq_strictUpperTriangular (n : ℕ) (k : Type u) [CommRing k] :
    (matrixTraceBilinForm n k).orthogonal (upperTriangularSubmodule n k) =
      strictUpperTriangularSubmodule n k := by
  ext A
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, mem_upperTriangularSubmodule,
    mem_strictUpperTriangularSubmodule, matrixTraceBilinForm_apply]
  constructor
  · intro hA i j hij
    have hE : Matrix.single j i (1 : k) ∈ upperTriangularSubmodule n k := by
      intro r s hsr
      by_cases h : j = r ∧ i = s
      · rcases h with ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le hsr hij) (lt_irrefl _)
      · simp [h]
    have h0 := hA (Matrix.single j i (1 : k)) hE
    rwa [trace_single_mul] at h0
  · intro hA B hB
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j < i
    · rw [hB i j hji, zero_mul]
    · rw [hA j i (not_lt.mp hji), mul_zero]

/-- Entrywise vanishing for powers of a strictly upper triangular $n \times n$ matrix:
if $A$ is strictly upper triangular, then $(A^m)_{i,j} = 0$ whenever $j < i + m$. -/
theorem strictUpperTriangular_pow_entry_eq_zero {n : ℕ} {k : Type u} [CommRing k]
    {A : Matrix (Fin n) (Fin n) k} (hA : A ∈ strictUpperTriangularSubmodule n k) :
    ∀ (m : ℕ) (i j : Fin n), j.1 < i.1 + m → (A ^ m) i j = 0 := by
  intro m
  induction m with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [hne]
  | succ m ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hli : l.1 < i.1 + m
    · rw [ih i l hli, zero_mul]
    · have hjl : j ≤ l := by
        change j.1 ≤ l.1
        omega
      rw [hA l j hjl, mul_zero]

/-- Every strictly upper triangular $n \times n$ matrix satisfies $A^n = 0$. -/
theorem strictUpperTriangular_pow_eq_zero {n : ℕ} {k : Type u} [CommRing k]
    {A : Matrix (Fin n) (Fin n) k} (hA : A ∈ strictUpperTriangularSubmodule n k) :
    A ^ n = 0 := by
  ext i j
  exact strictUpperTriangular_pow_entry_eq_zero hA n i j (by omega)

/-- Every strictly upper triangular $n \times n$ matrix over any commutative ring $k$ is
nilpotent. -/
theorem isNilpotent_of_mem_strictUpperTriangular {n : ℕ} {k : Type u} [CommRing k]
    {A : Matrix (Fin n) (Fin n) k} (hA : A ∈ strictUpperTriangularSubmodule n k) :
    IsNilpotent A :=
  ⟨n, strictUpperTriangular_pow_eq_zero hA⟩

private lemma glAdjointAction_pow {n : ℕ} {k : Type u} [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin n) k) (A : Matrix (Fin n) (Fin n) k) (m : ℕ) :
    (glAdjointAction n k g A) ^ m = glAdjointAction n k g (A ^ m) := by
  induction m with
  | zero =>
    simp [glAdjointAction_apply]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, glAdjointAction_apply, glAdjointAction_apply, glAdjointAction_apply]
    calc
      ((g : Matrix (Fin n) (Fin n) k) * A ^ m *
          (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1) *
        ((g : Matrix (Fin n) (Fin n) k) * A *
          (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1)
          = (g : Matrix (Fin n) (Fin n) k) * A ^ m *
              (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1 *
                (g : Matrix (Fin n) (Fin n) k)) * A) *
              (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1 := by
            simp only [Matrix.mul_assoc]
      _ = (g : Matrix (Fin n) (Fin n) k) * (A ^ m * A) *
            (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1 := by
            rw [Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc]

/-- Conjugation by an element of $\mathrm{GL}_n(k)$ preserves matrix nilpotence. -/
theorem isNilpotent_glAdjointAction {n : ℕ} {k : Type u} [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin n) k) (A : Matrix (Fin n) (Fin n) k) :
    IsNilpotent (glAdjointAction n k g A) ↔ IsNilpotent A := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [glAdjointAction_pow] at hm
    have h0 : glAdjointAction n k g (A ^ m) = glAdjointAction n k g 0 := by
      simpa using hm
    exact (glAdjointAction n k g).injective h0
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [glAdjointAction_pow, hm, map_zero]

/-- **Universal $\mathrm{GL}_n(k)$ Bruhat-orthogonal nilpotence** (arbitrary characteristic): for
every $n : \mathbb{N}$, field $k$, and $g \in \mathrm{GL}_n(k)$, the Bruhat orthogonal submodule
$(\mathfrak{b}_n + \mathrm{Ad}(g)\mathfrak{b}_n)^\perp$ with respect to the trace pairing is
contained in the nilpotent matrix cone $\mathcal{N}_n(k)$. -/
theorem bruhatOrthogonal_gl_subset_nilpotentMatrixCone (n : ℕ) (k : Type u) [Field k]
    (g : Matrix.GeneralLinearGroup (Fin n) k) :
    (bruhatOrthogonal (matrixTraceBilinForm n k) (glAdjointAction n k)
      (upperTriangularLieSubalgebra n k) g : Set (Matrix (Fin n) (Fin n) k)) ⊆
        nilpotentMatrixCone n k := by
  refine bruhatOrthogonal_subset_of_orthogonal_subset ?_ g
  rw [toSubmodule_upperTriangularLieSubalgebra,
    orthogonal_upperTriangular_eq_strictUpperTriangular]
  intro A hA
  exact isNilpotent_of_mem_strictUpperTriangular hA

/-- Non-vacuity and non-tautology witness on $\mathrm{GL}_2(k)$ over any field $k$: the elementary
strictly upper triangular matrix $E_{0,1}(1)$ is nonzero and lies in the identity Bruhat orthogonal
submodule (hence in the nilpotent matrix cone), whereas the identity matrix $I_2$ is not
nilpotent. -/
theorem exists_nontrivial_gl2_bruhatOrthogonal_and_nonNilpotent (k : Type u) [Field k] :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) ≠ 0) ∧
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) ∈
      bruhatOrthogonal (matrixTraceBilinForm 2 k) (glAdjointAction 2 k)
        (upperTriangularLieSubalgebra 2 k) 1) ∧
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) ∈ nilpotentMatrixCone 2 k) ∧
    ((1 : Matrix (Fin 2) (Fin 2) k) ∉ nilpotentMatrixCone 2 k) := by
  have hne : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) ≠ 0 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) h
    simp at h01
  have hstrict : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) ∈
      strictUpperTriangularSubmodule 2 k := by
    intro i j hij
    have hneq : ¬ ((0 : Fin 2) = i ∧ (1 : Fin 2) = j) := by
      rintro ⟨rfl, rfl⟩
      exact absurd hij (by decide)
    simp [hneq]
  have horth : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) ∈
      bruhatOrthogonal (matrixTraceBilinForm 2 k) (glAdjointAction 2 k)
        (upperTriangularLieSubalgebra 2 k) 1 := by
    have hmem : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) ∈
        (matrixTraceBilinForm 2 k).orthogonal (upperTriangularSubmodule 2 k) := by
      rw [orthogonal_upperTriangular_eq_strictUpperTriangular]
      exact hstrict
    rw [mem_bruhatOrthogonal]
    simp only [map_one]
    exact ⟨fun x hx ↦ hmem x hx, fun x hx ↦ hmem x hx⟩
  have hnil : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k) ∈ nilpotentMatrixCone 2 k :=
    bruhatOrthogonal_gl_subset_nilpotentMatrixCone 2 k 1 horth
  have hone : (1 : Matrix (Fin 2) (Fin 2) k) ∉ nilpotentMatrixCone 2 k := by
    rintro ⟨m, hm⟩
    rw [one_pow] at hm
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) hm
    simp at h00
  exact ⟨hne, horth, hnil, hone⟩

end GeneralLinearTraceNilpotence

end PaperLib.RepresentationTheory.NilpotentOrbit
