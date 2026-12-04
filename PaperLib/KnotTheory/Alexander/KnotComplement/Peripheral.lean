module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.KnotTheory.SmoothCircle
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Sphere
public import TauCeti.Topology.Circle.Loop

import PaperLib.KnotTheory.Alexander.KnotComplement.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming

/-!
# Peripheral Meridian–Longitude Pair and Semidirect Decomposition of Knot Groups

Theory (under standard Lean axioms) of the peripheral system $(\mathfrak{m}_\Phi,
\mathfrak{l}_\Phi)$ on the boundary torus of a solid-torus neighborhood
$\Phi \colon D^2 \times S^1 \hookrightarrow S^3$ of a knot $K \colon S^1 \hookrightarrow S^3$:

1. The boundary map $\iota_\partial \colon S^1 \times S^1 \to S^3 \setminus K(S^1)$, the boundary
   basepoint $x_\partial = \Phi(1, 1)$, the torus loop classes $\gamma_{p, q}$, the meridian
   $\mathfrak{m}_\Phi = (\iota_\partial)_*([\gamma_{1, 0}])$, and the preferred (Seifert)
   longitude $\mathfrak{l}_\Phi = (\iota_\partial)_*([\gamma_{-n_\Phi, 1}])$.
2. Commutation $\mathfrak{m}_\Phi \mathfrak{l}_\Phi = \mathfrak{l}_\Phi \mathfrak{m}_\Phi$, the
   canonical abelianization homomorphism $\epsilon_\Phi \colon \pi_K(x_\partial) \to \mathbb{Z}$
   with $\ker(\epsilon_\Phi) = [\pi_K, \pi_K]$, $\epsilon_\Phi(\mathfrak{m}_\Phi) = 1$, and
   $\epsilon_\Phi(\mathfrak{l}_\Phi) = 0$ (hence $\mathfrak{l}_\Phi \in [\pi_K, \pi_K]$), the
   meridian-conjugation automorphism $\sigma_\Phi \in \mathrm{Aut}([\pi_K, \pi_K])$ fixing
   $\mathfrak{l}_\Phi$, the exact semidirect decomposition
   $[\pi_K, \pi_K] \rtimes_{\sigma_\Phi} \mathbb{Z} \simeq^* \pi_K(x_\partial)$, and basepoint
   transport along any path $\alpha \colon x_0 \leadsto x_\partial$.
3. Existence of a solid-torus neighborhood for every smooth knot $K \colon S^1 \hookrightarrow S^3$.

## Main definitions

In `PaperLib.KnotTheory.Alexander.KnotComplement.IsSolidTorusNeighborhood`:
- `boundaryToComplement`, `boundaryBasepoint`, `torusLoopClass`, `meridian`,
  `sphere3FramingNumber`, `preferredLongitude`: peripheral basepoint, Seifert framing number, and
  meridian–longitude classes in $\pi_1(S^3 \setminus K(S^1), x_\partial)$.
- `abelianizationEquiv`, `abelianizationHom`, `meridianConjAut`, `semidirectEquivOfSplit`,
  `fundamentalGroupSemidirectEquiv`, `meridianAt`, `preferredLongitudeAt`: canonical abelianization,
  meridian-conjugation action, semidirect product isomorphism, and basepoint-transported peripheral
  classes.

## Main results

In `PaperLib.KnotTheory.Alexander.KnotComplement.IsSolidTorusNeighborhood`:
- `torusLoopClass_comm`, `meridian_mul_preferredLongitude`: commutation of boundary-torus loop
  classes and of the peripheral meridian–longitude pair.
- `abelianizationHom_torusLoopClass`, `abelianizationHom_surjective`, `ker_abelianizationHom`,
  `preferredLongitude_mem_commutator`: identification of $\ker(\epsilon_\Phi) = [\pi_K, \pi_K]$ and
  longitudinal membership in the commutator subgroup.
- `meridianConjAut_preferredLongitude`, `fundamentalGroupSemidirectEquiv_inl`,
  `fundamentalGroupSemidirectEquiv_inr`: invariance of $\mathfrak{l}_\Phi$ under meridian
  conjugation and semidirect product decomposition
  $[\pi_K, \pi_K] \rtimes_{\sigma_\Phi} \mathbb{Z} \simeq^* \pi_K(x_\partial)$.

In `PaperLib.KnotTheory.Alexander.KnotComplement.SmoothCircleEmbedding`:
- `exists_isSolidTorusNeighborhood`: every smooth knot in $S^3$ admits a solid-torus neighborhood.

## References

- G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics 5, Walter de
  Gruyter, Berlin, 2003, `doi:10.1515/9783110198034`, ISBN `3-11-017005-1`.
- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series 7, Publish or Perish, 1976,
  ISBN `0-914098-16-0`.
- R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Graduate Texts in Mathematics 57,
  Springer-Verlag, 1977, `doi:10.1007/978-1-4612-9935-6`.
-/

public section

noncomputable section

namespace PaperLib.KnotTheory.Alexander.KnotComplement

open CategoryTheory Metric Set Topology TauCeti TauCeti.HurewiczOne
open ContinuousMap (singularHomologyMap singularHomologyMap_comp singularHomologyMap_torusClass)
open scoped Manifold

namespace IsSolidTorusNeighborhood

section General

variable {X : Type*} [TopologicalSpace X] {f : Circle → X} {Φ : SolidTorus → X}

/-- The core circle of a solid-torus neighborhood is continuous. -/
theorem continuous_core (hΦ : IsSolidTorusNeighborhood f Φ) : Continuous f := by
  have hcore : f = fun z ↦ Φ (0, z) := funext fun z ↦ (hΦ.apply_zero z).symm
  rw [hcore]
  exact hΦ.isEmbedding.continuous.comp (continuous_const.prodMk continuous_id)

/-- The core circle of a solid-torus neighborhood is injective. -/
theorem injective_core (hΦ : IsSolidTorusNeighborhood f Φ) : Function.Injective f := by
  intro z₁ z₂ hz
  have h0 : Φ (0, z₁) = Φ (0, z₂) := by rw [hΦ.apply_zero, hΦ.apply_zero, hz]
  exact congrArg Prod.snd (hΦ.isEmbedding.injective h0)

variable [T2Space X]

/-- The continuous map $\iota_\partial \colon S^1 \times S^1 \to X \setminus f(S^1)$ parametrizing
the boundary torus of the solid-torus neighborhood inside the complement. -/
def boundaryToComplement (hΦ : IsSolidTorusNeighborhood f Φ) :
    C(Circle × Circle, ↥((range f)ᶜ : Set X)) :=
  (ContinuousMap.inclusion hΦ.frontier_subset_compl_range).comp
    (hΦ.exteriorFrontierHomeomorph : C(Circle × Circle, _))

@[simp]
theorem coe_boundaryToComplement_apply (hΦ : IsSolidTorusNeighborhood f Φ) (q : Circle × Circle) :
    (boundaryToComplement hΦ q : X) = Φ (SolidTorus.boundaryInclusion q) := by
  simp [boundaryToComplement]

/-- The distinguished boundary basepoint $x_\partial = \Phi(1, 1) \in X \setminus f(S^1)$. -/
abbrev boundaryBasepoint (hΦ : IsSolidTorusNeighborhood f Φ) :
    ↥((range f)ᶜ : Set X) :=
  boundaryToComplement hΦ (1, 1)

theorem coe_boundaryBasepoint (hΦ : IsSolidTorusNeighborhood f Φ) :
    (boundaryBasepoint hΦ : X) = Φ (SolidTorus.boundaryInclusion (1, 1)) :=
  coe_boundaryToComplement_apply hΦ (1, 1)

/-- The homotopy class $(\iota_\partial)_*([\gamma_{p, q}]) \in \pi_1(X \setminus f(S^1),
x_\partial)$ of the $(p, q)$ torus curve on the boundary torus. -/
def torusLoopClass (hΦ : IsSolidTorusNeighborhood f Φ) (p q : ℤ) :
    FundamentalGroup ↥((range f)ᶜ : Set X) (boundaryBasepoint hΦ) :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((torusCurve p q).map (boundaryToComplement hΦ).continuous))

/-- The torus loop class is the image under $(\iota_\partial)_*$ of the $(p, q)$ loop on
$S^1 \times S^1$. -/
theorem torusLoopClass_eq_map (hΦ : IsSolidTorusNeighborhood f Φ) (p q : ℤ) :
    torusLoopClass hΦ p q =
      FundamentalGroup.map (boundaryToComplement hΦ) (1, 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusCurve p q))) := by
  rw [torusLoopClass, FundamentalGroup.map_fromPath]

/-- The meridian $\mathfrak{m}_\Phi = (\iota_\partial)_*([\gamma_{1, 0}]) \in
\pi_1(X \setminus f(S^1), x_\partial)$. -/
def meridian (hΦ : IsSolidTorusNeighborhood f Φ) :
    FundamentalGroup ↥((range f)ᶜ : Set X) (boundaryBasepoint hΦ) :=
  torusLoopClass hΦ 1 0

/-- The meridian is the $(1, 0)$ boundary-torus loop class. -/
theorem meridian_eq_torusLoopClass (hΦ : IsSolidTorusNeighborhood f Φ) :
    meridian hΦ = torusLoopClass hΦ 1 0 := by
  rfl

/-- The fundamental group of the boundary torus $S^1 \times S^1$ at $(1, 1)$ is commutative. -/
private theorem isMulCommutative_fundamentalGroup_circleProd :
    IsMulCommutative (FundamentalGroup (Circle × Circle) (1, 1)) := by
  have h0 : circleProdHomeomorphUnitAddTorus (1, 1) =
      (fun _ : Fin 2 ↦ (0 : AddCircle (1 : ℝ))) := by
    ext i
    fin_cases i <;> simp [circleProdHomeomorphUnitAddTorus_apply]
  let e : FundamentalGroup (Circle × Circle) (1, 1) ≃* (Fin 2 → Multiplicative ℤ) :=
    ((FundamentalGroup.homeomorphMulEquiv circleProdHomeomorphUnitAddTorus (1, 1)).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl _ |>.cast rfl h0.symm))).trans
      (AddCircle.piFundamentalGroupMulEquivZero (p := fun _ : Fin 2 ↦ (1 : ℝ))
        (fun _ ↦ one_ne_zero))
  exact ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Any two boundary-torus loop classes commute in the complement fundamental group. -/
theorem torusLoopClass_comm (hΦ : IsSolidTorusNeighborhood f Φ) (p₁ q₁ p₂ q₂ : ℤ) :
    torusLoopClass hΦ p₁ q₁ * torusLoopClass hΦ p₂ q₂ =
      torusLoopClass hΦ p₂ q₂ * torusLoopClass hΦ p₁ q₁ := by
  rw [torusLoopClass_eq_map, torusLoopClass_eq_map, ← map_mul, ← map_mul]
  congr 1
  exact isMulCommutative_fundamentalGroup_circleProd.is_comm.comm _ _

end General

section Sphere3

variable {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The framing number $n_\Phi \in \mathbb{Z}$ of a solid-torus neighborhood in $S^3$. -/
def sphere3FramingNumber (hΦ : IsSolidTorusNeighborhood f Φ) : ℤ :=
  hΦ.framingNumber isZero_reducedSingularHomology_sphere3_one
    isZero_reducedSingularHomology_sphere3_two

/-- The preferred (Seifert) longitude $\mathfrak{l}_\Phi =
(\iota_\partial)_*([\gamma_{-n_\Phi, 1}]) \in \pi_1(S^3 \setminus f(S^1), x_\partial)$. -/
def preferredLongitude (hΦ : IsSolidTorusNeighborhood f Φ) :
    FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (boundaryBasepoint hΦ) :=
  torusLoopClass hΦ (-sphere3FramingNumber hΦ) 1

/-- The preferred longitude is the $(-n_\Phi, 1)$ boundary-torus loop class. -/
theorem preferredLongitude_eq_torusLoopClass (hΦ : IsSolidTorusNeighborhood f Φ) :
    preferredLongitude hΦ = torusLoopClass hΦ (-sphere3FramingNumber hΦ) 1 := by
  rfl

/-- Peripheral commutation: $\mathfrak{m}_\Phi \mathfrak{l}_\Phi = \mathfrak{l}_\Phi
\mathfrak{m}_\Phi$ in $\pi_1(S^3 \setminus f(S^1), x_\partial)$. -/
theorem meridian_mul_preferredLongitude (hΦ : IsSolidTorusNeighborhood f Φ) :
    meridian hΦ * preferredLongitude hΦ = preferredLongitude hΦ * meridian hΦ :=
  torusLoopClass_comm hΦ 1 0 (-sphere3FramingNumber hΦ) 1

/-- The canonical abelianization isomorphism
$\pi_1(S^3 \setminus f(S^1), x_\partial)^{\mathrm{ab}} \simeq^* \mathrm{Multiplicative}\ \mathbb{Z}$
sending the meridian to $1$. -/
def abelianizationEquiv (hΦ : IsSolidTorusNeighborhood f Φ) :
    Group.Abelianization
      (FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (boundaryBasepoint hΦ)) ≃* Multiplicative ℤ :=
  have : PathConnectedSpace
      ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    pathConnectedSpace_compl_range_circle_sphere3 (continuous_core hΦ) (injective_core hΦ)
  AddEquiv.toMultiplicativeRight
    ((hurewiczHomologyAddEquiv
      (X := TopCat.of ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      (boundaryBasepoint hΦ)).trans
      (hΦ.complementHomologyEquiv isZero_reducedSingularHomology_sphere3_one
        isZero_reducedSingularHomology_sphere3_two).toAddEquiv)

/-- The canonical abelianization homomorphism $\epsilon_\Phi$ from the knot group to
$\mathrm{Multiplicative}\ \mathbb{Z}$ sending $\mathfrak{m}_\Phi \mapsto 1$ and
$\mathfrak{l}_\Phi \mapsto 0$. -/
def abelianizationHom (hΦ : IsSolidTorusNeighborhood f Φ) :
    FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (boundaryBasepoint hΦ) →* Multiplicative ℤ :=
  (abelianizationEquiv hΦ).toMonoidHom.comp Group.Abelianization.of

/-- Compatibility of `abelianizationEquiv` and `abelianizationHom` via
`Group.Abelianization.of`. -/
theorem abelianizationEquiv_apply (hΦ : IsSolidTorusNeighborhood f Φ)
    (g : FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (boundaryBasepoint hΦ)) :
    abelianizationEquiv hΦ (Group.Abelianization.of g) = abelianizationHom hΦ g := by
  rfl

/-- `abelianizationHom` factors through `Group.Abelianization.of` via `abelianizationEquiv`. -/
theorem abelianizationHom_eq_abelianizationEquiv_comp (hΦ : IsSolidTorusNeighborhood f Φ) :
    abelianizationHom hΦ = (abelianizationEquiv hΦ).toMonoidHom.comp Group.Abelianization.of := by
  rfl

/-- Evaluation of $\epsilon_\Phi$ on any boundary-torus loop class $\gamma_{p, q}$ gives
$p + n_\Phi q$. -/
theorem abelianizationHom_torusLoopClass (hΦ : IsSolidTorusNeighborhood f Φ) (p q : ℤ) :
    abelianizationHom hΦ (torusLoopClass hΦ p q) =
      Multiplicative.ofAdd (p + sphere3FramingNumber hΦ * q) := by
  have : PathConnectedSpace
      ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    pathConnectedSpace_compl_range_circle_sphere3 (continuous_core hΦ) (injective_core hΦ)
  apply Multiplicative.toAdd.injective
  have hval :
      Multiplicative.toAdd (abelianizationHom hΦ (torusLoopClass hΦ p q)) =
        (hΦ.complementHomologyEquiv isZero_reducedSingularHomology_sphere3_one
          isZero_reducedSingularHomology_sphere3_two)
          (hurewiczHomologyAddEquiv
            (X := TopCat.of ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
            (boundaryBasepoint hΦ)
            (Additive.ofMul (Group.Abelianization.of (torusLoopClass hΦ p q)))) :=
    rfl
  rw [hval, toAdd_ofAdd, torusLoopClass, hurewiczHomologyAddEquiv_ofMul_of_mk]
  have hhom :
      H₁AddEquivHomology
          (TopCat.of ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
          (loopClass ((torusCurve p q).map (boundaryToComplement hΦ).continuous)) =
        hΦ.boundaryHomologyMap
          (FramedBoundaryTorus.torusCurveClass hΦ.exteriorFrontierHomeomorph p q) := by
    rw [FramedBoundaryTorus.torusCurveClass_def,
      TauCeti.IsSolidTorusNeighborhood.boundaryHomologyMap_def]
    change H₁AddEquivHomology _
        (loopClass ((torusCurve p q).map (boundaryToComplement hΦ).continuous)) =
      singularHomologyMap ℤ 1 (ContinuousMap.inclusion hΦ.frontier_subset_compl_range)
        (H₁AddEquivHomology _
          (loopClass ((torusCurve p q).map hΦ.exteriorFrontierHomeomorph.continuous)))
    rw [ContinuousMap.singularHomologyMap_loopClass]
    rfl
  rw [hhom, hΦ.complementHomologyEquiv_boundaryHomologyMap
    isZero_reducedSingularHomology_sphere3_one isZero_reducedSingularHomology_sphere3_two,
    FramedBoundaryTorus.coord_torusCurveClass]
  rfl

/-- Evaluation of $\epsilon_\Phi$ on $(0, 1)$ recovers the Seifert framing number $n_\Phi$. -/
theorem sphere3FramingNumber_eq_toAdd_abelianizationHom (hΦ : IsSolidTorusNeighborhood f Φ) :
    sphere3FramingNumber hΦ =
      Multiplicative.toAdd (abelianizationHom hΦ (torusLoopClass hΦ 0 1)) := by
  rw [abelianizationHom_torusLoopClass hΦ 0 1, toAdd_ofAdd, zero_add, mul_one]

/-- The abelianization homomorphism sends the meridian to $1$. -/
@[simp]
theorem abelianizationHom_meridian (hΦ : IsSolidTorusNeighborhood f Φ) :
    abelianizationHom hΦ (meridian hΦ) = Multiplicative.ofAdd 1 := by
  simpa [meridian] using abelianizationHom_torusLoopClass hΦ 1 0

/-- The abelianization homomorphism sends the preferred longitude to $0$ (multiplicative $1$). -/
@[simp]
theorem abelianizationHom_preferredLongitude (hΦ : IsSolidTorusNeighborhood f Φ) :
    abelianizationHom hΦ (preferredLongitude hΦ) = 1 := by
  have h := abelianizationHom_torusLoopClass hΦ (-sphere3FramingNumber hΦ) 1
  simpa [preferredLongitude] using h

private theorem abelianizationHom_meridian_zpow (hΦ : IsSolidTorusNeighborhood f Φ) (n : ℤ) :
    abelianizationHom hΦ (meridian hΦ ^ n) = Multiplicative.ofAdd n := by
  rw [map_zpow, abelianizationHom_meridian, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]
  rfl

/-- The inverse of `abelianizationEquiv` sends $n \in \mathbb{Z}$ to the abelianization of
$\mathfrak{m}_\Phi^n$. -/
@[simp]
theorem abelianizationEquiv_symm_ofAdd (hΦ : IsSolidTorusNeighborhood f Φ) (n : ℤ) :
    (abelianizationEquiv hΦ).symm (Multiplicative.ofAdd n) =
      Group.Abelianization.of (meridian hΦ ^ n) := by
  apply (abelianizationEquiv hΦ).injective
  rw [MulEquiv.apply_symm_apply, abelianizationEquiv_apply, abelianizationHom_meridian_zpow]

/-- The abelianization homomorphism $\epsilon_\Phi \colon \pi_K \to^*
\mathrm{Multiplicative}\ \mathbb{Z}$ is surjective. -/
theorem abelianizationHom_surjective (hΦ : IsSolidTorusNeighborhood f Φ) :
    Function.Surjective (abelianizationHom hΦ) := fun k ↦
  ⟨meridian hΦ ^ Multiplicative.toAdd k, by
    rw [abelianizationHom_meridian_zpow, ofAdd_toAdd]⟩

/-- The kernel of $\epsilon_\Phi$ is precisely the commutator subgroup $[\pi_K, \pi_K]$. -/
theorem ker_abelianizationHom (hΦ : IsSolidTorusNeighborhood f Φ) :
    (abelianizationHom hΦ).ker =
      commutator
        (FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (boundaryBasepoint hΦ)) := by
  ext g
  rw [MonoidHom.mem_ker, abelianizationHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, map_eq_one_iff _ (abelianizationEquiv hΦ).injective]
  exact MonoidHom.mem_ker.symm.trans (by rw [Group.Abelianization.ker_of])

/-- The preferred longitude lies in the commutator subgroup $[\pi_K, \pi_K]$. -/
theorem preferredLongitude_mem_commutator (hΦ : IsSolidTorusNeighborhood f Φ) :
    preferredLongitude hΦ ∈
      commutator
        (FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (boundaryBasepoint hΦ)) := by
  rw [← ker_abelianizationHom hΦ, MonoidHom.mem_ker]
  exact abelianizationHom_preferredLongitude hΦ

/-- Conjugation by the meridian $\mathfrak{m}_\Phi$ defines an automorphism $\sigma_\Phi$ of the
commutator subgroup $[\pi_K, \pi_K]$. -/
def meridianConjAut (hΦ : IsSolidTorusNeighborhood f Φ) :
    MulAut
      (commutator
        (FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (boundaryBasepoint hΦ))) where
  toFun u :=
    ⟨meridian hΦ * u.1 * (meridian hΦ)⁻¹, by
      have hker : meridian hΦ * u.1 * (meridian hΦ)⁻¹ ∈ (abelianizationHom hΦ).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv]
        have hu : abelianizationHom hΦ u.1 = 1 := by
          rw [← MonoidHom.mem_ker, ker_abelianizationHom hΦ]
          exact u.2
        rw [hu, mul_one, mul_inv_cancel]
      rwa [ker_abelianizationHom hΦ] at hker⟩
  invFun u :=
    ⟨(meridian hΦ)⁻¹ * u.1 * meridian hΦ, by
      have hker : (meridian hΦ)⁻¹ * u.1 * meridian hΦ ∈ (abelianizationHom hΦ).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv]
        have hu : abelianizationHom hΦ u.1 = 1 := by
          rw [← MonoidHom.mem_ker, ker_abelianizationHom hΦ]
          exact u.2
        rw [hu, mul_one, inv_mul_cancel]
      rwa [ker_abelianizationHom hΦ] at hker⟩
  left_inv u := Subtype.ext (by
    change (meridian hΦ)⁻¹ * (meridian hΦ * u.1 * (meridian hΦ)⁻¹) * meridian hΦ = u.1
    group)
  right_inv u := Subtype.ext (by
    change meridian hΦ * ((meridian hΦ)⁻¹ * u.1 * meridian hΦ) * (meridian hΦ)⁻¹ = u.1
    group)
  map_mul' u v := Subtype.ext (by
    change meridian hΦ * (u.1 * v.1) * (meridian hΦ)⁻¹ =
      (meridian hΦ * u.1 * (meridian hΦ)⁻¹) * (meridian hΦ * v.1 * (meridian hΦ)⁻¹)
    group)

@[simp]
theorem coe_meridianConjAut_apply (hΦ : IsSolidTorusNeighborhood f Φ)
    (u : commutator
      (FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (boundaryBasepoint hΦ))) :
    (meridianConjAut hΦ u : FundamentalGroup _ (boundaryBasepoint hΦ)) =
      meridian hΦ * u.1 * (meridian hΦ)⁻¹ := by
  rfl

@[simp]
theorem coe_meridianConjAut_symm_apply (hΦ : IsSolidTorusNeighborhood f Φ)
    (u : commutator
      (FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (boundaryBasepoint hΦ))) :
    ((meridianConjAut hΦ).symm u : FundamentalGroup _ (boundaryBasepoint hΦ)) =
      (meridian hΦ)⁻¹ * u.1 * meridian hΦ := by
  rfl

/-- Iterated meridian conjugation acts by conjugation with $\mathfrak{m}_\Phi^n$. -/
theorem coe_meridianConjAut_zpow_apply (hΦ : IsSolidTorusNeighborhood f Φ) (n : ℤ)
    (u : commutator
      (FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (boundaryBasepoint hΦ))) :
    (((meridianConjAut hΦ) ^ n) u : FundamentalGroup _ (boundaryBasepoint hΦ)) =
      meridian hΦ ^ n * u.1 * meridian hΦ ^ (-n) := by
  induction n using Int.induction_on generalizing u with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih, coe_meridianConjAut_apply, zpow_add_one,
      neg_add, zpow_add, zpow_neg_one]
    group
  | pred m ih =>
    have hinv :
        ((meridianConjAut hΦ)⁻¹ u : FundamentalGroup _ (boundaryBasepoint hΦ)) =
          (meridian hΦ)⁻¹ * u.1 * meridian hΦ := rfl
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulAut.mul_apply, ih, hinv, zpow_add, zpow_neg_one,
      neg_add, neg_neg, neg_neg, zpow_add, zpow_one]
    group

/-- Meridian conjugation fixes the preferred longitude. -/
theorem meridianConjAut_preferredLongitude (hΦ : IsSolidTorusNeighborhood f Φ) :
    meridianConjAut hΦ ⟨preferredLongitude hΦ, preferredLongitude_mem_commutator hΦ⟩ =
      ⟨preferredLongitude hΦ, preferredLongitude_mem_commutator hΦ⟩ := by
  apply Subtype.ext
  rw [coe_meridianConjAut_apply, meridian_mul_preferredLongitude hΦ, mul_inv_cancel_right]

/-- Semidirect product equivalence `[G, G] ⋊_σ ℤ ≃* G` induced by a homomorphism
`ε : G →* Multiplicative ℤ` with kernel `[G, G]` and a splitting generator `m` satisfying
`ε m = 1`. -/
def semidirectEquivOfSplit {G : Type*} [Group G] (ε : G →* Multiplicative ℤ) (m : G)
    (hm : ε m = Multiplicative.ofAdd (1 : ℤ)) (hker : ε.ker = commutator G)
    (σ : MulAut (commutator G))
    (hσ : ∀ (n : ℤ) (u : commutator G), ((σ ^ n) u : G) = m ^ n * u.1 * m ^ (-n)) :
    commutator G ⋊[zpowersHom _ σ] Multiplicative ℤ ≃* G where
  toFun x := (x.left : G) * m ^ Multiplicative.toAdd x.right
  invFun g :=
    SemidirectProduct.mk
      ⟨g * m ^ (-Multiplicative.toAdd (ε g)), by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_zpow, hm, ← ofAdd_zsmul, zsmul_eq_mul,
          mul_one, Int.cast_id, ofAdd_neg, ofAdd_toAdd, mul_inv_cancel]⟩
      (ε g)
  left_inv x := by
    have hab : ε ((x.left : G) * m ^ Multiplicative.toAdd x.right) = x.right := by
      have hu : ε x.left.1 = 1 := by rw [← MonoidHom.mem_ker, hker]; exact x.left.2
      rw [map_mul, hu, one_mul, map_zpow, hm, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id,
        ofAdd_toAdd]
    refine SemidirectProduct.ext (Subtype.ext ?_) hab
    dsimp only
    rw [hab, zpow_neg, mul_inv_cancel_right]
  right_inv g := by
    dsimp only
    rw [zpow_neg, inv_mul_cancel_right]
  map_mul' x y := by
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul,
      zpowersHom_apply, hσ, toAdd_mul, zpow_add]
    group

/-- Evaluation of `semidirectEquivOfSplit` on a pair `(u, k)`. -/
theorem semidirectEquivOfSplit_apply {G : Type*} [Group G] (ε : G →* Multiplicative ℤ) (m : G)
    (hm : ε m = Multiplicative.ofAdd (1 : ℤ)) (hker : ε.ker = commutator G)
    (σ : MulAut (commutator G))
    (hσ : ∀ (n : ℤ) (u : commutator G), ((σ ^ n) u : G) = m ^ n * u.1 * m ^ (-n))
    (x : commutator G ⋊[zpowersHom _ σ] Multiplicative ℤ) :
    semidirectEquivOfSplit ε m hm hker σ hσ x =
      (x.left : G) * m ^ Multiplicative.toAdd x.right := by
  rfl

/-- Left commutator component of `(semidirectEquivOfSplit ...).symm g`. -/
theorem coe_semidirectEquivOfSplit_symm_left {G : Type*} [Group G] (ε : G →* Multiplicative ℤ)
    (m : G) (hm : ε m = Multiplicative.ofAdd (1 : ℤ)) (hker : ε.ker = commutator G)
    (σ : MulAut (commutator G))
    (hσ : ∀ (n : ℤ) (u : commutator G), ((σ ^ n) u : G) = m ^ n * u.1 * m ^ (-n)) (g : G) :
    (((semidirectEquivOfSplit ε m hm hker σ hσ).symm g).left : G) =
      g * m ^ (-Multiplicative.toAdd (ε g)) := by
  rfl

/-- Right cyclic component of `(semidirectEquivOfSplit ...).symm g`. -/
theorem semidirectEquivOfSplit_symm_right {G : Type*} [Group G] (ε : G →* Multiplicative ℤ)
    (m : G) (hm : ε m = Multiplicative.ofAdd (1 : ℤ)) (hker : ε.ker = commutator G)
    (σ : MulAut (commutator G))
    (hσ : ∀ (n : ℤ) (u : commutator G), ((σ ^ n) u : G) = m ^ n * u.1 * m ^ (-n)) (g : G) :
    ((semidirectEquivOfSplit ε m hm hker σ hσ).symm g).right = ε g := by
  rfl

/-- The exact semidirect product decomposition
$[\pi_K, \pi_K] \rtimes_{\sigma_\Phi} \mathbb{Z} \simeq^* \pi_K(x_\partial)$,
sending $(u, k) \mapsto u \cdot \mathfrak{m}_\Phi^k$. -/
def fundamentalGroupSemidirectEquiv (hΦ : IsSolidTorusNeighborhood f Φ) :
    commutator
        (FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (boundaryBasepoint hΦ)) ⋊[zpowersHom _ (meridianConjAut hΦ)] Multiplicative ℤ ≃*
      FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (boundaryBasepoint hΦ) :=
  semidirectEquivOfSplit (abelianizationHom hΦ) (meridian hΦ) (abelianizationHom_meridian hΦ)
    (ker_abelianizationHom hΦ) (meridianConjAut hΦ) (coe_meridianConjAut_zpow_apply hΦ)

theorem fundamentalGroupSemidirectEquiv_apply (hΦ : IsSolidTorusNeighborhood f Φ)
    (x : commutator
        (FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (boundaryBasepoint hΦ)) ⋊[zpowersHom _ (meridianConjAut hΦ)] Multiplicative ℤ) :
    fundamentalGroupSemidirectEquiv hΦ x =
      (x.left : FundamentalGroup _ (boundaryBasepoint hΦ)) *
        meridian hΦ ^ Multiplicative.toAdd x.right := by
  rfl

/-- Left commutator component of `(fundamentalGroupSemidirectEquiv hΦ).symm g`. -/
theorem coe_fundamentalGroupSemidirectEquiv_symm_left (hΦ : IsSolidTorusNeighborhood f Φ)
    (g : FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (boundaryBasepoint hΦ)) :
    (((fundamentalGroupSemidirectEquiv hΦ).symm g).left :
        FundamentalGroup _ (boundaryBasepoint hΦ)) =
      g * meridian hΦ ^ (-Multiplicative.toAdd (abelianizationHom hΦ g)) := by
  rfl

/-- Right cyclic component of `(fundamentalGroupSemidirectEquiv hΦ).symm g`. -/
theorem fundamentalGroupSemidirectEquiv_symm_right (hΦ : IsSolidTorusNeighborhood f Φ)
    (g : FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (boundaryBasepoint hΦ)) :
    ((fundamentalGroupSemidirectEquiv hΦ).symm g).right = abelianizationHom hΦ g := by
  rfl

theorem fundamentalGroupSemidirectEquiv_inl (hΦ : IsSolidTorusNeighborhood f Φ)
    (u : commutator
      (FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (boundaryBasepoint hΦ))) :
    fundamentalGroupSemidirectEquiv hΦ (SemidirectProduct.inl u) = u.1 := by
  simp [fundamentalGroupSemidirectEquiv_apply]

theorem fundamentalGroupSemidirectEquiv_inr (hΦ : IsSolidTorusNeighborhood f Φ)
    (k : Multiplicative ℤ) :
    fundamentalGroupSemidirectEquiv hΦ (SemidirectProduct.inr k) =
      meridian hΦ ^ Multiplicative.toAdd k := by
  simp [fundamentalGroupSemidirectEquiv_apply]

theorem fundamentalGroupSemidirectEquiv_inr_one (hΦ : IsSolidTorusNeighborhood f Φ) :
    fundamentalGroupSemidirectEquiv hΦ (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) =
      meridian hΦ := by
  simp [fundamentalGroupSemidirectEquiv_apply]

@[simp]
theorem fundamentalGroupSemidirectEquiv_symm_meridian (hΦ : IsSolidTorusNeighborhood f Φ) :
    (fundamentalGroupSemidirectEquiv hΦ).symm (meridian hΦ) =
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
  apply (fundamentalGroupSemidirectEquiv hΦ).injective
  simp [fundamentalGroupSemidirectEquiv_apply]

@[simp]
theorem fundamentalGroupSemidirectEquiv_symm_preferredLongitude
    (hΦ : IsSolidTorusNeighborhood f Φ) :
    (fundamentalGroupSemidirectEquiv hΦ).symm (preferredLongitude hΦ) =
      SemidirectProduct.inl ⟨preferredLongitude hΦ, preferredLongitude_mem_commutator hΦ⟩ := by
  apply (fundamentalGroupSemidirectEquiv hΦ).injective
  simp [fundamentalGroupSemidirectEquiv_apply]

/-- Transported meridian at an arbitrary basepoint $x_0$ along a path $\alpha \colon x_0 \leadsto
x_\partial$. -/
def meridianAt (hΦ : IsSolidTorusNeighborhood f Φ)
    {x₀ : ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    (α : Path x₀ (boundaryBasepoint hΦ)) :
    FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm (meridian hΦ)

/-- Explicit formula for `meridianAt` in terms of `fundamentalGroupMulEquivOfPath`. -/
theorem meridianAt_eq (hΦ : IsSolidTorusNeighborhood f Φ)
    {x₀ : ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    (α : Path x₀ (boundaryBasepoint hΦ)) :
    meridianAt hΦ α = (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm (meridian hΦ) := by
  rfl

/-- Transported preferred longitude at an arbitrary basepoint $x_0$ along a path
$\alpha \colon x_0 \leadsto x_\partial$. -/
def preferredLongitudeAt (hΦ : IsSolidTorusNeighborhood f Φ)
    {x₀ : ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    (α : Path x₀ (boundaryBasepoint hΦ)) :
    FundamentalGroup ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm (preferredLongitude hΦ)

/-- Explicit formula for `preferredLongitudeAt` in terms of `fundamentalGroupMulEquivOfPath`. -/
theorem preferredLongitudeAt_eq (hΦ : IsSolidTorusNeighborhood f Φ)
    {x₀ : ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    (α : Path x₀ (boundaryBasepoint hΦ)) :
    preferredLongitudeAt hΦ α =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm (preferredLongitude hΦ) := by
  rfl

theorem fundamentalGroupMulEquivOfPath_meridianAt (hΦ : IsSolidTorusNeighborhood f Φ)
    {x₀ : ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    (α : Path x₀ (boundaryBasepoint hΦ)) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath α (meridianAt hΦ α) = meridian hΦ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath α).apply_symm_apply (meridian hΦ)

theorem fundamentalGroupMulEquivOfPath_preferredLongitudeAt (hΦ : IsSolidTorusNeighborhood f Φ)
    {x₀ : ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    (α : Path x₀ (boundaryBasepoint hΦ)) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath α (preferredLongitudeAt hΦ α) =
      preferredLongitude hΦ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath α).apply_symm_apply (preferredLongitude hΦ)

end Sphere3

end IsSolidTorusNeighborhood

namespace SmoothCircleEmbedding

/-- Every smooth knot in $S^3$ admits a solid-torus neighborhood. -/
theorem exists_isSolidTorusNeighborhood
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsSolidTorusNeighborhood K Φ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have h2 : ContMDiff (𝓡 1) (𝓡 3) 2 K := K.toContMDiffMap.contMDiff.of_le (by simp)
  have himm : ∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 3) K z) := fun z ↦
    K.isSmoothEmbedding_toFun.isImmersion.mfderiv_injective (by simp) z
  obtain ⟨Φ, hΦ, -⟩ := exists_isSolidTorusNeighborhood_sphere h2 himm
    K.isSmoothEmbedding_toFun.isEmbedding.injective
    (Filter.univ_mem : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ 𝓝ˢ (range K))
  exact ⟨Φ, hΦ⟩

end SmoothCircleEmbedding

end PaperLib.KnotTheory.Alexander.KnotComplement

end
