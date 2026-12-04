module

public import PaperLib.Geometry.Manifold.LieGroupoid.Morphism
public import PaperLib.Geometry.Orbifold.Chart
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proper Étale Lie Groupoids, Inertia Orbifolds, Age Grading, and Frame Bundle Quotients

This module develops proper étale Lie groupoid presentations of effective and ineffective smooth
orbifolds, their coarse Hausdorff orbit spaces and finite vertex stabilizer groups, the inertia
groupoid $\Lambda\mathcal{G}$ and $k$-multisectors $\mathcal{G}_k$, Morita equivalence invariance,
the fermionic rational age shift $\iota(g)$ with its complementary involution and Gorenstein
$\mathrm{SL}(d, \mathbb{C})$ integrality laws, the global quotient presentation of effective
orbifolds via orthonormal frame bundles, and explicit Gorenstein vs. non-Gorenstein age witnesses
on cyclic surface quotient singularities $[\mathbb{C}^2 / \mu_m]$.

## Main declarations

* `Geometry.Manifold.ProperEtaleOrbifoldGroupoid`: smooth proper étale Lie groupoid presentation
  $\mathcal{G} = (G_1 \rightrightarrows G_0)$, with `discrete` manifold constructor, orbit setoid
  `orbitSetoid`, coarse space `CoarseSpace`, open quotient map `coarseQuotientMap`, Hausdorffness
  `t2Space_coarseSpace`, discrete hom-fibers, and finite vertex isotropy `finite_isotropyGroup`.
* `Geometry.Manifold.InertiaObj`, `Geometry.Manifold.conjLoop`, `Geometry.Manifold.InertiaHom`,
  `Geometry.Manifold.TwistedSector`, `Geometry.Manifold.sectorInvolution`,
  `Geometry.Manifold.Multisector`: the inertia groupoid $\Lambda\mathcal{G}$, coarse twisted
  sectors $|\Lambda\mathcal{G}|$ with inversion involution, and $k$-multisectors $\mathcal{G}_k$.
* `Geometry.Manifold.GroupoidMoritaEquiv`: categorical Morita equivalence between Lie groupoids,
  inducing bijections on coarse spaces (`coarseSpaceEquiv`), vertex isotropy groups
  (`isotropyMulEquiv`), and twisted sectors (`twistedSectorEquiv`) intertwining inversion.
* `Geometry.Manifold.orbifoldAgeShift`, `Geometry.Manifold.invEigenWeights`,
  `Geometry.Manifold.fixedSubspaceDim`, `Geometry.Manifold.fixedSubspaceCodim`,
  `Geometry.Manifold.orbifold_age_involution_sum`: rational fermionic age shift $\iota(g)$,
  scaling and permutation (conjugation/Morita) invariance, complementary involution identity
  $\iota(g) + \iota(g^{-1}) = d - \dim_{\mathbb{C}} \mathrm{Fix}(g)$, and complex determinant
  $\mathrm{SL}(d, \mathbb{C})$ integrality characterization.
* `Geometry.Manifold.OrthonormalFrame`, `Geometry.Manifold.ChartFrameSpace`,
  `Geometry.Manifold.ChartFrameBundle`, `Geometry.Manifold.effective_orbifold_frame_quotient`:
  freeness of faithful orthogonal isotropy actions on chart orthonormal frames, almost-free
  $\mathrm{O}(n)$-action with finite stabilizers isomorphic to vertex isotropy, and canonical
  homeomorphism between the frame-bundle $\mathrm{O}(n)$-quotient and the orbifold chart target.
* `Geometry.Manifold.anSingularityWeights`, `Geometry.Manifold.an_singularity_age_witness`,
  `Geometry.Manifold.non_gorenstein_cyclic_surface_age_witness`: crepant Gorenstein age
  evaluation on $[\mathbb{C}^2 / \mu_m]$ ($A_{m-1}$ singularity, $m \ge 2$) and non-Gorenstein
  fractional-age sharpness witness on $\frac{1}{3}(1, 1)$.

## Literature

A. Adem, J. Leida, and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
171, Cambridge University Press (2007), Chapters 1–3; I. Moerdijk, *Orbifolds as groupoids: an
introduction*, Contemp. Math. 310 (2002), 205–222.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Geometry.Manifold

universe u v w z u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂

/-! ### 1. Proper Étale Lie Groupoid Orbifold Presentations, Coarse Spaces, and Finite Isotropy -/

section ProperEtalePresentation

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  (G : Type z) [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]

/-- A **proper étale Lie groupoid orbifold presentation** $\mathcal{G} = (G_1 \rightrightarrows
G_0)$ over smooth real manifolds `M` (objects) and `G` (arrows), where both `src` and `tgt` are
smooth local diffeomorphisms (`IsEtale`) and the anchor `(src, tgt) : G → M × M` is a proper map
(`IsProper`). -/
structure ProperEtaleOrbifoldGroupoid extends LieGroupoid IM IG M G where
  /-- Properness of the source-target anchor `(src, tgt) : G → M × M`. -/
  isProper : toLieGroupoid.IsProper
  /-- Étaleness (`IsLocalDiffeomorph`) of both `src` and `tgt`. -/
  isEtale : toLieGroupoid.IsEtale

namespace ProperEtaleOrbifoldGroupoid

variable {IM IG M G}
variable (PG : ProperEtaleOrbifoldGroupoid IM IG M G)

/-- Every `ProperEtaleOrbifoldGroupoid` satisfies `LieGroupoid.IsProperEtale`. -/
theorem isProperEtale : PG.toLieGroupoid.IsProperEtale :=
  PG.toLieGroupoid.isProperEtale_iff.mpr ⟨PG.isProper, PG.isEtale⟩

variable (IM M) in
/-- Every Hausdorff smooth manifold `M` defines a canonical unit-isotropy proper étale orbifold
groupoid `M ⇉ M`. -/
def discrete [T2Space M] :
    ProperEtaleOrbifoldGroupoid IM IM M M where
  toLieGroupoid := LieGroupoid.discrete IM M
  isProper := LieGroupoid.isProper_discrete
  isEtale := LieGroupoid.isEtale_discrete

/-- The orbit equivalence relation on objects `M`: `x ≈ y` iff there exists an arrow `g : G` with
`src g = x` and `tgt g = y`. -/
def orbitSetoid : Setoid M where
  r x y := ∃ g : G, PG.src g = x ∧ PG.tgt g = y
  iseqv :=
    { refl := fun x ↦ ⟨PG.unit x, PG.src_unit x, PG.tgt_unit x⟩
      symm := fun ⟨g, hs, ht⟩ ↦ ⟨PG.inv g, by rw [PG.src_inv, ht], by rw [PG.tgt_inv, hs]⟩
      trans := fun ⟨g, hgs, hgt⟩ ⟨h, hhs, hht⟩ ↦
        have hcomp : PG.src h = PG.tgt g := hhs.trans hgt.symm
        ⟨PG.mul h g, by rw [PG.src_mul hcomp, hgs], by rw [PG.tgt_mul hcomp, hht]⟩ }

/-- The coarse orbit space $|\mathcal{G}| = G_0 / G_1$ of a proper étale Lie groupoid. -/
abbrev CoarseSpace : Type w :=
  Quotient PG.orbitSetoid

instance instNonemptyCoarseSpace [hM : Nonempty M] : Nonempty PG.CoarseSpace :=
  let ⟨x⟩ := hM
  ⟨Quotient.mk PG.orbitSetoid x⟩

/-- The canonical continuous orbit projection $\pi \colon G_0 \to |\mathcal{G}|$. -/
def coarseQuotientMap : C(M, PG.CoarseSpace) where
  toFun := Quotient.mk PG.orbitSetoid
  continuous_toFun := continuous_quotient_mk'

/-- Evaluating `coarseQuotientMap` produces the `orbitSetoid` equivalence class. -/
@[simp, grind =]
theorem coarseQuotientMap_apply (x : M) :
    PG.coarseQuotientMap x = Quotient.mk PG.orbitSetoid x :=
  rfl

/-- Source and target of any arrow project to the same point in `CoarseSpace`. -/
theorem coarseQuotientMap_tgt_eq_src (g : G) :
    PG.coarseQuotientMap (PG.tgt g) = PG.coarseQuotientMap (PG.src g) :=
  Quotient.sound ⟨PG.inv g, PG.src_inv g, PG.tgt_inv g⟩

/-- The orbit projection $\pi \colon G_0 \to |\mathcal{G}|$ is an open map because `src` is
continuous and `tgt` is a smooth local diffeomorphism (hence open). -/
theorem isOpenMap_coarseQuotientMap : IsOpenMap PG.coarseQuotientMap := by
  intro U hU
  rw [isOpen_coinduced]
  have hsat : (Quotient.mk PG.orbitSetoid) ⁻¹' (PG.coarseQuotientMap '' U) =
      PG.tgt '' (PG.src ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x, hxU, hxy⟩
      have heq : Quotient.mk PG.orbitSetoid x = Quotient.mk PG.orbitSetoid y := hxy
      rcases Quotient.exact heq with ⟨g, hgs, hgt⟩
      exact ⟨g, by rw [Set.mem_preimage, hgs]; exact hxU, hgt⟩
    · rintro ⟨g, hgU, rfl⟩
      exact ⟨PG.src g, hgU, Quotient.sound ⟨g, rfl, rfl⟩⟩
  change IsOpen ((Quotient.mk PG.orbitSetoid) ⁻¹' (PG.coarseQuotientMap '' U))
  rw [hsat]
  exact (PG.toLieGroupoid.isEtale_iff.mp PG.isEtale).2.isOpenMap _
    (hU.preimage PG.contMDiff_src.continuous)

/-- Because `(src, tgt) : G → M × M` is proper (hence closed), the orbit relation graph is closed
in `M × M`. -/
theorem isClosed_orbitRel : IsClosed {p : M × M | PG.orbitSetoid.r p.1 p.2} := by
  have himg : {p : M × M | PG.orbitSetoid.r p.1 p.2} =
      (fun g : G ↦ (PG.src g, PG.tgt g)) '' Set.univ := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨g, rfl, rfl⟩
      exact ⟨g, Set.mem_univ g, rfl⟩
    · rintro ⟨g, _, h⟩
      exact ⟨g, congrArg Prod.fst h, congrArg Prod.snd h⟩
  rw [himg]
  exact (PG.toLieGroupoid.isProper_iff.mp PG.isProper).isClosedMap Set.univ isClosed_univ

/-- **Hausdorffness of the coarse space $|\mathcal{G}|$**: for every proper étale Lie groupoid
presentation, the coarse orbit space `PG.CoarseSpace` is Hausdorff (`T2Space`). -/
theorem t2Space_coarseSpace : T2Space PG.CoarseSpace := by
  rw [t2_iff_isClosed_diagonal]
  have hopen2 : IsOpenMap (fun p : M × M ↦ (PG.coarseQuotientMap p.1, PG.coarseQuotientMap p.2)) :=
    PG.isOpenMap_coarseQuotientMap.prodMap PG.isOpenMap_coarseQuotientMap
  have hcont2 : Continuous (fun p : M × M ↦ (PG.coarseQuotientMap p.1, PG.coarseQuotientMap p.2)) :=
    PG.coarseQuotientMap.continuous.prodMap PG.coarseQuotientMap.continuous
  have hsurj2 : Surjective (fun p : M × M ↦ (PG.coarseQuotientMap p.1, PG.coarseQuotientMap p.2)) :=
    Quotient.mk_surjective.prodMap Quotient.mk_surjective
  have hquot : IsQuotientMap
      (fun p : M × M ↦ (PG.coarseQuotientMap p.1, PG.coarseQuotientMap p.2)) :=
    hopen2.isQuotientMap hcont2 hsurj2
  rw [← hquot.isClosed_preimage]
  have hpre : (fun p : M × M ↦ (PG.coarseQuotientMap p.1, PG.coarseQuotientMap p.2)) ⁻¹'
      diagonal PG.CoarseSpace = {p : M × M | PG.orbitSetoid.r p.1 p.2} := by
    ext ⟨x, y⟩
    change PG.coarseQuotientMap x = PG.coarseQuotientMap y ↔ PG.orbitSetoid.r x y
    exact Quotient.eq
  rw [hpre]
  exact PG.isClosed_orbitRel

instance instT2SpaceCoarseSpace : T2Space PG.CoarseSpace :=
  PG.t2Space_coarseSpace

/-- Every arrow fiber `{g : G | src g = x ∧ tgt g = y}` of a proper étale Lie groupoid is finite
(compact by properness of `(src, tgt)` and locally isolated because `src` is a local
diffeomorphism). -/
theorem finite_homFiber (x y : M) : ({g : G | PG.src g = x ∧ PG.tgt g = y} : Set G).Finite := by
  classical
  let S : Set G := (fun g : G ↦ (PG.src g, PG.tgt g)) ⁻¹' {(x, y)}
  have hS_eq : ({g : G | PG.src g = x ∧ PG.tgt g = y} : Set G) = S := by
    ext g; simp [S]
  rw [hS_eq]
  have hcomp : IsCompact S :=
    (PG.toLieGroupoid.isProper_iff.mp PG.isProper).isCompact_preimage isCompact_singleton
  have hetale_src := (PG.toLieGroupoid.isEtale_iff.mp PG.isEtale).1.isLocalHomeomorph
  choose e he_mem he_eq using fun g : S ↦ hetale_src g.1
  have hcov : S ⊆ ⋃ g : S, (e g).source := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, he_mem ⟨z, hz⟩⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun g : S ↦ (e g).source)
    (fun g ↦ (e g).open_source) hcov
  refine (t.image Subtype.val).finite_toSet.subset fun z hz ↦ ?_
  have hzU := ht hz
  rw [Set.mem_iUnion₂] at hzU
  rcases hzU with ⟨g, hgt, hze⟩
  have hsrc : PG.src z = PG.src g.1 := by
    have hzS : (PG.src z, PG.tgt z) = (x, y) := hz
    have hgS : (PG.src g.1, PG.tgt g.1) = (x, y) := g.2
    exact (congrArg Prod.fst hzS).trans (congrArg Prod.fst hgS).symm
  have hez : e g z = e g g.1 := by
    rw [← congrFun (he_eq g) z, ← congrFun (he_eq g) g.1, hsrc]
  have hzg : z = g.1 := (e g).injOn hze (he_mem g) hez
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨g, hgt, hzg.symm⟩

/-- **Finiteness of stabilizer groups**: at every object `x : M`, the vertex isotropy group
`PG.toLieGroupoid.isotropyGroup x` is finite. -/
theorem finite_isotropyGroup (x : M) : Finite (PG.toLieGroupoid.isotropyGroup x) :=
  (PG.finite_homFiber x x).to_subtype

instance instFiniteIsotropyGroup (x : M) : Finite (PG.toLieGroupoid.isotropyGroup x) :=
  PG.finite_isotropyGroup x

end ProperEtaleOrbifoldGroupoid

end ProperEtalePresentation

/-! ### 2. Inertia Groupoid $\Lambda\mathcal{G}$, Multisectors, and Morita Equivalence -/

section InertiaAndMorita

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {G : Type z} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]

/-- Objects of the inertia groupoid $\Lambda\mathcal{G}$: loops $S_0 = \{g \in G \mid
\mathrm{src}(g) = \mathrm{tgt}(g)\}$. -/
abbrev InertiaObj (LG : LieGroupoid IM IG M G) : Type z :=
  {g : G // LG.src g = LG.tgt g}

instance instNonemptyInertiaObj (LG : LieGroupoid IM IG M G) [Nonempty M] :
    Nonempty (InertiaObj LG) :=
  let ⟨x⟩ := ‹Nonempty M›
  ⟨⟨LG.unit x, (LG.src_unit x).trans (LG.tgt_unit x).symm⟩⟩

/-- Conjugation of an inertia loop `g ∈ S₀` by an arrow `h : G` with `src h = src g`, yielding the
loop `h ∘ g ∘ h⁻¹` based at `tgt h`. -/
def conjLoop (LG : LieGroupoid IM IG M G) (g : InertiaObj LG) {h : G}
    (hh : LG.src h = LG.src g.1) : InertiaObj LG :=
  ⟨LG.mul (LG.mul h g.1) (LG.inv h), by
    have h1 : LG.src h = LG.tgt g.1 := hh.trans g.2
    have h2 : LG.src (LG.mul h g.1) = LG.tgt (LG.inv h) := by
      rw [LG.src_mul h1, LG.tgt_inv, hh]
    rw [LG.src_mul h2, LG.src_inv, LG.tgt_mul h2, LG.tgt_mul h1]⟩

/-- Basepoint of a conjugated inertia loop: `src (conjLoop LG g hh) = tgt h`. -/
@[simp, grind =]
theorem src_conjLoop (LG : LieGroupoid IM IG M G) (g : InertiaObj LG) {h : G}
    (hh : LG.src h = LG.src g.1) :
    LG.src (conjLoop LG g hh).1 = LG.tgt h := by
  have h1 : LG.src h = LG.tgt g.1 := hh.trans g.2
  have h2 : LG.src (LG.mul h g.1) = LG.tgt (LG.inv h) := by
    rw [LG.src_mul h1, LG.tgt_inv, hh]
  change LG.src (LG.mul (LG.mul h g.1) (LG.inv h)) = LG.tgt h
  rw [LG.src_mul h2, LG.src_inv]

/-- Conjugating an inertia loop `g` by the unit arrow at `src g` acts as the identity. -/
@[simp]
theorem conjLoop_unit (LG : LieGroupoid IM IG M G) (g : InertiaObj LG) :
    conjLoop LG g (LG.src_unit (LG.src g.1)) = g := by
  apply Subtype.ext
  change LG.mul (LG.mul (LG.unit (LG.src g.1)) g.1) (LG.inv (LG.unit (LG.src g.1))) = g.1
  have hunit : LG.unit (LG.src g.1) = LG.unit (LG.tgt g.1) := congrArg LG.unit g.2
  rw [LG.inv_unit, hunit, LG.mul_unit_left, ← hunit, LG.mul_unit_right]

/-- Conjugation of inertia loops is associative along composable arrows `k` and `h`. -/
theorem conjLoop_mul (LG : LieGroupoid IM IG M G) (g : InertiaObj LG) {h k : G}
    (hh : LG.src h = LG.src g.1) (hk : LG.src k = LG.tgt h) :
    conjLoop LG (conjLoop LG g hh) (hk.trans (src_conjLoop LG g hh).symm) =
      conjLoop LG g ((LG.src_mul hk).trans hh) := by
  apply Subtype.ext
  have h1 : LG.src h = LG.tgt g.1 := hh.trans g.2
  have h2 : LG.src (LG.mul h g.1) = LG.tgt (LG.inv h) := by
    rw [LG.src_mul h1, LG.tgt_inv, hh]
  have h4 : LG.src k = LG.tgt (LG.mul h g.1) := by
    rw [LG.tgt_mul h1, hk]
  have h5 : LG.src (LG.mul k h) = LG.tgt g.1 := by
    rw [LG.src_mul hk, h1]
  have h6 : LG.src (LG.mul (LG.mul k h) g.1) = LG.tgt (LG.inv h) := by
    rw [LG.src_mul h5, LG.tgt_inv, hh]
  have h8 : LG.src (LG.inv h) = LG.tgt (LG.inv k) := by
    rw [LG.src_inv, LG.tgt_inv, hk]
  change LG.mul (LG.mul k (LG.mul (LG.mul h g.1) (LG.inv h))) (LG.inv k) =
    LG.mul (LG.mul (LG.mul k h) g.1) (LG.inv (LG.mul k h))
  calc
    LG.mul (LG.mul k (LG.mul (LG.mul h g.1) (LG.inv h))) (LG.inv k)
      = LG.mul (LG.mul (LG.mul k (LG.mul h g.1)) (LG.inv h)) (LG.inv k) := by
          rw [← LG.mul_assoc h4 h2]
    _ = LG.mul (LG.mul (LG.mul (LG.mul k h) g.1) (LG.inv h)) (LG.inv k) := by
          rw [← LG.mul_assoc hk h1]
    _ = LG.mul (LG.mul (LG.mul k h) g.1) (LG.mul (LG.inv h) (LG.inv k)) :=
          LG.mul_assoc h6 h8
    _ = LG.mul (LG.mul (LG.mul k h) g.1) (LG.inv (LG.mul k h)) := by
          rw [LG.inv_mul hk]

/-- Morphisms in the inertia groupoid $\Lambda\mathcal{G}$ from `g₁` to `g₂`: arrows `h : G` from
`src g₁` to `src g₂` conjugating `g₁` into `g₂`. -/
@[ext]
structure InertiaHom (LG : LieGroupoid IM IG M G) (g₁ g₂ : InertiaObj LG) where
  /-- Conjugating arrow `h : G`. -/
  arrow : G
  /-- Source compatibility `src h = src g₁`. -/
  src_arrow : LG.src arrow = LG.src g₁.1
  /-- Conjugation law `h ∘ g₁ ∘ h⁻¹ = g₂`. -/
  conj_eq : conjLoop LG g₁ src_arrow = g₂

/-- Target basepoint compatibility `tgt h = src g₂` for an inertia morphism `h : g₁ ⟶ g₂`. -/
theorem InertiaHom.tgt_arrow_eq {LG : LieGroupoid IM IG M G} {g₁ g₂ : InertiaObj LG}
    (f : InertiaHom LG g₁ g₂) : LG.tgt f.arrow = LG.src g₂.1 := by
  have h := congrArg (fun z : InertiaObj LG ↦ LG.src z.1) f.conj_eq
  exact (src_conjLoop LG g₁ f.src_arrow).symm.trans h

/-- Canonical `CategoryTheory.Groupoid` instance on the inertia objects `InertiaObj LG`. -/
instance instGroupoidInertiaObj (LG : LieGroupoid IM IG M G) :
    CategoryTheory.Groupoid (InertiaObj LG) where
  Hom := InertiaHom LG
  id g :=
    { arrow := LG.unit (LG.src g.1)
      src_arrow := LG.src_unit (LG.src g.1)
      conj_eq := conjLoop_unit LG g }
  comp f k :=
    { arrow := LG.mul k.arrow f.arrow
      src_arrow := by
        have hkf : LG.src k.arrow = LG.tgt f.arrow := k.src_arrow.trans f.tgt_arrow_eq.symm
        rw [LG.src_mul hkf, f.src_arrow]
      conj_eq := by
        have hkf : LG.src k.arrow = LG.tgt f.arrow := k.src_arrow.trans f.tgt_arrow_eq.symm
        have hmul := (conjLoop_mul LG _ f.src_arrow hkf).symm
        exact hmul.trans (by
          rcases f with ⟨fa, hfs, rfl⟩
          exact k.conj_eq) }
  id_comp {g₁ g₂} f := by
    ext
    change LG.mul f.arrow (LG.unit (LG.src g₁.1)) = f.arrow
    rw [← f.src_arrow, LG.mul_unit_right]
  comp_id {g₁ g₂} f := by
    ext
    change LG.mul (LG.unit (LG.src g₂.1)) f.arrow = f.arrow
    rw [← f.tgt_arrow_eq, LG.mul_unit_left]
  assoc f k l := by
    ext
    have hkf : LG.src k.arrow = LG.tgt f.arrow := k.src_arrow.trans f.tgt_arrow_eq.symm
    have hlk : LG.src l.arrow = LG.tgt k.arrow := l.src_arrow.trans k.tgt_arrow_eq.symm
    exact (LG.mul_assoc hlk hkf).symm
  inv {g₁ g₂} f :=
    { arrow := LG.inv f.arrow
      src_arrow := (LG.src_inv f.arrow).trans f.tgt_arrow_eq
      conj_eq := by
        apply Subtype.ext
        have hc := congrArg Subtype.val f.conj_eq
        change LG.mul (LG.mul f.arrow g₁.1) (LG.inv f.arrow) = g₂.1 at hc
        change LG.mul (LG.mul (LG.inv f.arrow) g₂.1) (LG.inv (LG.inv f.arrow)) = g₁.1
        rw [← hc, LG.inv_inv]
        have h1 : LG.src f.arrow = LG.tgt g₁.1 := f.src_arrow.trans g₁.2
        have h2 : LG.src (LG.mul f.arrow g₁.1) = LG.tgt (LG.inv f.arrow) := by
          rw [LG.src_mul h1, LG.tgt_inv, f.src_arrow]
        have h4 : LG.src (LG.inv f.arrow) = LG.tgt (LG.mul f.arrow g₁.1) := by
          rw [LG.src_inv, LG.tgt_mul h1]
        have h6 : LG.src g₁.1 = LG.tgt (LG.inv f.arrow) := by
          rw [LG.tgt_inv, f.src_arrow]
        calc
          LG.mul (LG.mul (LG.inv f.arrow) (LG.mul (LG.mul f.arrow g₁.1) (LG.inv f.arrow)))
              f.arrow
            = LG.mul (LG.mul (LG.mul (LG.inv f.arrow) (LG.mul f.arrow g₁.1))
                (LG.inv f.arrow)) f.arrow := by rw [← LG.mul_assoc h4 h2]
          _ = LG.mul (LG.mul (LG.mul (LG.mul (LG.inv f.arrow) f.arrow) g₁.1)
                (LG.inv f.arrow)) f.arrow := by
                rw [← LG.mul_assoc (LG.src_inv f.arrow) h1]
          _ = LG.mul (LG.mul g₁.1 (LG.inv f.arrow)) f.arrow := by
                rw [LG.mul_inv_left, f.src_arrow, g₁.2, LG.mul_unit_left]
          _ = LG.mul g₁.1 (LG.mul (LG.inv f.arrow) f.arrow) :=
                LG.mul_assoc h6 (LG.src_inv f.arrow)
          _ = g₁.1 := by rw [LG.mul_inv_left, f.src_arrow, LG.mul_unit_right] }
  inv_comp {g₁ g₂} f := by
    ext
    change LG.mul f.arrow (LG.inv f.arrow) = LG.unit (LG.src g₂.1)
    rw [LG.mul_inv_right, f.tgt_arrow_eq]
  comp_inv {g₁ g₂} f := by
    ext
    change LG.mul (LG.inv f.arrow) f.arrow = LG.unit (LG.src g₁.1)
    rw [LG.mul_inv_left, f.src_arrow]

/-- Conjugacy equivalence relation on `InertiaObj LG`. -/
def inertiaOrbitSetoid (LG : LieGroupoid IM IG M G) : Setoid (InertiaObj LG) where
  r g₁ g₂ := Nonempty (InertiaHom LG g₁ g₂)
  iseqv :=
    { refl := fun g ↦ ⟨(instGroupoidInertiaObj LG).id g⟩
      symm := fun ⟨f⟩ ↦ ⟨(instGroupoidInertiaObj LG).inv f⟩
      trans := fun ⟨f⟩ ⟨k⟩ ↦ ⟨(instGroupoidInertiaObj LG).comp f k⟩ }

/-- Coarse inertia space $|\Lambda\mathcal{G}|$ (indexing conjugacy classes / twisted sectors). -/
abbrev TwistedSector (LG : LieGroupoid IM IG M G) : Type z :=
  Quotient (inertiaOrbitSetoid LG)

/-- Embedding of the coarse space into `TwistedSector` as the untwisted sector $[1_x]$. -/
def untwistedSector (PG : ProperEtaleOrbifoldGroupoid IM IG M G) :
    PG.CoarseSpace → TwistedSector PG.toLieGroupoid :=
  Quotient.lift
    (fun x ↦ Quotient.mk (inertiaOrbitSetoid PG.toLieGroupoid)
      ⟨PG.unit x, (PG.src_unit x).trans (PG.tgt_unit x).symm⟩)
    fun x y ⟨g, hgs, hgt⟩ ↦ Quotient.sound ⟨{
      arrow := g
      src_arrow := hgs.trans (PG.src_unit x).symm
      conj_eq := by
        apply Subtype.ext
        change PG.mul (PG.mul g (PG.unit x)) (PG.inv g) = PG.unit y
        rw [← hgs, PG.mul_unit_right, PG.mul_inv_right, hgt] }⟩

/-- Inversion involution $I \colon |\Lambda\mathcal{G}| \xrightarrow{\sim} |\Lambda\mathcal{G}|$
sending $[g] \mapsto [g^{-1}]$. -/
def sectorInvolution (LG : LieGroupoid IM IG M G) : TwistedSector LG ≃ TwistedSector LG :=
  let invObj : InertiaObj LG → InertiaObj LG := fun g ↦
    ⟨LG.inv g.1, (LG.src_inv g.1).trans (g.2.symm.trans (LG.tgt_inv g.1).symm)⟩
  have hhom : ∀ {g₁ g₂ : InertiaObj LG}, InertiaHom LG g₁ g₂ →
      Nonempty (InertiaHom LG (invObj g₁) (invObj g₂)) := fun {g₁ g₂} f ↦ by
    refine ⟨{
      arrow := f.arrow
      src_arrow := f.src_arrow.trans (g₁.2.trans (LG.src_inv g₁.1).symm)
      conj_eq := ?_ }⟩
    apply Subtype.ext
    have hc := congrArg Subtype.val f.conj_eq
    change LG.mul (LG.mul f.arrow g₁.1) (LG.inv f.arrow) = g₂.1 at hc
    change LG.mul (LG.mul f.arrow (LG.inv g₁.1)) (LG.inv f.arrow) = LG.inv g₂.1
    rw [← hc]
    have h1 : LG.src f.arrow = LG.tgt g₁.1 := f.src_arrow.trans g₁.2
    have h2 : LG.src (LG.mul f.arrow g₁.1) = LG.tgt (LG.inv f.arrow) := by
      rw [LG.src_mul h1, LG.tgt_inv, f.src_arrow]
    have ha1 : LG.src f.arrow = LG.tgt (LG.inv g₁.1) := by
      rw [LG.tgt_inv, f.src_arrow]
    have ha2 : LG.src (LG.inv g₁.1) = LG.tgt (LG.inv f.arrow) := by
      rw [LG.src_inv, LG.tgt_inv, h1.symm]
    rw [LG.inv_mul h2, LG.inv_inv, LG.inv_mul h1, LG.mul_assoc ha1 ha2]
  have hinv : ∀ g : InertiaObj LG, Nonempty (InertiaHom LG (invObj (invObj g)) g) := fun g ↦ by
    refine ⟨{
      arrow := LG.unit (LG.src g.1)
      src_arrow := by
        change LG.src (LG.unit (LG.src g.1)) = LG.src (LG.inv (LG.inv g.1))
        rw [LG.src_unit, LG.inv_inv]
      conj_eq := ?_ }⟩
    apply Subtype.ext
    change LG.mul (LG.mul (LG.unit (LG.src g.1)) (LG.inv (LG.inv g.1)))
        (LG.inv (LG.unit (LG.src g.1))) = g.1
    have hunit : LG.unit (LG.src g.1) = LG.unit (LG.tgt g.1) := congrArg LG.unit g.2
    rw [LG.inv_inv, LG.inv_unit, hunit, LG.mul_unit_left, ← hunit, LG.mul_unit_right]
  { toFun := Quotient.lift (fun g ↦ Quotient.mk (inertiaOrbitSetoid LG) (invObj g))
      fun _ _ ⟨f⟩ ↦ Quotient.sound (hhom f)
    invFun := Quotient.lift (fun g ↦ Quotient.mk (inertiaOrbitSetoid LG) (invObj g))
      fun _ _ ⟨f⟩ ↦ Quotient.sound (hhom f)
    left_inv := Quotient.ind fun g ↦ Quotient.sound (hinv g)
    right_inv := Quotient.ind fun g ↦ Quotient.sound (hinv g) }

/-- `sectorInvolution` is a strict involution on `TwistedSector LG`. -/
@[simp]
theorem sectorInvolution_involutive (LG : LieGroupoid IM IG M G) :
    Function.Involutive (sectorInvolution LG) :=
  (sectorInvolution LG).left_inv

/-- `sectorInvolution` fixes the untwisted sector point-for-point. -/
@[simp]
theorem sectorInvolution_untwisted (PG : ProperEtaleOrbifoldGroupoid IM IG M G)
    (q : PG.CoarseSpace) :
    sectorInvolution PG.toLieGroupoid (untwistedSector PG q) = untwistedSector PG q := by
  refine Quotient.inductionOn q fun x ↦ ?_
  apply Quotient.sound
  refine ⟨{
    arrow := PG.unit x
    src_arrow := by
      change PG.src (PG.unit x) = PG.src (PG.inv (PG.unit x))
      rw [PG.inv_unit]
    conj_eq := by
      apply Subtype.ext
      change PG.mul (PG.mul (PG.unit x) (PG.inv (PG.unit x))) (PG.inv (PG.unit x)) = PG.unit x
      have hu : PG.mul (PG.unit x) (PG.unit x) = PG.unit x := by
        simpa using PG.mul_unit_right (PG.unit x)
      rw [PG.inv_unit, hu, hu] }⟩

/-- Objects of the $k$-multisector space $\mathcal{G}_k$: $k$-tuples of loops $(g_0, \dots,
g_{k-1})$ in $G$ sharing a common basepoint in $M$. -/
abbrev Multisector (LG : LieGroupoid IM IG M G) (k : ℕ) : Type (max w z) :=
  {p : M × (Fin k → G) // ∀ i : Fin k, LG.src (p.2 i) = p.1 ∧ LG.tgt (p.2 i) = p.1}

/-- Evaluation map $e_i \colon \mathcal{G}_k \to \Lambda\mathcal{G}$ selecting the $i$-th loop. -/
def multisectorEval (LG : LieGroupoid IM IG M G) {k : ℕ} (i : Fin k)
    (m : Multisector LG k) : InertiaObj LG :=
  ⟨m.1.2 i, (m.2 i).1.trans (m.2 i).2.symm⟩

/-- The $1$-multisector space $\mathcal{G}_1$ is canonically equivalent to `InertiaObj LG`. -/
def multisectorOneEquiv (LG : LieGroupoid IM IG M G) :
    Multisector LG 1 ≃ InertiaObj LG where
  toFun m := multisectorEval LG 0 m
  invFun g := ⟨(LG.src g.1, fun _ ↦ g.1), fun _ ↦ ⟨rfl, g.2.symm⟩⟩
  left_inv m := by
    rcases m with ⟨⟨x, f⟩, hf⟩
    apply Subtype.ext
    refine Prod.ext (hf 0).1 ?_
    funext i
    change f 0 = f i
    rw [Fin.eq_zero i]
  right_inv g := Subtype.ext rfl

section MoritaEquiv

variable {EM₁ HM₁ : Type u₁} [NormedAddCommGroup EM₁] [NormedSpace ℝ EM₁]
  [TopologicalSpace HM₁] {IM₁ : ModelWithCorners ℝ EM₁ HM₁}
  {EG₁ HG₁ : Type v₁} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  [TopologicalSpace HG₁] {IG₁ : ModelWithCorners ℝ EG₁ HG₁}
  {M₁ : Type w₁} [TopologicalSpace M₁] [ChartedSpace HM₁ M₁] [IsManifold IM₁ ∞ M₁]
  {G₁ : Type z₁} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [IsManifold IG₁ ∞ G₁]
  {EM₂ HM₂ : Type u₂} [NormedAddCommGroup EM₂] [NormedSpace ℝ EM₂]
  [TopologicalSpace HM₂] {IM₂ : ModelWithCorners ℝ EM₂ HM₂}
  {EG₂ HG₂ : Type v₂} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂]
  [TopologicalSpace HG₂] {IG₂ : ModelWithCorners ℝ EG₂ HG₂}
  {M₂ : Type w₂} [TopologicalSpace M₂] [ChartedSpace HM₂ M₂] [IsManifold IM₂ ∞ M₂]
  {G₂ : Type z₂} [TopologicalSpace G₂] [ChartedSpace HG₂ G₂] [IsManifold IG₂ ∞ G₂]

/-- A **smooth Morita equivalence** (fully faithful and essentially surjective smooth morphism)
between Lie groupoids $\mathcal{G}_1$ and $\mathcal{G}_2$. -/
structure GroupoidMoritaEquiv (LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁)
    (LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂) extends LG₁.Morphism LG₂ where
  /-- Essential surjectivity on objects up to arrows in `G₂`. -/
  essSurj : ∀ y : M₂, ∃ (x : M₁) (k : G₂), LG₂.src k = toMorphism.mapObj x ∧ LG₂.tgt k = y
  /-- Fullness on hom-sets: every arrow in `G₂` between images lifts to `G₁`. -/
  fullHom : ∀ {x y : M₁} (k : G₂), LG₂.src k = toMorphism.mapObj x →
    LG₂.tgt k = toMorphism.mapObj y →
    ∃ g : G₁, LG₁.src g = x ∧ LG₁.tgt g = y ∧ toMorphism.mapHom g = k
  /-- Faithfulness on hom-sets: arrows with matching endpoints and image in `G₂` coincide. -/
  faithfulHom : ∀ {g₁ g₂ : G₁}, LG₁.src g₁ = LG₁.src g₂ → LG₁.tgt g₁ = LG₁.tgt g₂ →
    toMorphism.mapHom g₁ = toMorphism.mapHom g₂ → g₁ = g₂

namespace GroupoidMoritaEquiv

/-- **Morita invariance of the coarse space**: a Morita equivalence between proper étale orbifold
groupoids induces a canonical bijection between their coarse orbit spaces. -/
def coarseSpaceEquiv {PG₁ : ProperEtaleOrbifoldGroupoid IM₁ IG₁ M₁ G₁}
    {PG₂ : ProperEtaleOrbifoldGroupoid IM₂ IG₂ M₂ G₂}
    (E : GroupoidMoritaEquiv PG₁.toLieGroupoid PG₂.toLieGroupoid) :
    PG₁.CoarseSpace ≃ PG₂.CoarseSpace := by
  let f : PG₁.CoarseSpace → PG₂.CoarseSpace :=
    Quotient.lift (fun x ↦ PG₂.coarseQuotientMap (E.mapObj x))
      fun x y ⟨g, hgs, hgt⟩ ↦ Quotient.sound
        ⟨E.mapHom g, by rw [E.map_src, hgs], by rw [E.map_tgt, hgt]⟩
  have hf_inj : Function.Injective f := by
    refine Quotient.ind₂ fun x y hxy ↦ ?_
    obtain ⟨k, hks, hkt⟩ := Quotient.exact hxy
    obtain ⟨g, hgs, hgt, _⟩ := E.fullHom k hks hkt
    exact Quotient.sound ⟨g, hgs, hgt⟩
  have hf_surj : Function.Surjective f := by
    refine Quotient.ind fun y ↦ ?_
    obtain ⟨x, k, hks, hkt⟩ := E.essSurj y
    refine ⟨PG₁.coarseQuotientMap x, ?_⟩
    exact Quotient.sound ⟨k, hks, hkt⟩
  exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

/-- **Morita invariance of vertex stabilizer groups**: a Morita equivalence induces a group
isomorphism $G_{1, x} \simeq^* G_{2, F(x)}$ at every object $x \in M_1$. -/
def isotropyMulEquiv {LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁}
    {LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂}
    (E : GroupoidMoritaEquiv LG₁ LG₂) (x : M₁) :
    LG₁.isotropyGroup x ≃* LG₂.isotropyGroup (E.mapObj x) := by
  let toF : LG₁.isotropyGroup x →* LG₂.isotropyGroup (E.mapObj x) :=
    { toFun := fun g ↦ ⟨E.mapHom g.1,
        by rw [E.map_src, g.2.1], by rw [E.map_tgt, g.2.2]⟩
      map_one' := Subtype.ext (E.map_unit x)
      map_mul' := fun a b ↦ Subtype.ext (E.map_mul (a.2.1.trans b.2.2.symm)) }
  have hbij : Function.Bijective toF := by
    refine ⟨fun a b hab ↦ Subtype.ext (E.faithfulHom (a.2.1.trans b.2.1.symm)
        (a.2.2.trans b.2.2.symm) (congrArg Subtype.val hab)),
      fun k ↦ ?_⟩
    obtain ⟨g, hgs, hgt, hgk⟩ := E.fullHom k.1 k.2.1 k.2.2
    exact ⟨⟨g, hgs, hgt⟩, Subtype.ext hgk⟩
  exact MulEquiv.ofBijective toF hbij

/-- **Morita invariance of twisted sectors**: a Morita equivalence induces a canonical bijection
$|\Lambda\mathcal{G}_1| \simeq |\Lambda\mathcal{G}_2|$ commuting with sector inversion. -/
def twistedSectorEquiv {LG₁ : LieGroupoid IM₁ IG₁ M₁ G₁}
    {LG₂ : LieGroupoid IM₂ IG₂ M₂ G₂}
    (E : GroupoidMoritaEquiv LG₁ LG₂) :
    TwistedSector LG₁ ≃ TwistedSector LG₂ := by
  let φ : TwistedSector LG₁ → TwistedSector LG₂ :=
    Quotient.lift
      (fun g ↦ Quotient.mk (inertiaOrbitSetoid LG₂)
        ⟨E.mapHom g.1, by rw [E.map_src, E.map_tgt, g.2]⟩)
      fun g₁ g₂ ⟨f⟩ ↦ Quotient.sound ⟨{
        arrow := E.mapHom f.arrow
        src_arrow := by rw [E.map_src, E.map_src, f.src_arrow]
        conj_eq := by
          apply Subtype.ext
          have hc := congrArg Subtype.val f.conj_eq
          change LG₁.mul (LG₁.mul f.arrow g₁.1) (LG₁.inv f.arrow) = g₂.1 at hc
          have h1 : LG₁.src f.arrow = LG₁.tgt g₁.1 := f.src_arrow.trans g₁.2
          have h2 : LG₁.src (LG₁.mul f.arrow g₁.1) = LG₁.tgt (LG₁.inv f.arrow) := by
            rw [LG₁.src_mul h1, LG₁.tgt_inv, f.src_arrow]
          change LG₂.mul (LG₂.mul (E.mapHom f.arrow) (E.mapHom g₁.1))
              (LG₂.inv (E.mapHom f.arrow)) = E.mapHom g₂.1
          rw [← hc, E.map_mul h2, E.map_mul h1, E.map_inv] }⟩
  have hφ_inj : Function.Injective φ := by
    refine Quotient.ind₂ fun g₁ g₂ hg ↦ ?_
    obtain ⟨f⟩ := Quotient.exact hg
    have hs1 : LG₂.src f.arrow = E.mapObj (LG₁.src g₁.1) := f.src_arrow.trans (E.map_src g₁.1)
    have ht1 : LG₂.tgt f.arrow = E.mapObj (LG₁.src g₂.1) := f.tgt_arrow_eq.trans (E.map_src g₂.1)
    obtain ⟨a, has, hat, ha_eq⟩ := E.fullHom f.arrow hs1 ht1
    refine Quotient.sound ⟨{
      arrow := a
      src_arrow := has
      conj_eq := by
        apply Subtype.ext
        have h1 : LG₁.src a = LG₁.tgt g₁.1 := has.trans g₁.2
        have h2 : LG₁.src (LG₁.mul a g₁.1) = LG₁.tgt (LG₁.inv a) := by
          rw [LG₁.src_mul h1, LG₁.tgt_inv, has]
        refine E.faithfulHom ?_ ?_ ?_
        · change LG₁.src (LG₁.mul (LG₁.mul a g₁.1) (LG₁.inv a)) = LG₁.src g₂.1
          rw [LG₁.src_mul h2, LG₁.src_inv, hat]
        · change LG₁.tgt (LG₁.mul (LG₁.mul a g₁.1) (LG₁.inv a)) = LG₁.tgt g₂.1
          rw [LG₁.tgt_mul h2, LG₁.tgt_mul h1, hat, g₂.2]
        · change E.mapHom (LG₁.mul (LG₁.mul a g₁.1) (LG₁.inv a)) = E.mapHom g₂.1
          rw [E.map_mul h2, E.map_mul h1, E.map_inv, ha_eq]
          exact congrArg Subtype.val f.conj_eq }⟩
  have hφ_surj : Function.Surjective φ := by
    refine Quotient.ind fun γ ↦ ?_
    obtain ⟨x, k, hks, hkt⟩ := E.essSurj (LG₂.src γ.1)
    have hk_inv : LG₂.src (LG₂.inv k) = LG₂.src γ.1 := (LG₂.src_inv k).trans hkt
    let γ₀ : InertiaObj LG₂ := conjLoop LG₂ γ hk_inv
    have hγ₀_src : LG₂.src γ₀.1 = E.mapObj x := by
      rw [src_conjLoop, LG₂.tgt_inv, hks]
    have hγ₀_tgt : LG₂.tgt γ₀.1 = E.mapObj x := γ₀.2.symm.trans hγ₀_src
    obtain ⟨g₀, hg₀s, hg₀t, hg₀_eq⟩ := E.fullHom γ₀.1 hγ₀_src hγ₀_tgt
    let g₀_in : InertiaObj LG₁ := ⟨g₀, hg₀s.trans hg₀t.symm⟩
    refine ⟨Quotient.mk (inertiaOrbitSetoid LG₁) g₀_in, ?_⟩
    apply Quotient.sound
    have hk_src : LG₂.src k = LG₂.src (E.mapHom g₀) :=
      hks.trans ((congrArg E.mapObj hg₀s.symm).trans (E.map_src g₀).symm)
    refine ⟨{
      arrow := k
      src_arrow := hk_src
      conj_eq := ?_ }⟩
    apply Subtype.ext
    change LG₂.mul (LG₂.mul k (E.mapHom g₀)) (LG₂.inv k) = γ.1
    rw [hg₀_eq]
    have hmul := conjLoop_mul LG₂ γ hk_inv (hks.trans (hks.symm.trans (LG₂.tgt_inv k).symm))
    have hval := congrArg Subtype.val hmul
    change LG₂.mul (LG₂.mul k γ₀.1) (LG₂.inv k) =
      LG₂.mul (LG₂.mul (LG₂.mul k (LG₂.inv k)) γ.1) (LG₂.inv (LG₂.mul k (LG₂.inv k))) at hval
    rw [hval, LG₂.mul_inv_right, hkt]
    exact congrArg Subtype.val (conjLoop_unit LG₂ γ)
  exact Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

end GroupoidMoritaEquiv

end MoritaEquiv

end InertiaAndMorita

/-! ### 3. Fermionic Rational Age Grading and Complementary Involution Law -/

section AgeGrading

/-- **Fermionic rational age shift** $\iota(g) = \sum_{j=0}^{d-1} \frac{r_j \bmod m}{m} \in
\mathbb{Q}_{\ge 0}$ for a finite-order unitary/complex tangent action of order dividing $m$ with
eigenvalue exponents $r \colon \mathrm{Fin}\,d \to \mathbb{N}$ ($e^{2\pi i r_j / m}$). -/
def orbifoldAgeShift (m : ℕ) {d : ℕ} (r : Fin d → ℕ) : ℚ :=
  ∑ j : Fin d, ((r j % m : ℕ) : ℚ) / (m : ℚ)

/-- Definitional unfolding of `orbifoldAgeShift`. -/
theorem orbifoldAgeShift_def (m : ℕ) {d : ℕ} (r : Fin d → ℕ) :
    orbifoldAgeShift m r = ∑ j : Fin d, ((r j % m : ℕ) : ℚ) / (m : ℚ) :=
  rfl

/-- Inverse exponent weights $(m - (r_j \bmod m)) \bmod m$ representing the eigenvalues of
$g^{-1}$. -/
def invEigenWeights (m : ℕ) {d : ℕ} (r : Fin d → ℕ) (j : Fin d) : ℕ :=
  (m - r j % m) % m

/-- Complex dimension $\dim_{\mathbb{C}} \mathrm{Fix}(g)$ of the fixed subspace $\{j \mid r_j
\equiv 0 \pmod m\}$. -/
def fixedSubspaceDim (m : ℕ) {d : ℕ} (r : Fin d → ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin d ↦ r j % m = 0).card

/-- Complex codimension $\mathrm{codim}_{\mathbb{C}}(\mathrm{Fix}(g), \mathbb{C}^d) = d -
\dim_{\mathbb{C}} \mathrm{Fix}(g)$. -/
def fixedSubspaceCodim (m : ℕ) {d : ℕ} (r : Fin d → ℕ) : ℕ :=
  d - fixedSubspaceDim m r

/-- The rational age shift $\iota(g)$ is always non-negative. -/
theorem orbifoldAgeShift_nonneg (m : ℕ) {d : ℕ} (r : Fin d → ℕ) :
    0 ≤ orbifoldAgeShift m r :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For $m > 0$, the age shift vanishes if and only if every exponent weight is divisible by $m$
(trivial tangent action). -/
theorem orbifoldAgeShift_zero_iff {m : ℕ} (hm : 0 < m) {d : ℕ} (r : Fin d → ℕ) :
    orbifoldAgeShift m r = 0 ↔ ∀ j : Fin d, r j % m = 0 := by
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  rw [orbifoldAgeShift_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)]
  refine forall_congr' fun j ↦ ?_
  simp [div_eq_zero_iff, hmQ.ne']

/-- Upper bound $\iota(g) < d$ on any positive-dimensional complex space ($d > 0, m > 0$). -/
theorem orbifoldAgeShift_lt_dim {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (r : Fin d → ℕ) :
    orbifoldAgeShift m r < (d : ℚ) := by
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hterm : ∀ j : Fin d, ((r j % m : ℕ) : ℚ) / (m : ℚ) < 1 := fun j ↦ by
    rw [div_lt_one hmQ]
    exact Nat.cast_lt.mpr (Nat.mod_lt (r j) hm)
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    exact Finset.univ_nonempty
  calc
    orbifoldAgeShift m r = ∑ j : Fin d, ((r j % m : ℕ) : ℚ) / (m : ℚ) := rfl
    _ < ∑ _j : Fin d, (1 : ℚ) := Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hterm j
    _ = (d : ℚ) := by simp

/-- Well-definedness under order multiples: replacing $(m, r)$ by $(k m, k r)$ for $k > 0$ leaves
`orbifoldAgeShift` unchanged. -/
theorem orbifoldAgeShift_mul_scale {m k : ℕ} (hk : 0 < k) {d : ℕ} (r : Fin d → ℕ) :
    orbifoldAgeShift (k * m) (fun j ↦ k * r j) = orbifoldAgeShift m r := by
  simp only [orbifoldAgeShift_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.mul_mod_mul_left, Nat.cast_mul, Nat.cast_mul]
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact mul_div_mul_left _ _ hk0

/-- Conjugation and eigenbasis-permutation invariance of `orbifoldAgeShift`. -/
theorem orbifoldAgeShift_comp_equiv (m : ℕ) {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (r : Fin d₂ → ℕ) :
    orbifoldAgeShift m (r ∘ e) = orbifoldAgeShift m r :=
  Fintype.sum_equiv e (fun j ↦ ((r (e j) % m : ℕ) : ℚ) / (m : ℚ))
    (fun j ↦ ((r j % m : ℕ) : ℚ) / (m : ℚ)) fun _ ↦ rfl

/-- `invEigenWeights` reproduces the reciprocal complex root of unity
$e^{2\pi i r_j^{-1} / m} = (e^{2\pi i r_j / m})^{-1}$. -/
theorem exp_invEigenWeights_eq_inv {m : ℕ} (hm : 0 < m) {d : ℕ} (r : Fin d → ℕ) (j : Fin d) :
    Complex.exp (2 * Real.pi * Complex.I * ((invEigenWeights m r j : ℕ) : ℂ) / (m : ℂ)) =
      (Complex.exp (2 * Real.pi * Complex.I * ((r j : ℕ) : ℂ) / (m : ℂ)))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← Complex.exp_add]
  have hsum_dvd : m ∣ invEigenWeights m r j + r j := by
    by_cases h0 : r j % m = 0
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
      have hinv0 : invEigenWeights m r j = 0 := by simp [invEigenWeights, h0]
      rw [hinv0, zero_add, hq]
      exact dvd_mul_right m q
    · have hlt : r j % m < m := Nat.mod_lt (r j) hm
      have hinv : invEigenWeights m r j = m - r j % m := by
        dsimp [invEigenWeights]
        exact Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero h0))
      refine ⟨r j / m + 1, ?_⟩
      calc
        invEigenWeights m r j + r j
          = (m - r j % m) + (m * (r j / m) + r j % m) := by
              rw [hinv, Nat.div_add_mod (r j) m]
        _ = m * (r j / m) + m := by
              have hle := hlt.le
              omega
        _ = m * (r j / m + 1) := by ring
  obtain ⟨k, hk⟩ := hsum_dvd
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hexp_arg : 2 * Real.pi * Complex.I * ((invEigenWeights m r j : ℕ) : ℂ) / (m : ℂ) +
      2 * Real.pi * Complex.I * ((r j : ℕ) : ℂ) / (m : ℂ) =
      (k : ℕ) * (2 * Real.pi * Complex.I) := by
    have hkC : ((invEigenWeights m r j : ℕ) : ℂ) + ((r j : ℕ) : ℂ) = (m : ℂ) * (k : ℂ) := by
      exact_mod_cast hk
    calc
      2 * Real.pi * Complex.I * ((invEigenWeights m r j : ℕ) : ℂ) / (m : ℂ) +
          2 * Real.pi * Complex.I * ((r j : ℕ) : ℂ) / (m : ℂ)
        = 2 * Real.pi * Complex.I *
            (((invEigenWeights m r j : ℕ) + (r j : ℕ)) : ℂ) / (m : ℂ) := by ring
      _ = 2 * Real.pi * Complex.I * ((m : ℂ) * (k : ℂ)) / (m : ℂ) := by rw [hkC]
      _ = (k : ℕ) * (2 * Real.pi * Complex.I) := by field_simp [hm0]
  rw [hexp_arg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- The determinant $\prod_{j=0}^{d-1} e^{2\pi i r_j / m}$ equals $1$ (i.e. $g \in
\mathrm{SL}(d, \mathbb{C})$) if and only if $m \mid \sum_{j=0}^{d-1} (r_j \bmod m)$. -/
theorem prod_exp_eigenWeights_eq_one_iff {m : ℕ} (hm : 0 < m) {d : ℕ} (r : Fin d → ℕ) :
    (∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I * ((r j % m : ℕ) : ℂ) / (m : ℂ))) = 1 ↔
      m ∣ ∑ j : Fin d, (r j % m) := by
  rw [← Complex.exp_sum]
  have hsum : (∑ j : Fin d, 2 * Real.pi * Complex.I * ((r j % m : ℕ) : ℂ) / (m : ℂ)) =
      2 * Real.pi * Complex.I * (((∑ j : Fin d, (r j % m)) : ℕ) : ℂ) / (m : ℂ) := by
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  rw [hsum]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hm.ne'

/-- **Complementary Age Involution Law and $\mathrm{SL}(d, \mathbb{C})$ Gorenstein Integrality**
(Adem–Leida–Ruan 2007): for every $m > 0$ and weight tuple $r \colon \mathrm{Fin}\,d \to
\mathbb{N}$:
1. $\iota(g) + \iota(g^{-1}) = \mathrm{codim}_{\mathbb{C}}(\mathrm{Fix}(g), \mathbb{C}^d) = d -
   \dim_{\mathbb{C}} \mathrm{Fix}(g)$;
2. $\iota(g) \in \mathbb{N}$ (equivalently $\iota(g) \in \mathbb{Z}$) if and only if
   $m \mid \sum_{j=0}^{d-1} (r_j \bmod m)$ (i.e. $\det_{\mathbb{C}}(g) = 1$). -/
theorem orbifold_age_involution_sum {m : ℕ} (hm : 0 < m) {d : ℕ} (r : Fin d → ℕ) :
    (orbifoldAgeShift m r + orbifoldAgeShift m (invEigenWeights m r) =
      (fixedSubspaceCodim m r : ℚ)) ∧
    (fixedSubspaceCodim m r = d - fixedSubspaceDim m r) ∧
    ((∃ k : ℕ, orbifoldAgeShift m r = (k : ℚ)) ↔ m ∣ ∑ j : Fin d, (r j % m)) := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨?_, rfl, ?_⟩
  · simp only [orbifoldAgeShift_def, ← Finset.sum_add_distrib]
    have hterm : ∀ j : Fin d,
        ((r j % m : ℕ) : ℚ) / (m : ℚ) + ((invEigenWeights m r j % m : ℕ) : ℚ) / (m : ℚ) =
          if ¬ r j % m = 0 then (1 : ℚ) else 0 := fun j ↦ by
      by_cases h0 : r j % m = 0
      · simp [invEigenWeights, h0]
      · simp only [h0, not_false_eq_true, ↓reduceIte, invEigenWeights, Nat.mod_mod]
        have hlt : r j % m < m := Nat.mod_lt (r j) hm
        have hmod : (m - r j % m) % m = m - r j % m :=
          Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero h0))
        rw [hmod, ← add_div, ← Nat.cast_add, Nat.add_sub_of_le hlt.le, div_self hmQ]
    have hsum_eq : (∑ j : Fin d, (((r j % m : ℕ) : ℚ) / (m : ℚ) +
        ((invEigenWeights m r j % m : ℕ) : ℚ) / (m : ℚ))) =
        ∑ j : Fin d, (if ¬ r j % m = 0 then (1 : ℚ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hsum_eq, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun j : Fin d ↦ ¬ r j % m = 0).card =
        fixedSubspaceCodim m r := by
      simp only [fixedSubspaceCodim, fixedSubspaceDim]
      have hcompl := (Finset.univ : Finset (Fin d)).card_filter_add_card_filter_not
        (fun j : Fin d ↦ r j % m = 0)
      rw [Finset.card_univ, Fintype.card_fin] at hcompl
      omega
    rw [hcard]
  · have hsum_eq : orbifoldAgeShift m r = ((∑ j : Fin d, (r j % m) : ℕ) : ℚ) / (m : ℚ) := by
      rw [orbifoldAgeShift_def, Nat.cast_sum, Finset.sum_div]
    rw [hsum_eq]
    constructor
    · rintro ⟨k, hk⟩
      have hmul : ((∑ j : Fin d, (r j % m) : ℕ) : ℚ) = ((m * k : ℕ) : ℚ) := by
        rw [Nat.cast_mul, mul_comm]
        exact (div_eq_iff hmQ).mp hk
      exact ⟨k, by exact_mod_cast hmul⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hk, Nat.cast_mul, mul_div_cancel_left₀ _ hmQ]

end AgeGrading

/-! ### 4. Global Quotient Presentation of Effective Orbifolds via Orthonormal Frame Bundles -/

section FrameBundleQuotient

/-- An orthonormal frame of $\mathbb{R}^n$, bundling a linear isometric self-equivalence
$\mathbb{R}^n \simeq_{\ell i} \mathbb{R}^n$ with its operator-norm topology and orthogonal group
law $(F_1 * F_2)(v) = F_1(F_2(v))$. -/
@[ext]
structure OrthonormalFrame (n : ℕ) where
  /-- Underlying linear isometric equivalence of $\mathbb{R}^n$. -/
  equiv : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)

instance instGroupOrthonormalFrame (n : ℕ) : Group (OrthonormalFrame n) where
  mul F₁ F₂ := ⟨F₂.equiv.trans F₁.equiv⟩
  one := ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))⟩
  inv F := ⟨F.equiv.symm⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel F :=
    OrthonormalFrame.ext (LinearIsometryEquiv.ext fun x ↦ F.equiv.symm_apply_apply x)

instance instTopologicalSpaceOrthonormalFrame (n : ℕ) :
    TopologicalSpace (OrthonormalFrame n) :=
  TopologicalSpace.induced (fun F : OrthonormalFrame n ↦ F.equiv.toContinuousLinearMap)
    inferInstance

/-- Local orthonormal frame space $X_U \times \mathrm{O}(n)$ over an orbifold chart $C$ equipped
with an orthogonal isotropy action $\rho \colon G_U \to \mathrm{O}(n)$. -/
@[ext]
structure ChartFrameSpace {X : Type u} [TopologicalSpace X] {n : ℕ}
    (C : PaperLib.Geometry.OrbifoldChart.{u, v} X n)
    (_ρ : C.IsotropyGroup →* OrthonormalFrame n) where
  /-- Base point in the Euclidean chart domain $X_U$. -/
  pt : C.chartSet
  /-- Orthonormal frame at `pt`. -/
  frame : OrthonormalFrame n

instance instTopologicalSpaceChartFrameSpace {X : Type u} [TopologicalSpace X] {n : ℕ}
    (C : PaperLib.Geometry.OrbifoldChart.{u, v} X n) (ρ : C.IsotropyGroup →* OrthonormalFrame n) :
    TopologicalSpace (ChartFrameSpace C ρ) :=
  TopologicalSpace.induced (fun p : ChartFrameSpace C ρ ↦ (p.pt, p.frame)) inferInstance

instance instMulActionIsotropyChartFrameSpace {X : Type u} [TopologicalSpace X] {n : ℕ}
    (C : PaperLib.Geometry.OrbifoldChart.{u, v} X n) (ρ : C.IsotropyGroup →* OrthonormalFrame n) :
    MulAction C.IsotropyGroup (ChartFrameSpace C ρ) where
  smul g p := ⟨g • p.pt, ρ g * p.frame⟩
  one_smul p := ChartFrameSpace.ext (one_smul _ p.pt) (by
    change ρ 1 * p.frame = p.frame
    rw [map_one, one_mul])
  mul_smul g h p := ChartFrameSpace.ext (mul_smul g h p.pt) (by
    change ρ (g * h) * p.frame = ρ g * (ρ h * p.frame)
    rw [map_mul, mul_assoc])

instance instMulActionOrthogonalChartFrameSpace {X : Type u} [TopologicalSpace X] {n : ℕ}
    (C : PaperLib.Geometry.OrbifoldChart.{u, v} X n) (ρ : C.IsotropyGroup →* OrthonormalFrame n) :
    MulAction (OrthonormalFrame n)ᵐᵒᵖ (ChartFrameSpace C ρ) where
  smul k p := ⟨p.pt, p.frame * MulOpposite.unop k⟩
  one_smul p := ChartFrameSpace.ext rfl (mul_one p.frame)
  mul_smul k₁ k₂ p :=
    ChartFrameSpace.ext rfl (mul_assoc p.frame (MulOpposite.unop k₂) (MulOpposite.unop k₁)).symm

/-- Local orthonormal frame bundle quotient $\mathrm{Fr}_{\mathrm{O}}(U) = (X_U \times
\mathrm{O}(n)) / G_U$. -/
abbrev ChartFrameBundle {X : Type u} [TopologicalSpace X] {n : ℕ}
    (C : PaperLib.Geometry.OrbifoldChart.{u, v} X n)
    (ρ : C.IsotropyGroup →* OrthonormalFrame n) : Type :=
  Quotient (MulAction.orbitRel C.IsotropyGroup (ChartFrameSpace C ρ))

instance instMulActionOrthogonalChartFrameBundle {X : Type u} [TopologicalSpace X] {n : ℕ}
    (C : PaperLib.Geometry.OrbifoldChart.{u, v} X n) (ρ : C.IsotropyGroup →* OrthonormalFrame n) :
    MulAction (OrthonormalFrame n)ᵐᵒᵖ (ChartFrameBundle C ρ) where
  smul k := Quotient.lift (fun p ↦ Quotient.mk'' (k • p)) fun a b ⟨g, hg⟩ ↦ by
    rw [← hg]
    refine Quotient.sound ⟨g, ChartFrameSpace.ext rfl ?_⟩
    change ρ g * (b.frame * MulOpposite.unop k) = (ρ g * b.frame) * MulOpposite.unop k
    rw [mul_assoc]
  one_smul := Quotient.ind fun p ↦ congrArg Quotient.mk'' (one_smul _ p)
  mul_smul k₁ k₂ := Quotient.ind fun p ↦ congrArg Quotient.mk'' (mul_smul k₁ k₂ p)

/-- **Global/Chart Quotient Presentation of Effective Orbifolds via Orthonormal Frame Bundles**
(Adem–Leida–Ruan 2007): for any `n`-dimensional orbifold chart `C` whose finite isotropy group
`G_U` acts faithfully on `X_U` via orthogonal transformations `ρ : G_U →* O(n)`:
1. The diagonal `G_U`-action on `X_U × O(n)` is **strictly free** (`g • p = p → g = 1`);
2. Every `O(n)`-stabilizer on `Fr_O(U) = (X_U × O(n)) / G_U` is **finite** (almost-free
   `O(n)`-action, embedding into the finite group `G_U`);
3. The `O(n)`-orbit space `Fr_O(U) / O(n)` is canonically homeomorphic (`≃ₜ`) to the orbifold
   chart target neighborhood `C.targetSet ⊆ X`. -/
theorem effective_orbifold_frame_quotient {X : Type u} [TopologicalSpace X] {n : ℕ}
    (C : PaperLib.Geometry.OrbifoldChart.{u, v} X n)
    [FaithfulSMul C.IsotropyGroup C.chartSet]
    (ρ : C.IsotropyGroup →* OrthonormalFrame n)
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = (ρ g).equiv x.1) :
    (∀ (g : C.IsotropyGroup) (p : ChartFrameSpace C ρ), g • p = p → g = 1) ∧
    (∀ q : ChartFrameBundle C ρ,
      Finite (MulAction.stabilizer (OrthonormalFrame n)ᵐᵒᵖ q)) ∧
    Nonempty (Quotient (MulAction.orbitRel (OrthonormalFrame n)ᵐᵒᵖ (ChartFrameBundle C ρ)) ≃ₜ
      C.targetSet) := by
  classical
  have hfree : ∀ (g : C.IsotropyGroup) (p : ChartFrameSpace C ρ), g • p = p → g = 1 := by
    intro g p hp
    have hF : ρ g * p.frame = p.frame := by
      have hframe := congrArg ChartFrameSpace.frame hp
      exact hframe
    have hρ1 : ρ g = 1 := mul_right_cancel (hF.trans (one_mul p.frame).symm)
    have hsmul : ∀ y : C.chartSet, g • y = (1 : C.IsotropyGroup) • y := fun y ↦ by
      apply Subtype.ext
      rw [one_smul, hρ g y, hρ1]
      rfl
    exact eq_of_smul_eq_smul hsmul
  refine ⟨hfree, ?_, ?_⟩
  · refine Quotient.ind fun p ↦ ?_
    let q₀ : ChartFrameBundle C ρ := Quotient.mk'' p
    have hexists : ∀ k : MulAction.stabilizer (OrthonormalFrame n)ᵐᵒᵖ q₀,
        ∃ g : C.IsotropyGroup, g • p = k.1 • p := by
      intro k
      have hk : (Quotient.mk'' (k.1 • p) : ChartFrameBundle C ρ) = Quotient.mk'' p := k.2
      exact Quotient.exact hk
    choose φ hφ using hexists
    have hφ_inj : Function.Injective φ := by
      intro k₁ k₂ hk
      have heq : k₁.1 • p = k₂.1 • p := by
        rw [← hφ k₁, hk, hφ k₂]
      have hmul : p.frame * MulOpposite.unop k₁.1 = p.frame * MulOpposite.unop k₂.1 :=
        congrArg ChartFrameSpace.frame heq
      exact Subtype.ext (MulOpposite.unop_injective (mul_left_cancel hmul))
    exact Finite.of_injective φ hφ_inj
  · let toProd : ChartFrameSpace C ρ → C.chartSet × OrthonormalFrame n :=
      fun p ↦ (p.pt, p.frame)
    have htoProd : Continuous toProd := continuous_induced_dom
    have hpt_cont : Continuous (ChartFrameSpace.pt : ChartFrameSpace C ρ → C.chartSet) :=
      continuous_fst.comp htoProd
    have hπ₁_compat : ∀ a b : ChartFrameSpace C ρ,
        (MulAction.orbitRel C.IsotropyGroup (ChartFrameSpace C ρ)) a b →
          C.quotientMap a.pt = C.quotientMap b.pt := by
      rintro a b ⟨g, hg⟩
      have hx : g • b.pt = a.pt := congrArg ChartFrameSpace.pt hg
      rw [← hx]
      exact @Quotient.sound' _ (MulAction.orbitRel C.IsotropyGroup C.chartSet) (g • b.pt) b.pt
        ⟨g, rfl⟩
    let π₁ : ChartFrameBundle C ρ → Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet) :=
      Quotient.lift (fun p ↦ C.quotientMap p.pt) hπ₁_compat
    have hπ₁_cont : Continuous π₁ :=
      (C.quotientMap.continuous.comp hpt_cont).quotient_lift hπ₁_compat
    have hfwd_compat : ∀ u v : ChartFrameBundle C ρ,
        (MulAction.orbitRel (OrthonormalFrame n)ᵐᵒᵖ (ChartFrameBundle C ρ)) u v →
          π₁ u = π₁ v := by
      rintro u v ⟨k, hk⟩
      rw [← hk]
      exact Quotient.inductionOn v fun _ ↦ rfl
    let fwd : Quotient (MulAction.orbitRel (OrthonormalFrame n)ᵐᵒᵖ (ChartFrameBundle C ρ)) →
        Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet) :=
      Quotient.lift π₁ hfwd_compat
    have hfwd_cont : Continuous fwd := hπ₁_cont.quotient_lift hfwd_compat
    let mkSec : C.chartSet → ChartFrameSpace C ρ := fun x ↦ ⟨x, 1⟩
    have hmkSec_cont : Continuous mkSec :=
      continuous_induced_rng.mpr (continuous_id.prodMk continuous_const)
    let secRaw : C.chartSet →
        Quotient (MulAction.orbitRel (OrthonormalFrame n)ᵐᵒᵖ (ChartFrameBundle C ρ)) :=
      fun x ↦ Quotient.mk'' (Quotient.mk'' (mkSec x))
    have hsecRaw_cont : Continuous secRaw :=
      continuous_quotient_mk'.comp (continuous_quotient_mk'.comp hmkSec_cont)
    have hbwd_compat : ∀ x y : C.chartSet,
        (MulAction.orbitRel C.IsotropyGroup C.chartSet) x y → secRaw x = secRaw y := by
      rintro x y ⟨g, hg⟩
      dsimp only [secRaw, mkSec]
      rw [← hg]
      apply Quotient.sound
      refine ⟨MulOpposite.op (ρ g⁻¹), ?_⟩
      change (Quotient.mk'' (⟨y, 1 * ρ g⁻¹⟩ : ChartFrameSpace C ρ) : ChartFrameBundle C ρ) =
        Quotient.mk'' ⟨g • y, 1⟩
      apply Quotient.sound
      refine ⟨g⁻¹, ?_⟩
      apply ChartFrameSpace.ext
      · exact inv_smul_smul g y
      · change ρ g⁻¹ * 1 = 1 * ρ g⁻¹
        rw [mul_one, one_mul]
    let bwd : Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet) →
        Quotient (MulAction.orbitRel (OrthonormalFrame n)ᵐᵒᵖ (ChartFrameBundle C ρ)) :=
      Quotient.lift secRaw hbwd_compat
    have hbwd_cont : Continuous bwd := hsecRaw_cont.quotient_lift hbwd_compat
    have hleft : Function.LeftInverse bwd fwd := by
      refine Quotient.ind fun u ↦ Quotient.inductionOn u fun p ↦ ?_
      change (Quotient.mk'' (Quotient.mk'' (⟨p.pt, 1⟩ : ChartFrameSpace C ρ)) :
          Quotient (MulAction.orbitRel (OrthonormalFrame n)ᵐᵒᵖ (ChartFrameBundle C ρ))) =
        Quotient.mk'' (Quotient.mk'' p)
      apply Quotient.sound
      refine ⟨MulOpposite.op p.frame⁻¹, ?_⟩
      change (Quotient.mk'' (⟨p.pt, p.frame * p.frame⁻¹⟩ : ChartFrameSpace C ρ) :
          ChartFrameBundle C ρ) = Quotient.mk'' ⟨p.pt, 1⟩
      rw [mul_inv_cancel]
    have hright : Function.RightInverse bwd fwd :=
      Quotient.ind fun _ ↦ rfl
    let homeoOrb : Quotient (MulAction.orbitRel (OrthonormalFrame n)ᵐᵒᵖ (ChartFrameBundle C ρ)) ≃ₜ
        Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet) :=
      { toFun := fwd
        invFun := bwd
        left_inv := hleft
        right_inv := hright
        continuous_toFun := hfwd_cont
        continuous_invFun := hbwd_cont }
    exact ⟨homeoOrb.trans C.quotientHomeomorph⟩

end FrameBundleQuotient

/-! ### 5. Non-Degenerate Witnesses: Gorenstein $A_{m-1}$ Singularity vs. Non-Gorenstein Surface -/

section Witnesses

/-- Exponent weights $(k \bmod m,\; (m - (k \bmod m)) \bmod m)$ for the $\mathrm{SL}(2,
\mathbb{C})$ action $\mathrm{diag}(\zeta_m^k, \zeta_m^{-k})$ on $\mathbb{C}^2$ defining the
$A_{m-1}$ quotient singularity $[\mathbb{C}^2 / \mu_m]$. -/
def anSingularityWeights (m k : ℕ) : Fin 2 → ℕ :=
  ![k % m, (m - k % m) % m]

/-- **Gorenstein Age Witness on the $A_{m-1}$ Quotient Singularity $[\mathbb{C}^2 / \mu_m]$**
(Adem–Leida–Ruan 2007): for every $m \ge 2$:
1. The untwisted sector ($k = 0$) has age $\iota(1) = 0$ and complex fixed dimension $2$;
2. There are exactly $m - 1$ nontrivial twisted sectors $k \in \{1, \dots, m - 1\}$, and every
   twisted sector satisfies $\iota(\zeta^k) = 1$, isolated fixed locus $\dim_{\mathbb{C}}
   \mathrm{Fix}(\zeta^k) = 0$, codimension $2$, and the $\mathrm{SL}(2, \mathbb{C})$ Gorenstein
   divisibility law $m \mid \sum_{j=0}^1 (r_j \bmod m)$. -/
theorem an_singularity_age_witness {m : ℕ} (hm : 2 ≤ m) :
    orbifoldAgeShift m (anSingularityWeights m 0) = 0 ∧
    fixedSubspaceDim m (anSingularityWeights m 0) = 2 ∧
    (Finset.Ico 1 m).card = m - 1 ∧
    ∀ k ∈ Finset.Ico 1 m,
      orbifoldAgeShift m (anSingularityWeights m k) = 1 ∧
      fixedSubspaceDim m (anSingularityWeights m k) = 0 ∧
      fixedSubspaceCodim m (anSingularityWeights m k) = 2 ∧
      m ∣ ∑ j : Fin 2, (anSingularityWeights m k j % m) := by
  have hm_pos : 0 < m := by omega
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  refine ⟨?_, ?_, Nat.card_Ico 1 m, ?_⟩
  · simp [orbifoldAgeShift, anSingularityWeights, Fin.sum_univ_two]
  · have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ anSingularityWeights m 0 j % m = 0) =
        Finset.univ := by
      ext j
      fin_cases j <;> simp [anSingularityWeights]
    simp [fixedSubspaceDim, hfilt]
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hk_mod : k % m = k := Nat.mod_eq_of_lt hk.2
    have hmk_lt : m - k < m := by omega
    have hmk_mod : (m - k) % m = m - k := Nat.mod_eq_of_lt hmk_lt
    have hmk_ne : (m - k) % m ≠ 0 := by rw [hmk_mod]; omega
    have hk_ne : k % m ≠ 0 := by rw [hk_mod]; omega
    have hage : orbifoldAgeShift m (anSingularityWeights m k) = 1 := by
      simp only [orbifoldAgeShift_def, Fin.sum_univ_two, anSingularityWeights,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hk_mod, hmk_mod]
      rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hk.2.le, div_self hmQ]
    have hfix : fixedSubspaceDim m (anSingularityWeights m k) = 0 := by
      rw [fixedSubspaceDim, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      fin_cases j
      · simpa [anSingularityWeights, hk_mod] using hk_ne
      · simpa [anSingularityWeights, hk_mod, hmk_mod] using hmk_ne
    have hcodim : fixedSubspaceCodim m (anSingularityWeights m k) = 2 := by
      simp [fixedSubspaceCodim, hfix]
    have hdvd : m ∣ ∑ j : Fin 2, (anSingularityWeights m k j % m) := by
      rw [Fin.sum_univ_two]
      simp only [anSingularityWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hk_mod, hmk_mod]
      rw [Nat.add_sub_of_le hk.2.le]
    exact ⟨hage, hfix, hcodim, hdvd⟩

/-- **Hypothesis-Sharpness Witness (Non-$\mathrm{SL}(2, \mathbb{C})$ Cyclic Surface Quotient)**:
for the non-Gorenstein action $\frac{1}{3}(1, 1)$ on $\mathbb{C}^2$, the twisted generator has
strictly fractional age $\iota(g) = \frac{2}{3} \notin \mathbb{N}$ while $\iota(g) + \iota(g^{-1})
= \frac{2}{3} + \frac{4}{3} = 2$ still equals $\mathrm{codim}_{\mathbb{C}}(\{0\}, \mathbb{C}^2)$. -/
theorem non_gorenstein_cyclic_surface_age_witness :
    orbifoldAgeShift 3 ![1, 1] = 2 / 3 ∧
    orbifoldAgeShift 3 (invEigenWeights 3 ![1, 1]) = 4 / 3 ∧
    (¬ ∃ k : ℕ, orbifoldAgeShift 3 ![1, 1] = (k : ℚ)) ∧
    orbifoldAgeShift 3 ![1, 1] + orbifoldAgeShift 3 (invEigenWeights 3 ![1, 1]) = 2 := by
  have h1 : orbifoldAgeShift 3 ![1, 1] = 2 / 3 := by
    simp [orbifoldAgeShift, Fin.sum_univ_two]
    norm_num
  have h2 : orbifoldAgeShift 3 (invEigenWeights 3 ![1, 1]) = 4 / 3 := by
    simp [orbifoldAgeShift, invEigenWeights, Fin.sum_univ_two]
    norm_num
  refine ⟨h1, h2, ?_, by linarith⟩
  rintro ⟨k, hk⟩
  rw [h1] at hk
  have hk3 : (2 : ℚ) = 3 * (k : ℚ) := by linarith
  have hnat : 2 = 3 * k := by exact_mod_cast hk3
  omega

end Witnesses

end Geometry.Manifold
