module

public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.Shift
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Linear Operator Pencils, Generalized Resolvents, and $(n, \varepsilon)$-Pseudospectra

This module introduces linear operator pencils `LinearPMap.pencil`, generalized resolvents,
generalized spectra, point spectra, and $(n, \varepsilon)$-pseudospectra
`LinearPMap.pencilNPseudospectrum` and `LinearPMap.nPseudospectrum` for partial linear operators
(`LinearPMap`).

For partial linear maps `A B : E →ₗ.[R] F` over a commutative ring `R`, `LinearPMap.pencil A B z`
is `z • B - A` on `A.domain ⊓ B.domain`. Over a topological module, `LinearPMap.IsPencilResolventAt
A B z R` asserts that `R : E →L[𝕜] E` is a continuous two-sided inverse of `pencil A B z`,
defining `pencilResolventSet A B`, `pencilSpectrum A B`, `pencilPointSpectrum A B`, and
`pencilResolvent A B`. Over a nontrivially normed field, `pencilNPseudospectrum A B n ε` consists
of `pencilSpectrum A B` together with those `z ∈ pencilResolventSet A B` satisfying
`‖(pencilResolvent A B z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ)) ≥ ε⁻¹` (and all of `𝕜` when
`ε ≤ 0`), generalizing the single-operator $(n, \varepsilon)$-pseudospectrum
`nPseudospectrum A n ε`.

## Main declarations

* `LinearPMap.pencil`, `LinearPMap.pencil_def`, `LinearPMap.pencil_domain`,
  `LinearPMap.pencil_apply`, `LinearPMap.pencil_id_right`: linear operator pencil `(A, B)(z)`.
* `LinearPMap.pencilPointSpectrum`, `LinearPMap.mem_pencilPointSpectrum_iff`: generalized point
  spectrum `σₚ(A, B)`.
* `LinearPMap.IsPencilResolventAt`, `LinearPMap.isPencilResolventAt_iff`,
  `LinearPMap.isPencilResolventAt_iff_isResolventAt`, `LinearPMap.IsPencilResolventAt.unique`,
  `LinearPMap.IsPencilResolventAt.isClosed_pencil`, `LinearPMap.pencilResolventSet`,
  `LinearPMap.mem_pencilResolventSet_iff`, `LinearPMap.IsPencilResolventAt.mem_pencilResolventSet`,
  `LinearPMap.pencilSpectrum`, `LinearPMap.mem_pencilSpectrum_iff`,
  `LinearPMap.pencilPointSpectrum_subset_pencilSpectrum`: generalized resolvent predicate,
  generalized resolvent set `ρ(A, B)`, and generalized spectrum `σ(A, B)`.
* `LinearPMap.pencilResolvent`, `LinearPMap.pencilResolvent_of_notMem`,
  `LinearPMap.isPencilResolventAt_pencilResolvent`,
  `LinearPMap.pencilResolvent_eq_of_isPencilResolventAt`, `LinearPMap.pencilResolvent_mem_domain`,
  `LinearPMap.pencil_apply_pencilResolvent`, `LinearPMap.pencilResolvent_pencil_apply`,
  `LinearPMap.isPencilResolventAt_id_right_iff`, `LinearPMap.pencilResolventSet_id_right`,
  `LinearPMap.pencilSpectrum_id_right`, `LinearPMap.pencilResolvent_id_right`: totalized
  generalized resolvent operator `(z B - A)⁻¹` and single-operator `B = I` specialization.
* `LinearPMap.nPseudospectrum`, `LinearPMap.pseudospectrum`, `LinearPMap.pencilNPseudospectrum`,
  `LinearPMap.pencilPseudospectrum`, `LinearPMap.pencilNPseudoresolventSet`,
  `LinearPMap.mem_nPseudospectrum_iff`, `LinearPMap.mem_pseudospectrum_iff`,
  `LinearPMap.mem_pencilNPseudospectrum_iff`, `LinearPMap.mem_pencilPseudospectrum_iff`,
  `LinearPMap.compl_pencilNPseudoresolventSet`,
  `LinearPMap.pencilSpectrum_subset_pencilNPseudospectrum`,
  `LinearPMap.pencilNPseudospectrum_id_right`, `LinearPMap.pencilPseudospectrum_id_right`,
  `LinearPMap.spectrum_subset_nPseudospectrum`, `LinearPMap.pencilNPseudospectrum_zero`:
  single-operator and pencil $(n, \varepsilon)$-pseudospectra and basic compatibility lemmas.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace LinearPMap

/-! ### Linear operator pencils -/

section Pencil

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- The linear operator pencil `(A, B)(z) = z • B - A` on `A.domain ⊓ B.domain`. -/
def pencil (A B : E →ₗ.[R] F) (z : R) : E →ₗ.[R] F :=
  z • B - A

/-- Definitional unfolding of `LinearPMap.pencil` as `z • B - A`. -/
theorem pencil_def (A B : E →ₗ.[R] F) (z : R) : pencil A B z = z • B - A :=
  rfl

/-- The domain of the linear operator pencil `(A, B)(z)` is `A.domain ⊓ B.domain`. -/
@[simp, grind =]
theorem pencil_domain (A B : E →ₗ.[R] F) (z : R) :
    (pencil A B z).domain = A.domain ⊓ B.domain := by
  rw [pencil_def, sub_domain, smul_domain, inf_comm]

/-- Pointwise evaluation of `LinearPMap.pencil A B z` on `(pencil A B z).domain`. -/
@[simp, grind =]
theorem pencil_apply (A B : E →ₗ.[R] F) (z : R) (x : (pencil A B z).domain) :
    pencil A B z x =
      z • B ⟨x, ((pencil_domain A B z).le x.2).2⟩ -
        A ⟨x, ((pencil_domain A B z).le x.2).1⟩ :=
  rfl

private theorem pencil_apply_mk (A B : E →ₗ.[R] F) (z : R) {x : E}
    (hx : x ∈ (pencil A B z).domain) (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    pencil A B z ⟨x, hx⟩ = z • B ⟨x, hxB⟩ - A ⟨x, hxA⟩ :=
  rfl

/-- When the second operator is `PaperLib.LinearPMap.id R E`, the pencil `(A, I)(z)` coincides
with `x ↦ z • x - A x` on `A.domain` (equivalently `-(A.subScalar z)`). -/
@[simp]
theorem pencil_id_right (A : E →ₗ.[R] E) (z : R) :
    pencil A (PaperLib.LinearPMap.id R E) z = -A.subScalar z := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · rw [pencil_domain, PaperLib.LinearPMap.id_domain, inf_top_eq, neg_domain, subScalar_domain]
  · have hxA : x ∈ A.domain := subScalar_domain A z ▸ neg_domain (A.subScalar z) ▸ hx₂
    have hxB : x ∈ (PaperLib.LinearPMap.id R E).domain :=
      PaperLib.LinearPMap.id_domain R E ▸ Submodule.mem_top
    rw [pencil_apply_mk A (PaperLib.LinearPMap.id R E) z hx₁ hxA hxB,
      PaperLib.LinearPMap.id_apply, neg_apply, subScalar_apply, neg_sub]

end Pencil

/-! ### Generalized resolvent, spectrum, and point spectrum -/

section ResolventAlgebra

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The generalized point spectrum `σₚ(A, B)` of `(A, B)`, consisting of scalars `z` for which
`pencil A B z` has a nontrivial kernel. -/
def pencilPointSpectrum (A B : E →ₗ.[𝕜] E) : Set 𝕜 :=
  {z | (pencil A B z).ker ≠ ⊥}

/-- Membership in `pencilPointSpectrum A B` expressed by the existence of a nonzero generalized
eigenvector in `A.domain ⊓ B.domain`. -/
theorem mem_pencilPointSpectrum_iff {A B : E →ₗ.[𝕜] E} {z : 𝕜} :
    z ∈ pencilPointSpectrum A B ↔
      ∃ x : (pencil A B z).domain, (x : E) ≠ 0 ∧ pencil A B z x = 0 := by
  rw [pencilPointSpectrum, Set.mem_ofPred_eq, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hx0⟩
    obtain ⟨y, rfl, hy0⟩ := mem_ker_iff.mp hx
    exact ⟨y, hx0, hy0⟩
  · rintro ⟨y, hy0, hy⟩
    exact ⟨(y : E), mem_ker_iff.mpr ⟨y, rfl, hy⟩, hy0⟩

end ResolventAlgebra

section Resolvent

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]

/-- `IsPencilResolventAt A B z R` asserts that the continuous operator `R : E →L[𝕜] E` is a
two-sided inverse of `pencil A B z` (`z B - A` on `A.domain ⊓ B.domain`). -/
structure IsPencilResolventAt (A B : E →ₗ.[𝕜] E) (z : 𝕜) (R : E →L[𝕜] E) : Prop where
  /-- `R` maps every vector of `E` into `(pencil A B z).domain = A.domain ⊓ B.domain`. -/
  mem_domain (y : E) : R y ∈ (pencil A B z).domain
  /-- `R` is a right inverse of `pencil A B z` on `E`. -/
  pencil_apply_resolvent (y : E) : pencil A B z ⟨R y, mem_domain y⟩ = y
  /-- `R` is a left inverse of `pencil A B z` on `(pencil A B z).domain`. -/
  apply_pencil (x : (pencil A B z).domain) : R (pencil A B z x) = (x : E)

/-- Unfolding characterization of `IsPencilResolventAt`. -/
theorem isPencilResolventAt_iff (A B : E →ₗ.[𝕜] E) (z : 𝕜) (R : E →L[𝕜] E) :
    IsPencilResolventAt A B z R ↔
      (∀ y : E, R y ∈ (pencil A B z).domain) ∧
        (∀ y : E, ∀ h : R y ∈ (pencil A B z).domain, pencil A B z ⟨R y, h⟩ = y) ∧
        (∀ x : (pencil A B z).domain, R (pencil A B z x) = (x : E)) :=
  ⟨fun h ↦ ⟨h.mem_domain, fun y _ ↦ h.pencil_apply_resolvent y, h.apply_pencil⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun y ↦ h2 y (h1 y), h3⟩⟩

/-- Bridge between `IsPencilResolventAt A B z R` and `IsResolventAt (A - z • B) 0 R`. -/
theorem isPencilResolventAt_iff_isResolventAt (A B : E →ₗ.[𝕜] E) (z : 𝕜) (R : E →L[𝕜] E) :
    IsPencilResolventAt A B z R ↔ IsResolventAt (A - z • B) 0 R := by
  have hdom : (pencil A B z).domain = (A - z • B).domain := by
    rw [pencil_domain, sub_domain, smul_domain]
  have hneg (x : E) (h1 : x ∈ (pencil A B z).domain) (h2 : x ∈ (A - z • B).domain) :
      (0 : 𝕜) • x - (A - z • B) ⟨x, h2⟩ = pencil A B z ⟨x, h1⟩ := by
    have hxA : x ∈ A.domain := ((pencil_domain A B z).le h1).1
    have hxB : x ∈ B.domain := ((pencil_domain A B z).le h1).2
    rw [zero_smul, zero_sub, sub_apply, smul_apply, pencil_apply_mk A B z h1 hxA hxB, neg_sub]
  constructor
  · intro h
    refine ⟨fun y ↦ hdom ▸ h.mem_domain y, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [hneg (R y) (h.mem_domain y) (hdom ▸ h.mem_domain y)]
      exact h.pencil_apply_resolvent y
    · rw [hneg (x : E) (hdom.symm ▸ x.2) x.2]
      exact h.apply_pencil ⟨x, hdom.symm ▸ x.2⟩
  · intro h
    refine ⟨fun y ↦ hdom.symm ▸ h.mem_domain y, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [← hneg (R y) (hdom.symm ▸ h.mem_domain y) (h.mem_domain y)]
      exact h.smul_sub_apply y
    · rw [← hneg (x : E) x.2 (hdom ▸ x.2)]
      exact h.apply_smul_sub ⟨x, hdom ▸ x.2⟩

/-- A generalized resolvent at `z` is unique. -/
theorem IsPencilResolventAt.unique {A B : E →ₗ.[𝕜] E} {z : 𝕜} {R R' : E →L[𝕜] E}
    (h : IsPencilResolventAt A B z R) (h' : IsPencilResolventAt A B z R') : R = R' :=
  ((isPencilResolventAt_iff_isResolventAt A B z R).mp h).unique
    ((isPencilResolventAt_iff_isResolventAt A B z R').mp h')

/-- Whenever `(A, B)` has a generalized resolvent at `z` on a Hausdorff topological module with
continuous addition and scalar multiplication, the pencil `pencil A B z` is closed. -/
theorem IsPencilResolventAt.isClosed_pencil [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    [T2Space E] {A B : E →ₗ.[𝕜] E} {z : 𝕜} {R : E →L[𝕜] E}
    (h : IsPencilResolventAt A B z R) : (pencil A B z).IsClosed := by
  have hres : IsResolventAt (A - z • B) 0 R :=
    (isPencilResolventAt_iff_isResolventAt A B z R).mp h
  have hclosed : (A - z • B).IsClosed := hres.isClosed
  have hneg : pencil A B z = -(A - z • B) := by
    refine LinearPMap.ext (by rw [pencil_domain, neg_domain, sub_domain, smul_domain])
      fun x hx₁ hx₂ ↦ ?_
    have hxA : x ∈ A.domain := ((pencil_domain A B z).le hx₁).1
    have hxB : x ∈ B.domain := ((pencil_domain A B z).le hx₁).2
    rw [pencil_apply_mk A B z hx₁ hxA hxB, neg_apply, sub_apply, smul_apply, neg_sub]
  rw [hneg]
  change _root_.IsClosed (((-(A - z • B)).graph : Set (E × E)))
  rw [LinearPMap.neg_graph]
  have hcont : Continuous fun p : E × E ↦ (p.1, -p.2) :=
    continuous_fst.prodMk continuous_snd.neg
  have hpre : (((A - z • B).graph.map (LinearMap.id.prodMap (-LinearMap.id)) :
      Submodule 𝕜 (E × E)) : Set (E × E)) =
      (fun p : E × E ↦ (p.1, -p.2)) ⁻¹' ((A - z • B).graph : Set (E × E)) := by
    ext ⟨a, b⟩
    simp only [SetLike.mem_coe, Submodule.mem_map, LinearMap.prodMap_apply, LinearMap.id_apply,
      LinearMap.neg_apply, Prod.mk.injEq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl, rfl⟩; simpa using hxy
    · intro hab; exact ⟨(a, -b), hab, rfl, neg_neg b⟩
  rw [hpre]
  exact hclosed.preimage hcont

/-- The generalized resolvent set `ρ(A, B)` of `(A, B)`, consisting of those `z : 𝕜` at which
`pencil A B z` admits a continuous two-sided inverse. -/
def pencilResolventSet (A B : E →ₗ.[𝕜] E) : Set 𝕜 :=
  {z | ∃ R : E →L[𝕜] E, IsPencilResolventAt A B z R}

/-- Membership in `pencilResolventSet A B`. -/
@[simp]
theorem mem_pencilResolventSet_iff {A B : E →ₗ.[𝕜] E} {z : 𝕜} :
    z ∈ pencilResolventSet A B ↔ ∃ R : E →L[𝕜] E, IsPencilResolventAt A B z R :=
  Iff.rfl

/-- Exhibiting a continuous two-sided inverse places `z` in `pencilResolventSet A B`. -/
theorem IsPencilResolventAt.mem_pencilResolventSet {A B : E →ₗ.[𝕜] E} {z : 𝕜} {R : E →L[𝕜] E}
    (h : IsPencilResolventAt A B z R) : z ∈ pencilResolventSet A B :=
  ⟨R, h⟩

/-- The generalized spectrum `σ(A, B)` of `(A, B)`, defined as the complement of
`pencilResolventSet A B`. -/
def pencilSpectrum (A B : E →ₗ.[𝕜] E) : Set 𝕜 :=
  (pencilResolventSet A B)ᶜ

/-- Membership in `pencilSpectrum A B` is failure of membership in `pencilResolventSet A B`. -/
@[simp]
theorem mem_pencilSpectrum_iff {A B : E →ₗ.[𝕜] E} {z : 𝕜} :
    z ∈ pencilSpectrum A B ↔ z ∉ pencilResolventSet A B :=
  Iff.rfl

/-- Every generalized eigenvalue lies in the generalized spectrum. -/
theorem pencilPointSpectrum_subset_pencilSpectrum (A B : E →ₗ.[𝕜] E) :
    pencilPointSpectrum A B ⊆ pencilSpectrum A B := by
  intro z hz hres
  obtain ⟨R, hR⟩ := hres
  obtain ⟨x, hx0, hx⟩ := mem_pencilPointSpectrum_iff.mp hz
  have hx' : (x : E) = 0 := by
    rw [← hR.apply_pencil x, hx, _root_.map_zero]
  exact hx0 hx'

/-- The generalized resolvent `(z B - A)⁻¹` of `(A, B)`, returning `0` off `pencilResolventSet A B`.
-/
def pencilResolvent (A B : E →ₗ.[𝕜] E) (z : 𝕜) : E →L[𝕜] E := by
  classical
  exact if h : z ∈ pencilResolventSet A B then h.choose else 0

/-- Definitional characterization of `pencilResolvent A B z` off the generalized resolvent set. -/
theorem pencilResolvent_of_notMem {A B : E →ₗ.[𝕜] E} {z : 𝕜}
    (hz : z ∉ pencilResolventSet A B) :
    pencilResolvent A B z = 0 := by
  classical
  simp [pencilResolvent, hz]

/-- On `pencilResolventSet A B`, `pencilResolvent A B z` is a generalized resolvent at `z`. -/
theorem isPencilResolventAt_pencilResolvent {A B : E →ₗ.[𝕜] E} {z : 𝕜}
    (hz : z ∈ pencilResolventSet A B) :
    IsPencilResolventAt A B z (pencilResolvent A B z) := by
  classical
  change IsPencilResolventAt A B z (if h : z ∈ pencilResolventSet A B then h.choose else 0)
  rw [dite_eq_left hz]
  exact hz.choose_spec

/-- Any exhibited generalized resolvent at `z` equals `pencilResolvent A B z`. -/
theorem pencilResolvent_eq_of_isPencilResolventAt {A B : E →ₗ.[𝕜] E} {z : 𝕜} {R : E →L[𝕜] E}
    (h : IsPencilResolventAt A B z R) : pencilResolvent A B z = R :=
  (isPencilResolventAt_pencilResolvent h.mem_pencilResolventSet).unique h

/-- `pencilResolvent A B z` takes values in `(pencil A B z).domain`. -/
theorem pencilResolvent_mem_domain {A B : E →ₗ.[𝕜] E} {z : 𝕜}
    (hz : z ∈ pencilResolventSet A B) (y : E) :
    pencilResolvent A B z y ∈ (pencil A B z).domain :=
  (isPencilResolventAt_pencilResolvent hz).mem_domain y

/-- Right-inverse identity for `pencilResolvent A B z`. -/
theorem pencil_apply_pencilResolvent {A B : E →ₗ.[𝕜] E} {z : 𝕜}
    (hz : z ∈ pencilResolventSet A B) (y : E) :
    pencil A B z ⟨pencilResolvent A B z y, pencilResolvent_mem_domain hz y⟩ = y :=
  (isPencilResolventAt_pencilResolvent hz).pencil_apply_resolvent y

/-- Left-inverse identity for `pencilResolvent A B z` on `(pencil A B z).domain`. -/
theorem pencilResolvent_pencil_apply {A B : E →ₗ.[𝕜] E} {z : 𝕜}
    (hz : z ∈ pencilResolventSet A B) (x : (pencil A B z).domain) :
    pencilResolvent A B z (pencil A B z x) = (x : E) :=
  (isPencilResolventAt_pencilResolvent hz).apply_pencil x

/-- Bridge for `B = PaperLib.LinearPMap.id 𝕜 E` at the `IsPencilResolventAt` level. -/
theorem isPencilResolventAt_id_right_iff {A : E →ₗ.[𝕜] E} {z : 𝕜} {R : E →L[𝕜] E} :
    IsPencilResolventAt A (PaperLib.LinearPMap.id 𝕜 E) z R ↔ IsResolventAt A z R := by
  have hdom : (pencil A (PaperLib.LinearPMap.id 𝕜 E) z).domain = A.domain := by
    rw [pencil_domain, PaperLib.LinearPMap.id_domain, inf_top_eq]
  have hid_mem (x : E) : x ∈ (PaperLib.LinearPMap.id 𝕜 E).domain := by
    rw [PaperLib.LinearPMap.id_domain]; trivial
  constructor
  · intro h
    refine ⟨fun y ↦ hdom ▸ h.mem_domain y, fun y ↦ ?_, fun x ↦ ?_⟩
    · have h1 := h.pencil_apply_resolvent y
      rw [pencil_apply_mk A (PaperLib.LinearPMap.id 𝕜 E) z (h.mem_domain y)
        (hdom ▸ h.mem_domain y) (hid_mem _), PaperLib.LinearPMap.id_apply] at h1
      exact h1
    · have h1 := h.apply_pencil ⟨x, hdom.symm ▸ x.2⟩
      rw [pencil_apply_mk A (PaperLib.LinearPMap.id 𝕜 E) z (hdom.symm ▸ x.2) x.2 (hid_mem _),
        PaperLib.LinearPMap.id_apply] at h1
      exact h1
  · intro h
    refine ⟨fun y ↦ hdom.symm ▸ h.mem_domain y, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [pencil_apply_mk A (PaperLib.LinearPMap.id 𝕜 E) z (hdom.symm ▸ h.mem_domain y)
        (h.mem_domain y) (hid_mem _), PaperLib.LinearPMap.id_apply]
      exact h.smul_sub_apply y
    · rw [pencil_apply_mk A (PaperLib.LinearPMap.id 𝕜 E) z x.2 (hdom ▸ x.2) (hid_mem _),
        PaperLib.LinearPMap.id_apply]
      exact h.apply_smul_sub ⟨x, hdom ▸ x.2⟩

/-- When `B = PaperLib.LinearPMap.id 𝕜 E`, `pencilResolventSet A (PaperLib.LinearPMap.id 𝕜 E)`
agrees with `A.resolventSet`. -/
@[simp]
theorem pencilResolventSet_id_right (A : E →ₗ.[𝕜] E) :
    pencilResolventSet A (PaperLib.LinearPMap.id 𝕜 E) = A.resolventSet := by
  ext z
  simp only [mem_pencilResolventSet_iff, mem_resolventSet_iff, isPencilResolventAt_id_right_iff]

/-- When `B = PaperLib.LinearPMap.id 𝕜 E`, `pencilSpectrum A (PaperLib.LinearPMap.id 𝕜 E)` agrees
with `A.spectrum`. -/
@[simp]
theorem pencilSpectrum_id_right (A : E →ₗ.[𝕜] E) :
    pencilSpectrum A (PaperLib.LinearPMap.id 𝕜 E) = A.spectrum := by
  ext z
  simp only [mem_pencilSpectrum_iff, pencilResolventSet_id_right, mem_spectrum_iff]

/-- When `B = PaperLib.LinearPMap.id 𝕜 E` and `z ∈ A.resolventSet`,
`pencilResolvent A (PaperLib.LinearPMap.id 𝕜 E) z` equals `A.resolvent z`. -/
@[simp]
theorem pencilResolvent_id_right {A : E →ₗ.[𝕜] E} {z : 𝕜} (hz : z ∈ A.resolventSet) :
    pencilResolvent A (PaperLib.LinearPMap.id 𝕜 E) z = A.resolvent z :=
  pencilResolvent_eq_of_isPencilResolventAt
    (isPencilResolventAt_id_right_iff.mpr (isResolventAt_resolvent hz))

end Resolvent

/-! ### $(n, \varepsilon)$-Pseudospectra and pseudoresolvent sets -/

section Pseudospectrum

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The single-operator $(n, \varepsilon)$-pseudospectrum `Λ_{n, ε}(A)` of a partial linear
operator `A : E →ₗ.[𝕜] E`: `A.spectrum` together with all `z ∈ A.resolventSet` having
`‖(A.resolvent z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ)) ≥ ε⁻¹` (and all of `𝕜` when `ε ≤ 0`).
-/
def nPseudospectrum (A : E →ₗ.[𝕜] E) (n : ℕ) (ε : ℝ) : Set 𝕜 :=
  A.spectrum ∪
    {z ∈ A.resolventSet |
      ε ≤ 0 ∨ ε⁻¹ ≤ ‖(A.resolvent z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ))}

/-- Definitional unfolding of `LinearPMap.nPseudospectrum`. -/
theorem nPseudospectrum_def (A : E →ₗ.[𝕜] E) (n : ℕ) (ε : ℝ) :
    A.nPseudospectrum n ε =
      A.spectrum ∪
        {z ∈ A.resolventSet |
          ε ≤ 0 ∨ ε⁻¹ ≤ ‖(A.resolvent z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ))} :=
  rfl

/-- The single-operator $\varepsilon$-pseudospectrum `Λ_ε(A) := Λ_{0, ε}(A)`. -/
def pseudospectrum (A : E →ₗ.[𝕜] E) (ε : ℝ) : Set 𝕜 :=
  A.nPseudospectrum 0 ε

/-- Definitional unfolding of `LinearPMap.pseudospectrum` as `A.nPseudospectrum 0 ε`. -/
theorem pseudospectrum_def (A : E →ₗ.[𝕜] E) (ε : ℝ) :
    A.pseudospectrum ε = A.nPseudospectrum 0 ε :=
  rfl

/-- Membership criterion for `nPseudospectrum A n ε` when `0 < ε`. -/
theorem mem_nPseudospectrum_iff {A : E →ₗ.[𝕜] E} {n : ℕ} {ε : ℝ} (hε : 0 < ε) {z : 𝕜} :
    z ∈ A.nPseudospectrum n ε ↔
      z ∈ A.spectrum ∨
        (z ∈ A.resolventSet ∧
          ε⁻¹ ≤ ‖(A.resolvent z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ))) := by
  simp only [nPseudospectrum_def, Set.mem_union, Set.mem_ofPred_eq, hε.not_ge, false_or]

/-- For `0 < ε`, membership in `pseudospectrum A ε` simplifies `(2 ^ 0)` to `‖A.resolvent z‖`. -/
@[simp]
theorem mem_pseudospectrum_iff {A : E →ₗ.[𝕜] E} {ε : ℝ} (hε : 0 < ε) {z : 𝕜} :
    z ∈ A.pseudospectrum ε ↔
      z ∈ A.spectrum ∨ (z ∈ A.resolventSet ∧ ε⁻¹ ≤ ‖A.resolvent z‖) := by
  rw [pseudospectrum_def, mem_nPseudospectrum_iff hε]
  simp only [pow_zero, pow_one, div_one, Real.rpow_one]

/-- When `ε ≤ 0`, `A.nPseudospectrum n ε = Set.univ`. -/
@[simp]
theorem nPseudospectrum_of_nonpos (A : E →ₗ.[𝕜] E) (n : ℕ) {ε : ℝ} (hε : ε ≤ 0) :
    A.nPseudospectrum n ε = Set.univ := by
  ext z
  by_cases hz : z ∈ A.resolventSet
  · simp [nPseudospectrum_def, hz, hε]
  · simp [nPseudospectrum_def, hz]

/-- The pencil $(n, \varepsilon)$-pseudospectrum `Λ_{n, ε}(A, B)` of `(A, B)`:
`pencilSpectrum A B` together with all `z ∈ pencilResolventSet A B` having
`‖(pencilResolvent A B z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ)) ≥ ε⁻¹` (and all of `𝕜` when
`ε ≤ 0`). -/
def pencilNPseudospectrum (A B : E →ₗ.[𝕜] E) (n : ℕ) (ε : ℝ) : Set 𝕜 :=
  pencilSpectrum A B ∪
    {z ∈ pencilResolventSet A B |
      ε ≤ 0 ∨ ε⁻¹ ≤ ‖(pencilResolvent A B z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ))}

/-- Definitional unfolding of `LinearPMap.pencilNPseudospectrum`. -/
theorem pencilNPseudospectrum_def (A B : E →ₗ.[𝕜] E) (n : ℕ) (ε : ℝ) :
    pencilNPseudospectrum A B n ε =
      pencilSpectrum A B ∪
        {z ∈ pencilResolventSet A B |
          ε ≤ 0 ∨ ε⁻¹ ≤ ‖(pencilResolvent A B z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ))} :=
  rfl

/-- The pencil $\varepsilon$-pseudospectrum `Λ_ε(A, B) := Λ_{0, ε}(A, B)`. -/
def pencilPseudospectrum (A B : E →ₗ.[𝕜] E) (ε : ℝ) : Set 𝕜 :=
  pencilNPseudospectrum A B 0 ε

/-- Definitional unfolding of `LinearPMap.pencilPseudospectrum` as `pencilNPseudospectrum A B 0 ε`.
-/
theorem pencilPseudospectrum_def (A B : E →ₗ.[𝕜] E) (ε : ℝ) :
    pencilPseudospectrum A B ε = pencilNPseudospectrum A B 0 ε :=
  rfl

/-- The $(n, \varepsilon)$-pseudoresolvent set `ρ_{n, ε}(A, B)` of `(A, B)`: those
`z ∈ pencilResolventSet A B` where `0 < ε` and
`‖(pencilResolvent A B z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ)) < ε⁻¹`. -/
def pencilNPseudoresolventSet (A B : E →ₗ.[𝕜] E) (n : ℕ) (ε : ℝ) : Set 𝕜 :=
  {z ∈ pencilResolventSet A B |
    0 < ε ∧ ‖(pencilResolvent A B z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ)) < ε⁻¹}

/-- Definitional unfolding of `LinearPMap.pencilNPseudoresolventSet`. -/
theorem pencilNPseudoresolventSet_def (A B : E →ₗ.[𝕜] E) (n : ℕ) (ε : ℝ) :
    pencilNPseudoresolventSet A B n ε =
      {z ∈ pencilResolventSet A B |
        0 < ε ∧ ‖(pencilResolvent A B z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ)) < ε⁻¹} :=
  rfl

/-- Membership criterion for `pencilNPseudospectrum A B n ε` when `0 < ε`. -/
theorem mem_pencilNPseudospectrum_iff {A B : E →ₗ.[𝕜] E} {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z : 𝕜} :
    z ∈ pencilNPseudospectrum A B n ε ↔
      z ∈ pencilSpectrum A B ∨
        (z ∈ pencilResolventSet A B ∧
          ε⁻¹ ≤ ‖(pencilResolvent A B z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ))) := by
  simp only [pencilNPseudospectrum_def, Set.mem_union, Set.mem_ofPred_eq, hε.not_ge, false_or]

/-- For `0 < ε`, membership in `pencilPseudospectrum A B ε` simplifies `(2 ^ 0)` to
`‖pencilResolvent A B z‖`. -/
@[simp]
theorem mem_pencilPseudospectrum_iff {A B : E →ₗ.[𝕜] E} {ε : ℝ} (hε : 0 < ε) {z : 𝕜} :
    z ∈ pencilPseudospectrum A B ε ↔
      z ∈ pencilSpectrum A B ∨
        (z ∈ pencilResolventSet A B ∧ ε⁻¹ ≤ ‖pencilResolvent A B z‖) := by
  rw [pencilPseudospectrum_def, mem_pencilNPseudospectrum_iff hε]
  simp only [pow_zero, pow_one, div_one, Real.rpow_one]

/-- When `ε ≤ 0`, `pencilNPseudospectrum A B n ε = Set.univ`. -/
@[simp]
theorem pencilNPseudospectrum_of_nonpos (A B : E →ₗ.[𝕜] E) (n : ℕ) {ε : ℝ} (hε : ε ≤ 0) :
    pencilNPseudospectrum A B n ε = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true, pencilNPseudospectrum_def, Set.mem_union, Set.mem_ofPred_eq,
    mem_pencilSpectrum_iff]
  by_cases hz : z ∈ pencilResolventSet A B
  · exact Or.inr ⟨hz, Or.inl hε⟩
  · exact Or.inl hz

/-- Membership criterion for `pencilNPseudoresolventSet A B n ε`. -/
@[simp]
theorem mem_pencilNPseudoresolventSet_iff {A B : E →ₗ.[𝕜] E} {n : ℕ} {ε : ℝ} {z : 𝕜} :
    z ∈ pencilNPseudoresolventSet A B n ε ↔
      z ∈ pencilResolventSet A B ∧
        0 < ε ∧ ‖(pencilResolvent A B z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ)) < ε⁻¹ :=
  Iff.rfl

/-- The complement of `pencilNPseudoresolventSet A B n ε` equals
`pencilNPseudospectrum A B n ε`. -/
@[simp]
theorem compl_pencilNPseudoresolventSet (A B : E →ₗ.[𝕜] E) (n : ℕ) (ε : ℝ) :
    (pencilNPseudoresolventSet A B n ε)ᶜ = pencilNPseudospectrum A B n ε := by
  ext z
  rw [Set.mem_compl_iff, mem_pencilNPseudoresolventSet_iff, pencilNPseudospectrum_def,
    Set.mem_union, Set.mem_ofPred_eq, mem_pencilSpectrum_iff]
  by_cases hz : z ∈ pencilResolventSet A B
  · simp only [hz, not_and, not_lt, not_true_eq_false, false_or]
    constructor
    · intro h
      rcases le_or_gt ε 0 with hε | hε
      · exact ⟨hz, Or.inl hε⟩
      · exact ⟨hz, Or.inr (h hz hε)⟩
    · rintro ⟨_, (hε | hnorm)⟩ _ hpos
      · exact absurd hpos hε.not_gt
      · exact hnorm
  · simp [hz]

/-- The generalized spectrum `pencilSpectrum A B` is contained in `pencilNPseudospectrum A B n ε`.
-/
theorem pencilSpectrum_subset_pencilNPseudospectrum (A B : E →ₗ.[𝕜] E) (n : ℕ) (ε : ℝ) :
    pencilSpectrum A B ⊆ pencilNPseudospectrum A B n ε :=
  Set.subset_union_left

/-- When `B = PaperLib.LinearPMap.id 𝕜 E`,
`pencilNPseudospectrum A (PaperLib.LinearPMap.id 𝕜 E) n ε` agrees with `A.nPseudospectrum n ε`. -/
@[simp]
theorem pencilNPseudospectrum_id_right (A : E →ₗ.[𝕜] E) (n : ℕ) (ε : ℝ) :
    pencilNPseudospectrum A (PaperLib.LinearPMap.id 𝕜 E) n ε = A.nPseudospectrum n ε := by
  ext z
  rcases le_or_gt ε 0 with hε | hε
  · simp [hε]
  · rw [mem_pencilNPseudospectrum_iff hε, mem_nPseudospectrum_iff hε,
      pencilSpectrum_id_right, pencilResolventSet_id_right]
    refine or_congr_right (and_congr_right fun hz ↦ ?_)
    rw [pencilResolvent_id_right hz]

/-- When `B = PaperLib.LinearPMap.id 𝕜 E`, `pencilPseudospectrum A (PaperLib.LinearPMap.id 𝕜 E) ε`
agrees with `A.pseudospectrum ε`. -/
@[simp]
theorem pencilPseudospectrum_id_right (A : E →ₗ.[𝕜] E) (ε : ℝ) :
    pencilPseudospectrum A (PaperLib.LinearPMap.id 𝕜 E) ε = A.pseudospectrum ε :=
  pencilNPseudospectrum_id_right A 0 ε

/-- The single-operator spectrum `A.spectrum` is contained in `A.nPseudospectrum n ε`. -/
theorem spectrum_subset_nPseudospectrum (A : E →ₗ.[𝕜] E) (n : ℕ) (ε : ℝ) :
    A.spectrum ⊆ A.nPseudospectrum n ε := by
  rw [← pencilSpectrum_id_right, ← pencilNPseudospectrum_id_right]
  exact pencilSpectrum_subset_pencilNPseudospectrum A (PaperLib.LinearPMap.id 𝕜 E) n ε

/-- On the trivial zero space, `pencilNPseudospectrum A B n ε = ∅` for `ε > 0`. -/
@[simp]
theorem pencilNPseudospectrum_zero [Subsingleton E] (A B : E →ₗ.[𝕜] E) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    pencilNPseudospectrum A B n ε = ∅ := by
  ext z
  have hz : z ∈ pencilResolventSet A B := by
    refine ⟨0, ⟨fun y ↦ ?_, fun y ↦ Subsingleton.elim _ y, fun x ↦ Subsingleton.elim 0 (x : E)⟩⟩
    rw [Subsingleton.elim ((0 : E →L[𝕜] E) y) 0]
    exact (pencil A B z).domain.zero_mem
  have hnorm : ¬ ε⁻¹ ≤ ‖(pencilResolvent A B z) ^ (2 ^ n)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ)) := by
    rw [Subsingleton.elim ((pencilResolvent A B z) ^ (2 ^ n)) 0, norm_zero]
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 ^ n : ℝ) := by positivity
    rw [Real.zero_rpow hpos.ne']
    exact (inv_pos.mpr hε).not_ge
  rw [mem_pencilNPseudospectrum_iff hε]
  simp only [Set.mem_empty_iff_false, iff_false, not_or, mem_pencilSpectrum_iff, not_not,
    not_and]
  exact ⟨hz, fun _ ↦ hnorm⟩

end Pseudospectrum

end LinearPMap

end
