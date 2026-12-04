module

public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import TauCeti.RingTheory.Spectrum.Primitive.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import PaperLib.RingTheory.SimpleRing.Primitive
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.TwoSidedIdeal.BigOperators
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Quasi-Compactness, Functoriality, and Morita Invariance of the Primitive Spectrum

This module develops the topological basis, Krull–Zorn primitive separation, unconditional
quasi-compactness, Jacobson-radical density characterization, surjective closed embeddings,
commutative collapse to `MaximalSpectrum`, Morita matrix invariance, and sharp non-sobriety and
non-`T₁` witnesses for Jacobson's primitive spectrum `TauCeti.PrimitiveSpectrum R` (`Prim(R)`) of an
arbitrary associative unital ring `R`:

1. **Primitive separation, distinguished basic opens, quasi-compactness, and density
   (`\label{def:prim-opens-comap}`, `\label{thm:prim-compact-density}`)**:
   - Every proper two-sided ideal `I ≠ ⊤` is contained in a primitive two-sided ideal
     (`exists_mem_hull_of_ne_top`), yielding `hull_eq_empty_iff` (`hull I = ∅ ↔ I = ⊤`),
     `hull_nonempty_iff`, `nonempty_iff_nontrivial`, `instNonempty`, and `instIsEmpty`.
   - For `a : R`, the distinguished basic primitive open
     `basicOpen a = {P ∈ Prim(R) | a ∉ P.asTwoSidedIdeal}` equals `(hull (span {a}))ᶜ`, satisfies
     `basicOpen_one`, `basicOpen_zero`, and `basicOpen_mul_subset_inter`, expresses every hull
     complement as `compl_hull_eq_biUnion_basicOpen`, and directly forms an open topological basis
     (`isTopologicalBasis_basic_opens`).
   - Unconditional global quasi-compactness `instCompactSpace` and hull quasi-compactness
     `isCompact_hull` over any unital ring `R`.
   - Density characterization `dense_iff_kernel_eq_jacobson` (`Dense s ↔ kernel s =
     (Ring.jacobson R).toTwoSided`), `dense_iff_kernel_eq_bot_of_jacobson_eq_bot`, and
     `basicOpen_eq_bot_iff` (`basicOpen a = ⊥ ↔ a ∈ Ring.jacobson R`).
2. **Surjective closed embeddings, commutative collapse, and Morita matrix invariance
   (`\label{def:prim-opens-comap}`, `\label{thm:prim-functoriality-morita}`)**:
   - Along any surjective ring homomorphism `f : R →+* S`, pullback preserves and reflects
     primitivity (`TwoSidedIdeal.comap_isPrimitive_iff_of_surjective`) and induces a closed
     topological embedding `comapOfSurjective f hf : Prim(S) → Prim(R)` with range `hull (ker f)`,
     giving `quotientHomeomorphHull I : Prim(R ⧸ I) ≃ₜ hull I`.
   - Over a commutative ring `R`, `homeomorphMaximalSpectrum R : Prim(R) ≃ₜ MaximalSpectrum R`.
   - For any unital ring `R` and nonempty finite index type `n`, matrix formation preserves and
     reflects primitivity (`TwoSidedIdeal.matrix_isPrimitive_iff`) and induces the Morita
     homeomorphism `homeomorphMatrix R n : Prim(R) ≃ₜ Prim(Matrix n n R)`.
3. **Non-sobriety and non-`T₁` witnesses (`\label{rem:prim-witnesses}`)**:
   - `Prim(ℤ)` and `Prim(Matrix (Fin 2) (Fin 2) ℤ)` are nontrivial, irreducible, quasi-compact `T₁`
     spaces that are *not* quasi-sober (`not_quasiSober_int`, `not_quasiSober_matrix_fin_two_int`).
   - On `E = Module.End ℚ (ℕ →₀ ℚ)`, the zero ideal defines a generic point `botEndFinsuppRat` of
     `Prim(E)`, making `Prim(E)` quasi-sober (`instQuasiSoberEndFinsuppRat`), irreducible, and
     connected, whereas the finite-rank ideal `Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)` is a distinct
     maximal two-sided (hence primitive) ideal, proving
     `not_t1Space_end_finsupp_rat : ¬ T1Space (Prim(Module.End ℚ (ℕ →₀ ℚ)))`.

## Main declarations

* `PrimitiveSpectrum.exists_mem_hull_of_ne_top`,
  `PrimitiveSpectrum.hull_eq_empty_iff`,
  `PrimitiveSpectrum.hull_nonempty_iff`,
  `PrimitiveSpectrum.nonempty_iff_nontrivial`,
  `PrimitiveSpectrum.instNonempty`,
  `PrimitiveSpectrum.instIsEmpty`.
* `PrimitiveSpectrum.basicOpen`, `PrimitiveSpectrum.basicOpen_def`,
  `PrimitiveSpectrum.mem_basicOpen`,
  `PrimitiveSpectrum.coe_basicOpen_eq_compl_hull_span`,
  `PrimitiveSpectrum.compl_hull_eq_biUnion_basicOpen`,
  `PrimitiveSpectrum.isOpen_iff_exists_twoSidedIdeal`,
  `PrimitiveSpectrum.isTopologicalBasis_basic_opens`.
* `PrimitiveSpectrum.instCompactSpace`,
  `PrimitiveSpectrum.isCompact_hull`,
  `PrimitiveSpectrum.dense_iff_kernel_eq_jacobson`,
  `PrimitiveSpectrum.dense_iff_kernel_eq_bot_of_jacobson_eq_bot`,
  `PrimitiveSpectrum.basicOpen_eq_bot_iff`.
* `TwoSidedIdeal.comap_isPrimitive_iff_of_surjective`,
  `PrimitiveSpectrum.comapOfSurjective`,
  `PrimitiveSpectrum.isClosedEmbedding_comapOfSurjective`,
  `PrimitiveSpectrum.quotientHomeomorphHull`,
  `PrimitiveSpectrum.homeomorphMaximalSpectrum`,
  `TwoSidedIdeal.matrix_isPrimitive_iff`,
  `PrimitiveSpectrum.homeomorphMatrix`.
* `PrimitiveSpectrum.instT1SpaceOfCommRing`,
  `PrimitiveSpectrum.instT1SpaceInt`,
  `PrimitiveSpectrum.instIrreducibleSpaceInt`,
  `PrimitiveSpectrum.instNontrivialInt`,
  `PrimitiveSpectrum.not_quasiSober_int`,
  `PrimitiveSpectrum.not_quasiSober_matrix_fin_two_int`,
  `PrimitiveSpectrum.botEndFinsuppRat`,
  `PrimitiveSpectrum.isGenericPoint_botEndFinsuppRat`,
  `PrimitiveSpectrum.instIrreducibleSpaceEndFinsuppRat`,
  `PrimitiveSpectrum.instConnectedSpaceEndFinsuppRat`,
  `PrimitiveSpectrum.instQuasiSoberEndFinsuppRat`,
  `PrimitiveSpectrum.instNontrivialEndFinsuppRat`,
  `PrimitiveSpectrum.not_t1Space_end_finsupp_rat`.
-/

public section

open scoped Topology
open TauCeti.PrimitiveSpectrum (asTwoSidedIdeal closure_eq_hull_kernel ext hull_bot hull_top
  isClosed_hull kernel_anti_mono kernel_univ mem_hull subset_hull_iff_le_kernel)

/-! ### 1. Primitive separation, basic opens, quasi-compactness, and Jacobson density -/

namespace PrimitiveSpectrum

section Ring

variable {R : Type*} [Ring R]

/-- **Krull–Zorn primitive separation**: every proper two-sided ideal `I ≠ ⊤` of an associative
unital ring `R` is contained in a primitive two-sided ideal `P ∈ Prim(R)`. -/
theorem exists_mem_hull_of_ne_top {I : TwoSidedIdeal R} (hI : I ≠ ⊤) :
    ∃ P : TauCeti.PrimitiveSpectrum R, P ∈ TauCeti.PrimitiveSpectrum.hull I := by
  have hI' : I.asIdeal ≠ ⊤ := fun h ↦
    hI (TwoSidedIdeal.asIdeal_injective (h.trans TwoSidedIdeal.top_asIdeal.symm))
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal I.asIdeal hI'
  have hprim : (Module.annihilator R (R ⧸ 𝔪)).IsPrimitive :=
    (Ideal.isPrimitive_iff_exists_isMaximal _).mpr ⟨𝔪, h𝔪, rfl⟩
  let _ := hprim.isTwoSided
  refine ⟨⟨(Module.annihilator R (R ⧸ 𝔪)).toTwoSided, by simpa using hprim⟩, ?_⟩
  rw [mem_hull]
  intro x hx
  rw [Ideal.mem_toTwoSided, Module.mem_annihilator]
  intro m
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective 𝔪 m
  change Submodule.Quotient.mk (x * r) = (0 : R ⧸ 𝔪)
  exact (Submodule.Quotient.mk_eq_zero 𝔪).mpr
    (hle (TwoSidedIdeal.mem_asIdeal.mpr (I.mul_mem_right x r hx)))

/-- The hull of a two-sided ideal `I` in `Prim(R)` is empty if and only if `I = ⊤`. -/
@[scoped simp, scoped grind =]
theorem hull_eq_empty_iff {I : TwoSidedIdeal R} :
    TauCeti.PrimitiveSpectrum.hull I = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hull_top⟩
  by_contra hI
  obtain ⟨P, hP⟩ := exists_mem_hull_of_ne_top hI
  exact Set.notMem_empty P (h ▸ hP)

/-- The hull of a two-sided ideal `I` in `Prim(R)` is nonempty if and only if `I ≠ ⊤`. -/
theorem hull_nonempty_iff {I : TwoSidedIdeal R} :
    (TauCeti.PrimitiveSpectrum.hull I).Nonempty ↔ I ≠ ⊤ := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, hull_eq_empty_iff]

/-- The primitive spectrum `Prim(R)` is nonempty if and only if `R` is nontrivial (`0 ≠ 1`). -/
theorem nonempty_iff_nontrivial : Nonempty (TauCeti.PrimitiveSpectrum R) ↔ Nontrivial R := by
  have huniv : Nonempty (TauCeti.PrimitiveSpectrum R) ↔
      (Set.univ : Set (TauCeti.PrimitiveSpectrum R)).Nonempty :=
    ⟨fun ⟨P⟩ ↦ ⟨P, Set.mem_univ P⟩, fun ⟨P, _⟩ ↦ ⟨P⟩⟩
  rw [huniv, ← hull_bot, hull_nonempty_iff, ← not_iff_not, not_not,
    not_nontrivial_iff_subsingleton]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ eq_top_iff.mpr fun x _ ↦
    (TwoSidedIdeal.mem_bot R).mpr (Subsingleton.elim x 0)⟩
  have hx : x = 0 := (TwoSidedIdeal.mem_bot R).mp (h.symm ▸ TwoSidedIdeal.mem_top R)
  have hy : y = 0 := (TwoSidedIdeal.mem_bot R).mp (h.symm ▸ TwoSidedIdeal.mem_top R)
  exact hx.trans hy.symm

/-- Over any nontrivial unital ring `R`, `Prim(R)` is nonempty. -/
scoped instance instNonempty [Nontrivial R] : Nonempty (TauCeti.PrimitiveSpectrum R) :=
  nonempty_iff_nontrivial.mpr ‹_›

/-- Over a subsingleton ring `R`, `Prim(R)` is empty. -/
scoped instance instIsEmpty [Subsingleton R] : IsEmpty (TauCeti.PrimitiveSpectrum R) := by
  rw [← not_nonempty_iff, nonempty_iff_nontrivial]
  exact not_nontrivial R

/-- Every open subset of `Prim(R)` is the complement `(hull I)ᶜ` of the hull of a two-sided ideal
`I : TwoSidedIdeal R`. -/
theorem isOpen_iff_exists_twoSidedIdeal {U : Set (TauCeti.PrimitiveSpectrum R)} :
    IsOpen U ↔ ∃ I : TwoSidedIdeal R, U = (TauCeti.PrimitiveSpectrum.hull I)ᶜ := by
  rw [← isClosed_compl_iff, TauCeti.PrimitiveSpectrum.isClosed_iff]
  exact ⟨fun ⟨I, hI⟩ ↦ ⟨I, by rw [hI, compl_compl]⟩,
    fun ⟨I, hI⟩ ↦ ⟨I, by rw [hI, compl_compl]⟩⟩

/-- The *basic primitive open* `basicOpen a` ($D_{\mathrm{prim}}(a)$) associated to `a : R`,
consisting of all primitive two-sided ideals `P ∈ Prim(R)` with `a ∉ P.asTwoSidedIdeal`. -/
def basicOpen (a : R) : TopologicalSpace.Opens (TauCeti.PrimitiveSpectrum R) where
  carrier := {P : TauCeti.PrimitiveSpectrum R | a ∉ P.asTwoSidedIdeal}
  is_open' := by
    have heq : {P : TauCeti.PrimitiveSpectrum R | a ∉ P.asTwoSidedIdeal} =
        (TauCeti.PrimitiveSpectrum.hull (TwoSidedIdeal.span ({a} : Set R)))ᶜ := by
      ext P
      simp [TwoSidedIdeal.span_le]
    rw [heq]
    exact (isClosed_hull _).isOpen_compl

/-- Definitional expansion of `PrimitiveSpectrum.basicOpen`. -/
theorem basicOpen_def (a : R) :
    (basicOpen a : Set (TauCeti.PrimitiveSpectrum R)) =
      {P : TauCeti.PrimitiveSpectrum R | a ∉ P.asTwoSidedIdeal} := by
  rfl

/-- A primitive ideal `P` belongs to `basicOpen a` if and only if `a ∉ P.asTwoSidedIdeal`. -/
@[simp, grind =]
theorem mem_basicOpen {a : R} {P : TauCeti.PrimitiveSpectrum R} :
    P ∈ basicOpen a ↔ a ∉ P.asTwoSidedIdeal :=
  Iff.rfl

/-- As a subset of `Prim(R)`, `basicOpen a` is the complement of `hull (TwoSidedIdeal.span {a})`. -/
theorem coe_basicOpen_eq_compl_hull_span (a : R) :
    (basicOpen a : Set (TauCeti.PrimitiveSpectrum R)) =
      (TauCeti.PrimitiveSpectrum.hull (TwoSidedIdeal.span ({a} : Set R)))ᶜ := by
  ext P
  simp [TwoSidedIdeal.span_le]

/-- `basicOpen 1` is the whole primitive spectrum `⊤`. -/
@[simp]
theorem basicOpen_one : PrimitiveSpectrum.basicOpen (1 : R) = ⊤ := by
  ext P
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rw [SetLike.mem_coe, mem_basicOpen]
  intro h1
  exact P.isPrimitive.ne_top
    (P.asTwoSidedIdeal.asIdeal.eq_top_of_isUnit_mem (TwoSidedIdeal.mem_asIdeal.mpr h1) isUnit_one)

/-- `basicOpen 0` is the empty open `⊥`. -/
@[simp]
theorem basicOpen_zero : PrimitiveSpectrum.basicOpen (0 : R) = ⊥ := by
  ext P
  refine ⟨fun h0 ↦ ?_, False.elim⟩
  exact False.elim (mem_basicOpen.mp h0 P.asTwoSidedIdeal.zero_mem)

/-- Two-sided ideal absorption implies `basicOpen (a * b) ⊆ basicOpen a ∩ basicOpen b` (at the
`Opens` level, `basicOpen (a * b) ≤ basicOpen a ⊓ basicOpen b`). -/
theorem basicOpen_mul_subset_inter (a b : R) :
    (basicOpen (a * b) : Set (TauCeti.PrimitiveSpectrum R)) ⊆
      (basicOpen a : Set (TauCeti.PrimitiveSpectrum R)) ∩ basicOpen b := by
  intro P hP
  rw [SetLike.mem_coe, mem_basicOpen] at hP
  exact ⟨fun ha ↦ hP (P.asTwoSidedIdeal.mul_mem_right a b ha),
    fun hb ↦ hP (P.asTwoSidedIdeal.mul_mem_left a b hb)⟩

/-- Order-level formulation of `basicOpen_mul_subset_inter`. -/
theorem basicOpen_mul_le_inf (a b : R) :
    basicOpen (a * b) ≤ basicOpen a ⊓ basicOpen b :=
  basicOpen_mul_subset_inter a b

/-- The complement of `hull I` is the union of `basicOpen a` over all `a ∈ I`. -/
theorem compl_hull_eq_biUnion_basicOpen (I : TwoSidedIdeal R) :
    (TauCeti.PrimitiveSpectrum.hull I)ᶜ =
      ⋃ a ∈ (I : Set R), (basicOpen a : Set (TauCeti.PrimitiveSpectrum R)) := by
  ext P
  simp only [Set.mem_compl_iff, mem_hull, Set.mem_iUnion, SetLike.mem_coe, mem_basicOpen]
  exact ⟨fun h ↦ by by_contra! hle; exact h hle, fun ⟨a, haI, haP⟩ hle ↦ haP (hle haI)⟩

/-- The distinguished hull-complement opens `{basicOpen a | a : R}` directly form an open
topological basis of `Prim(R)`. -/
theorem isTopologicalBasis_basic_opens :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun a : R ↦ (basicOpen a : Set (TauCeti.PrimitiveSpectrum R))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact (basicOpen a).isOpen
  · intro P U hPU hU
    obtain ⟨I, rfl⟩ := isOpen_iff_exists_twoSidedIdeal.mp hU
    rw [compl_hull_eq_biUnion_basicOpen] at hPU ⊢
    obtain ⟨a, haI, hPa⟩ := Set.mem_iUnion₂.mp hPU
    refine ⟨basicOpen a, ⟨a, rfl⟩, hPa, ?_⟩
    intro Q hQ
    exact Set.mem_iUnion₂.mpr ⟨a, haI, hQ⟩

/-- **Unconditional quasi-compactness**: the primitive spectrum `Prim(R)` is a `CompactSpace` for
every associative unital ring `R`. -/
scoped instance instCompactSpace : CompactSpace (TauCeti.PrimitiveSpectrum R) := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subfamily_closed]
  intro ι Z hZ hEmpty
  rw [Set.univ_disjoint] at hEmpty
  choose I hI using fun i ↦ (TauCeti.PrimitiveSpectrum.isClosed_iff (Z i)).mp (hZ i)
  have hhull : TauCeti.PrimitiveSpectrum.hull (⨆ i, I i) = ∅ := by
    rw [TauCeti.PrimitiveSpectrum.hull_iSup, Set.iInter_congr hI, hEmpty]
  have htop : (⨆ i, I i) = ⊤ := hull_eq_empty_iff.mp hhull
  have h1 : (1 : R) ∈ ⨆ i, I i := htop ▸ TwoSidedIdeal.mem_top R
  have hspan : (⨆ i, I i) = TwoSidedIdeal.span (⋃ i, (I i : Set R)) := by
    refine le_antisymm
      (iSup_le fun i x hx ↦ TwoSidedIdeal.subset_span (Set.mem_iUnion.mpr ⟨i, hx⟩)) ?_
    rw [TwoSidedIdeal.span_le]
    exact Set.iUnion_subset fun i x hx ↦ (le_iSup I i : I i ≤ _) hx
  rw [hspan] at h1
  have hex : ∀ x ∈ TwoSidedIdeal.span (⋃ i, (I i : Set R)),
      ∃ u : Finset ι, x ∈ ⨆ i ∈ u, I i := by
    classical
    intro x hx
    refine TwoSidedIdeal.span_induction (s := ⋃ i, (I i : Set R))
      (p := fun y _ ↦ ∃ u : Finset ι, y ∈ ⨆ i ∈ u, I i)
      (fun y hy ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact ⟨{i}, by simpa using hi⟩)
      ⟨∅, (⨆ i ∈ (∅ : Finset ι), I i).zero_mem⟩
      (fun y z _ _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u ∪ v, by
        have hle₁ : (⨆ i ∈ u, I i) ≤ ⨆ i ∈ u ∪ v, I i :=
          biSup_mono (Finset.subset_union_left (s₁ := u) (s₂ := v))
        have hle₂ : (⨆ i ∈ v, I i) ≤ ⨆ i ∈ u ∪ v, I i :=
          biSup_mono (Finset.subset_union_right (s₁ := u) (s₂ := v))
        exact (⨆ i ∈ u ∪ v, I i).add_mem (hle₁ hu) (hle₂ hv)⟩)
      (fun y _ ⟨u, hu⟩ ↦ ⟨u, (⨆ i ∈ u, I i).neg_mem hu⟩)
      (fun a y _ ⟨u, hu⟩ ↦ ⟨u, (⨆ i ∈ u, I i).mul_mem_left a y hu⟩)
      (fun b y _ ⟨u, hu⟩ ↦ ⟨u, (⨆ i ∈ u, I i).mul_mem_right y b hu⟩) hx
  obtain ⟨u, hu1⟩ := hex 1 h1
  refine ⟨u, ?_⟩
  rw [Set.univ_disjoint]
  have hutop : (⨆ i ∈ u, I i) = ⊤ := (TwoSidedIdeal.one_mem_iff _).mp hu1
  have hhull_u : TauCeti.PrimitiveSpectrum.hull (⨆ i ∈ u, I i) = ∅ := hull_eq_empty_iff.mpr hutop
  simpa only [TauCeti.PrimitiveSpectrum.hull_iSup, hI] using hhull_u

/-- Every closed hull `hull I` in `Prim(R)` is quasi-compact. -/
theorem isCompact_hull (I : TwoSidedIdeal R) : IsCompact (TauCeti.PrimitiveSpectrum.hull I) :=
  (isClosed_hull I).isCompact

/-- **Jacobson density criterion**: a subset `s ⊆ Prim(R)` is dense in `Prim(R)` if and only if
`kernel s = (Ring.jacobson R).toTwoSided`. -/
theorem dense_iff_kernel_eq_jacobson {s : Set (TauCeti.PrimitiveSpectrum R)} :
    Dense s ↔ TauCeti.PrimitiveSpectrum.kernel s = (Ring.jacobson R).toTwoSided := by
  rw [dense_iff_closure_eq, closure_eq_hull_kernel, ← Set.univ_subset_iff,
    subset_hull_iff_le_kernel, kernel_univ]
  refine ⟨fun h ↦ le_antisymm h ?_, fun h ↦ h.le⟩
  rw [← kernel_univ]
  exact kernel_anti_mono (Set.subset_univ s)

/-- When `Ring.jacobson R = ⊥`, a subset `s ⊆ Prim(R)` is dense if and only if `kernel s = ⊥`. -/
theorem dense_iff_kernel_eq_bot_of_jacobson_eq_bot (hJ : Ring.jacobson R = ⊥)
    {s : Set (TauCeti.PrimitiveSpectrum R)} :
    Dense s ↔ TauCeti.PrimitiveSpectrum.kernel s = ⊥ := by
  rw [dense_iff_kernel_eq_jacobson]
  have hbot : (Ring.jacobson R).toTwoSided = ⊥ :=
    TwoSidedIdeal.asIdeal_injective (by simp [hJ])
  rw [hbot]

/-- A basic primitive open `basicOpen a` is empty (`= ⊥`) if and only if `a ∈ Ring.jacobson R`. -/
@[simp, grind =]
theorem basicOpen_eq_bot_iff {a : R} : basicOpen a = ⊥ ↔ a ∈ Ring.jacobson R := by
  rw [← SetLike.coe_set_eq, TopologicalSpace.Opens.coe_bot, coe_basicOpen_eq_compl_hull_span,
    Set.compl_empty_iff, ← Set.univ_subset_iff, subset_hull_iff_le_kernel, kernel_univ,
    TwoSidedIdeal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_toTwoSided]

/-- Carrier-set formulation of `basicOpen_eq_bot_iff`. -/
theorem coe_basicOpen_eq_empty_iff {a : R} :
    (basicOpen a : Set (TauCeti.PrimitiveSpectrum R)) = ∅ ↔ a ∈ Ring.jacobson R := by
  rw [← TopologicalSpace.Opens.coe_bot, SetLike.coe_set_eq, basicOpen_eq_bot_iff]

end Ring

end PrimitiveSpectrum

/-! ### 2. Surjective closed embeddings, commutative collapse, and Morita matrix invariance -/

section SurjectivePullback

/-- Along a surjective unital ring homomorphism `f : R →+* S`, two-sided ideal pullback `comap f`
preserves and reflects primitivity (`Ideal.IsPrimitive`). -/
theorem TwoSidedIdeal.comap_isPrimitive_iff_of_surjective {R S : Type*} [Ring R] [Ring S]
    {f : R →+* S} (hf : Function.Surjective f) {Q : TwoSidedIdeal S} :
    (Q.comap f).asIdeal.IsPrimitive ↔ Q.asIdeal.IsPrimitive := by
  rw [← TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive,
    ← TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive]
  let g : R →ₙ+* S ⧸ Q := (TwoSidedIdeal.Quotient.mk Q).comp (f : R →ₙ+* S)
  have hg : Function.Surjective g := (TwoSidedIdeal.Quotient.mk_surjective Q).comp hf
  have hker : TwoSidedIdeal.ker g = Q.comap f := by
    ext r
    rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_comap]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem
  let e : R ⧸ Q.comap f ≃+* S ⧸ Q :=
    (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
      (TwoSidedIdeal.quotientKerEquivOfSurjective g hg)
  exact e.isLeftPrimitiveRing_iff

namespace PrimitiveSpectrum

variable {R S : Type*} [Ring R] [Ring S]

/-- Contravariant pullback `Prim(S) → Prim(R)` along a surjective ring homomorphism `f : R →+* S`,
sending `Q ∈ Prim(S)` to `Q.asTwoSidedIdeal.comap f`. -/
def comapOfSurjective (f : R →+* S) (hf : Function.Surjective f)
    (Q : TauCeti.PrimitiveSpectrum S) : TauCeti.PrimitiveSpectrum R :=
  ⟨Q.asTwoSidedIdeal.comap f,
    (TwoSidedIdeal.comap_isPrimitive_iff_of_surjective hf).mpr Q.isPrimitive⟩

/-- Definitional expansion of `PrimitiveSpectrum.comapOfSurjective`. -/
theorem comapOfSurjective_def (f : R →+* S) (hf : Function.Surjective f)
    (Q : TauCeti.PrimitiveSpectrum S) :
    comapOfSurjective f hf Q =
      ⟨Q.asTwoSidedIdeal.comap f,
        (TwoSidedIdeal.comap_isPrimitive_iff_of_surjective hf).mpr Q.isPrimitive⟩ := by
  rfl

/-- Underlying two-sided ideal of `comapOfSurjective f hf Q` is `Q.asTwoSidedIdeal.comap f`. -/
@[simp, grind =]
theorem comapOfSurjective_asTwoSidedIdeal (f : R →+* S) (hf : Function.Surjective f)
    (Q : TauCeti.PrimitiveSpectrum S) :
    (comapOfSurjective f hf Q).asTwoSidedIdeal = Q.asTwoSidedIdeal.comap f := by
  rfl

/-- `comapOfSurjective f hf` is injective for any surjective ring homomorphism `f : R →+* S`. -/
theorem comapOfSurjective_injective (f : R →+* S) (hf : Function.Surjective f) :
    Function.Injective (comapOfSurjective f hf) := by
  intro Q₁ Q₂ h
  apply ext
  have h' : Q₁.asTwoSidedIdeal.comap f = Q₂.asTwoSidedIdeal.comap f :=
    congrArg asTwoSidedIdeal h
  rw [← TwoSidedIdeal.map_comap_of_surjective f hf Q₁.asTwoSidedIdeal,
    ← TwoSidedIdeal.map_comap_of_surjective f hf Q₂.asTwoSidedIdeal, h']

/-- Preimage of `hull I` along `comapOfSurjective f hf` is `hull (I.map f)`. -/
@[simp]
theorem preimage_comapOfSurjective_hull (f : R →+* S) (hf : Function.Surjective f)
    (I : TwoSidedIdeal R) :
    comapOfSurjective f hf ⁻¹' TauCeti.PrimitiveSpectrum.hull I =
      TauCeti.PrimitiveSpectrum.hull (I.map f) := by
  ext Q
  simp only [Set.mem_preimage, mem_hull, comapOfSurjective_asTwoSidedIdeal]
  rw [TwoSidedIdeal.map, TwoSidedIdeal.span_le, Set.image_subset_iff]
  exact ⟨fun h x hx ↦ (TwoSidedIdeal.mem_comap f).mp (h hx),
    fun h x hx ↦ (TwoSidedIdeal.mem_comap f).mpr (h hx)⟩

/-- Preimage of `basicOpen a` along `comapOfSurjective f hf` is `basicOpen (f a)`. -/
@[simp]
theorem preimage_comapOfSurjective_basicOpen (f : R →+* S) (hf : Function.Surjective f)
    (a : R) :
    comapOfSurjective f hf ⁻¹' (basicOpen a : Set (TauCeti.PrimitiveSpectrum R)) =
      basicOpen (f a) := by
  ext Q
  simp [TwoSidedIdeal.mem_comap]

/-- Image of `hull K` under `comapOfSurjective f hf` is `hull (K.comap f)`. -/
@[simp]
theorem image_comapOfSurjective_hull (f : R →+* S) (hf : Function.Surjective f)
    (K : TwoSidedIdeal S) :
    comapOfSurjective f hf '' TauCeti.PrimitiveSpectrum.hull K =
      TauCeti.PrimitiveSpectrum.hull (K.comap f) := by
  ext P
  simp only [Set.mem_image, mem_hull]
  refine ⟨?_, fun hKP ↦ ?_⟩
  · rintro ⟨Q, hKQ, rfl⟩
    exact TwoSidedIdeal.comap_le_comap f hKQ
  · have hker : TwoSidedIdeal.ker f ≤ P.asTwoSidedIdeal := by
      rw [← TwoSidedIdeal.comap_bot_eq_ker f]
      exact (TwoSidedIdeal.comap_le_comap f bot_le).trans hKP
    have hPeq : (P.asTwoSidedIdeal.map f).comap f = P.asTwoSidedIdeal :=
      TwoSidedIdeal.comap_map_eq_self_of_ker_le f hf hker
    have hQprim : (P.asTwoSidedIdeal.map f).asIdeal.IsPrimitive :=
      (TwoSidedIdeal.comap_isPrimitive_iff_of_surjective hf).mp (hPeq.symm ▸ P.isPrimitive)
    refine ⟨⟨P.asTwoSidedIdeal.map f, hQprim⟩, ?_, ext hPeq⟩
    rw [← TwoSidedIdeal.map_comap_of_surjective f hf K]
    exact TwoSidedIdeal.map_mono f hKP

/-- The range of `comapOfSurjective f hf` equals `hull (TwoSidedIdeal.ker f)`. -/
@[simp]
theorem range_comapOfSurjective (f : R →+* S) (hf : Function.Surjective f) :
    Set.range (comapOfSurjective f hf) = TauCeti.PrimitiveSpectrum.hull (TwoSidedIdeal.ker f) := by
  rw [← Set.image_univ, ← hull_bot, image_comapOfSurjective_hull f hf,
    TwoSidedIdeal.comap_bot_eq_ker]

/-- `comapOfSurjective f hf` is continuous. -/
@[fun_prop]
theorem continuous_comapOfSurjective (f : R →+* S) (hf : Function.Surjective f) :
    Continuous (comapOfSurjective f hf) := by
  rw [continuous_iff_isClosed]
  intro Z hZ
  obtain ⟨I, rfl⟩ := (TauCeti.PrimitiveSpectrum.isClosed_iff Z).mp hZ
  rw [preimage_comapOfSurjective_hull]
  exact isClosed_hull _

/-- Pullback along a surjective unital ring homomorphism `f : R →+* S` defines a closed topological
embedding `Prim(S) ↪ Prim(R)` with range `hull (TwoSidedIdeal.ker f)`. -/
theorem isClosedEmbedding_comapOfSurjective (f : R →+* S) (hf : Function.Surjective f) :
    Topology.IsClosedEmbedding (comapOfSurjective f hf) := by
  refine .of_continuous_injective_isClosedMap (continuous_comapOfSurjective f hf)
    (comapOfSurjective_injective f hf) fun Z hZ ↦ ?_
  obtain ⟨K, rfl⟩ := (TauCeti.PrimitiveSpectrum.isClosed_iff Z).mp hZ
  rw [image_comapOfSurjective_hull]
  exact isClosed_hull _

/-- Canonical homeomorphism `Prim(R ⧸ I) ≃ₜ hull I` induced by pullback along
`TwoSidedIdeal.Quotient.mkRingHom I`. -/
noncomputable def quotientHomeomorphHull (I : TwoSidedIdeal R) :
    TauCeti.PrimitiveSpectrum (R ⧸ I) ≃ₜ TauCeti.PrimitiveSpectrum.hull I :=
  (isClosedEmbedding_comapOfSurjective (TwoSidedIdeal.Quotient.mkRingHom I)
    (TwoSidedIdeal.Quotient.coe_mkRingHom I ▸
      TwoSidedIdeal.Quotient.mk_surjective I)).isEmbedding.toHomeomorph.trans <|
    Homeomorph.setCongr <| by
      rw [range_comapOfSurjective]
      congr 1
      ext r
      rw [TwoSidedIdeal.mem_ker]
      have happ : TwoSidedIdeal.Quotient.mkRingHom I r = TwoSidedIdeal.Quotient.mk I r :=
        congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom I) r
      rw [happ, TwoSidedIdeal.Quotient.eq_zero_iff_mem]

/-- Evaluating `quotientHomeomorphHull I` recovers pullback along
`TwoSidedIdeal.Quotient.mkRingHom I`. -/
@[simp, grind =]
theorem quotientHomeomorphHull_apply_coe (I : TwoSidedIdeal R)
    (Q : TauCeti.PrimitiveSpectrum (R ⧸ I)) :
    (quotientHomeomorphHull I Q : TauCeti.PrimitiveSpectrum R) =
      comapOfSurjective (TwoSidedIdeal.Quotient.mkRingHom I)
        ((TwoSidedIdeal.Quotient.coe_mkRingHom I ▸ TwoSidedIdeal.Quotient.mk_surjective I)) Q := by
  simp only [quotientHomeomorphHull, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  rfl

/-- Underlying two-sided ideal of `quotientHomeomorphHull I Q`. -/
@[grind =]
theorem quotientHomeomorphHull_apply_asTwoSidedIdeal (I : TwoSidedIdeal R)
    (Q : TauCeti.PrimitiveSpectrum (R ⧸ I)) :
    (quotientHomeomorphHull I Q : TauCeti.PrimitiveSpectrum R).asTwoSidedIdeal =
      Q.asTwoSidedIdeal.comap (TwoSidedIdeal.Quotient.mkRingHom I) := by
  rw [quotientHomeomorphHull_apply_coe, comapOfSurjective_asTwoSidedIdeal]

end PrimitiveSpectrum

end SurjectivePullback

section CommutativeAndMorita

namespace PrimitiveSpectrum

/-- **Commutative collapse**: over a commutative ring `R`, `P ↦ P.asTwoSidedIdeal.asIdeal` defines
a canonical homeomorphism `TauCeti.PrimitiveSpectrum R ≃ₜ MaximalSpectrum R`. -/
def homeomorphMaximalSpectrum (R : Type*) [CommRing R] :
    TauCeti.PrimitiveSpectrum R ≃ₜ MaximalSpectrum R where
  toFun P := ⟨P.asTwoSidedIdeal.asIdeal,
    (Ideal.isPrimitive_iff_isMaximal P.asTwoSidedIdeal.asIdeal).mp P.isPrimitive⟩
  invFun m := ⟨m.asIdeal.toTwoSided, by
    rw [Ideal.asIdeal_toTwoSided, Ideal.isPrimitive_iff_isMaximal]
    exact m.isMaximal⟩
  left_inv P := ext (Ideal.toTwoSided_asIdeal P.asTwoSidedIdeal)
  right_inv m := MaximalSpectrum.ext (Ideal.asIdeal_toTwoSided m.asIdeal)
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    rw [isClosed_induced_iff] at hZ
    obtain ⟨W, hW, rfl⟩ := hZ
    obtain ⟨I, rfl⟩ := (_root_.PrimeSpectrum.isClosed_iff_zeroLocus_ideal W).mp hW
    have hpre : (fun P : TauCeti.PrimitiveSpectrum R ↦
        (⟨P.asTwoSidedIdeal.asIdeal,
          (Ideal.isPrimitive_iff_isMaximal P.asTwoSidedIdeal.asIdeal).mp P.isPrimitive⟩ :
          MaximalSpectrum R)) ⁻¹'
        (MaximalSpectrum.toPrimeSpectrum ⁻¹' _root_.PrimeSpectrum.zeroLocus (I : Set R)) =
        TauCeti.PrimitiveSpectrum.hull I.toTwoSided := by
      ext P
      simp only [Set.mem_preimage, _root_.PrimeSpectrum.mem_zeroLocus, mem_hull,
        SetLike.coe_subset_coe]
      exact ⟨fun h x hx ↦ TwoSidedIdeal.mem_asIdeal.mp (h (Ideal.mem_toTwoSided.mp hx)),
        fun h x hx ↦ TwoSidedIdeal.mem_asIdeal.mpr (h (Ideal.mem_toTwoSided.mpr hx))⟩
    rw [hpre]
    exact isClosed_hull _
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨I, rfl⟩ := (TauCeti.PrimitiveSpectrum.isClosed_iff Z).mp hZ
    rw [isClosed_induced_iff]
    refine ⟨_root_.PrimeSpectrum.zeroLocus (I.asIdeal : Set R),
      _root_.PrimeSpectrum.isClosed_zeroLocus _, ?_⟩
    ext m
    simp only [Set.mem_preimage, _root_.PrimeSpectrum.mem_zeroLocus, mem_hull,
      SetLike.coe_subset_coe]
    have hm : m.toPrimeSpectrum.asIdeal = m.asIdeal := rfl
    rw [hm]
    exact ⟨fun h x hx ↦ Ideal.mem_toTwoSided.mpr (h (TwoSidedIdeal.mem_asIdeal.mpr hx)),
      fun h x hx ↦ Ideal.mem_toTwoSided.mp (h (TwoSidedIdeal.mem_asIdeal.mp hx))⟩

/-- Underlying maximal ideal of `homeomorphMaximalSpectrum R P` is `P.asTwoSidedIdeal.asIdeal`. -/
@[simp, grind =]
theorem homeomorphMaximalSpectrum_apply_asIdeal {R : Type*} [CommRing R]
    (P : TauCeti.PrimitiveSpectrum R) :
    (homeomorphMaximalSpectrum R P).asIdeal = P.asTwoSidedIdeal.asIdeal := by
  simp only [homeomorphMaximalSpectrum, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]

/-- Underlying two-sided ideal of `(homeomorphMaximalSpectrum R).symm m` is `m.asIdeal.toTwoSided`.
-/
@[simp, grind =]
theorem homeomorphMaximalSpectrum_symm_apply_asTwoSidedIdeal {R : Type*} [CommRing R]
    (m : MaximalSpectrum R) :
    ((homeomorphMaximalSpectrum R).symm m).asTwoSidedIdeal = m.asIdeal.toTwoSided := by
  simp only [homeomorphMaximalSpectrum, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk]

end PrimitiveSpectrum

/-- **Morita matrix invariance of primitive two-sided ideals**: for any unital ring `R` and nonempty
finite index type `n`, `I.matrix n` is primitive in `Matrix n n R` if and only if `I` is primitive
in `R`. -/
theorem TwoSidedIdeal.matrix_isPrimitive_iff {R : Type*} [Ring R] (n : Type*) [Fintype n]
    [DecidableEq n] [Nonempty n] {I : TwoSidedIdeal R} :
    (I.matrix n).asIdeal.IsPrimitive ↔ I.asIdeal.IsPrimitive := by
  rw [← TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive,
    ← TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive]
  let φ : Matrix n n R →+* Matrix n n (R ⧸ I) :=
    (TwoSidedIdeal.Quotient.mkRingHom I).mapMatrix
  have hφ : Function.Surjective φ := by
    intro M
    choose A hA using fun i j ↦ TwoSidedIdeal.Quotient.mk_surjective I (M i j)
    refine ⟨Matrix.of A, ?_⟩
    ext i j
    simp [φ, hA i j]
  have hker : TwoSidedIdeal.ker (φ : Matrix n n R →ₙ+* Matrix n n (R ⧸ I)) = I.matrix n := by
    ext M
    rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_matrix]
    change φ M = 0 ↔ ∀ i j, M i j ∈ I
    rw [← Matrix.ext_iff]
    simp [φ]
  let e : Matrix n n R ⧸ I.matrix n ≃+* Matrix n n (R ⧸ I) :=
    (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
      (TwoSidedIdeal.quotientKerEquivOfSurjective (φ : Matrix n n R →ₙ+* Matrix n n (R ⧸ I)) hφ)
  exact e.isLeftPrimitiveRing_iff.trans (Matrix.isLeftPrimitiveRing_iff (R ⧸ I) n)

namespace PrimitiveSpectrum

/-- **Morita matrix invariance of the primitive spectrum**: for any unital ring `R` and nonempty
finite index type `n`, `P ↦ P.asTwoSidedIdeal.matrix n` defines a canonical homeomorphism
`TauCeti.PrimitiveSpectrum R ≃ₜ TauCeti.PrimitiveSpectrum (Matrix n n R)`. -/
def homeomorphMatrix (R : Type*) [Ring R] (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    TauCeti.PrimitiveSpectrum R ≃ₜ TauCeti.PrimitiveSpectrum (Matrix n n R) :=
  let e : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R) := TwoSidedIdeal.orderIsoMatrix
  { toFun := fun P ↦ ⟨P.asTwoSidedIdeal.matrix n,
      (TwoSidedIdeal.matrix_isPrimitive_iff n).mpr P.isPrimitive⟩
    invFun := fun Q ↦ ⟨e.symm Q.asTwoSidedIdeal,
      (TwoSidedIdeal.matrix_isPrimitive_iff n).mp (by
        change (e (e.symm Q.asTwoSidedIdeal)).asIdeal.IsPrimitive
        rw [e.apply_symm_apply]
        exact Q.isPrimitive)⟩
    left_inv := fun P ↦ ext (e.symm_apply_apply P.asTwoSidedIdeal)
    right_inv := fun Q ↦ ext (e.apply_symm_apply Q.asTwoSidedIdeal)
    continuous_toFun := by
      rw [continuous_iff_isClosed]
      intro Z hZ
      obtain ⟨K, rfl⟩ := (TauCeti.PrimitiveSpectrum.isClosed_iff Z).mp hZ
      have hpre : (fun P : TauCeti.PrimitiveSpectrum R ↦
          (⟨P.asTwoSidedIdeal.matrix n,
            (TwoSidedIdeal.matrix_isPrimitive_iff n).mpr P.isPrimitive⟩ :
            TauCeti.PrimitiveSpectrum (Matrix n n R))) ⁻¹'
          TauCeti.PrimitiveSpectrum.hull K = TauCeti.PrimitiveSpectrum.hull (e.symm K) := by
        ext P
        simp only [Set.mem_preimage, mem_hull]
        exact e.symm_apply_le.symm
      rw [hpre]
      exact isClosed_hull _
    continuous_invFun := by
      rw [continuous_iff_isClosed]
      intro Z hZ
      obtain ⟨I, rfl⟩ := (TauCeti.PrimitiveSpectrum.isClosed_iff Z).mp hZ
      have hpre : (fun Q : TauCeti.PrimitiveSpectrum (Matrix n n R) ↦
          (⟨e.symm Q.asTwoSidedIdeal,
            (TwoSidedIdeal.matrix_isPrimitive_iff n).mp (by
              change (e (e.symm Q.asTwoSidedIdeal)).asIdeal.IsPrimitive
              rw [e.apply_symm_apply]
              exact Q.isPrimitive)⟩ : TauCeti.PrimitiveSpectrum R)) ⁻¹'
          TauCeti.PrimitiveSpectrum.hull I =
          TauCeti.PrimitiveSpectrum.hull (I.matrix n) := by
        ext Q
        simp only [Set.mem_preimage, mem_hull]
        exact e.le_symm_apply
      rw [hpre]
      exact isClosed_hull _ }

/-- Underlying two-sided ideal of `homeomorphMatrix R n P` is `P.asTwoSidedIdeal.matrix n`. -/
@[simp, grind =]
theorem homeomorphMatrix_apply_asTwoSidedIdeal {R : Type*} [Ring R] (n : Type*) [Fintype n]
    [DecidableEq n] [Nonempty n] (P : TauCeti.PrimitiveSpectrum R) :
    (homeomorphMatrix R n P).asTwoSidedIdeal = P.asTwoSidedIdeal.matrix n := by
  simp only [homeomorphMatrix, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]

/-- Underlying two-sided ideal of `(homeomorphMatrix R n).symm Q` is
`TwoSidedIdeal.equivMatrix.symm Q.asTwoSidedIdeal`. -/
@[simp, grind =]
theorem homeomorphMatrix_symm_apply_asTwoSidedIdeal {R : Type*} [Ring R] (n : Type*) [Fintype n]
    [DecidableEq n] [Nonempty n] (Q : TauCeti.PrimitiveSpectrum (Matrix n n R)) :
    ((homeomorphMatrix R n).symm Q).asTwoSidedIdeal =
      TwoSidedIdeal.equivMatrix.symm Q.asTwoSidedIdeal := by
  simp only [homeomorphMatrix, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk]
  rfl

/-- Applying `(homeomorphMatrix R n).symm` to the matrix ideal of `P` recovers `P`. -/
@[simp, grind =]
theorem homeomorphMatrix_symm_apply_matrix {R : Type*} [Ring R] (n : Type*) [Fintype n]
    [DecidableEq n] [Nonempty n] (P : TauCeti.PrimitiveSpectrum R) :
    (homeomorphMatrix R n).symm
        ⟨P.asTwoSidedIdeal.matrix n,
          (TwoSidedIdeal.matrix_isPrimitive_iff n).mpr P.isPrimitive⟩ = P := by
  have heq : (⟨P.asTwoSidedIdeal.matrix n,
      (TwoSidedIdeal.matrix_isPrimitive_iff n).mpr P.isPrimitive⟩ :
        TauCeti.PrimitiveSpectrum (Matrix n n R)) = homeomorphMatrix R n P :=
    ext (homeomorphMatrix_apply_asTwoSidedIdeal n P).symm
  rw [heq, Homeomorph.symm_apply_apply]

end PrimitiveSpectrum

end CommutativeAndMorita

/-! ### 3. Non-sobriety and non-`T₁` witnesses on `ℤ`, `M₂(ℤ)`, and `End_ℚ(ℚ^(ℕ))` -/

namespace PrimitiveSpectrum

section Witnesses

/-- Over any commutative ring `R`, `Prim(R)` is a `T₁` space via `homeomorphMaximalSpectrum R`. -/
scoped instance instT1SpaceOfCommRing (R : Type*) [CommRing R] :
    T1Space (TauCeti.PrimitiveSpectrum R) :=
  (homeomorphMaximalSpectrum R).symm.t1Space

/-- `Prim(ℤ)` is a `T₁` topological space. -/
scoped instance instT1SpaceInt : T1Space (TauCeti.PrimitiveSpectrum ℤ) :=
  inferInstance

/-- `Prim(ℤ)` is `[Nontrivial]`, witnessed by `(2)` and `(3)`. -/
scoped instance instNontrivialInt : Nontrivial (TauCeti.PrimitiveSpectrum ℤ) := by
  let p₂ : MaximalSpectrum ℤ :=
    ⟨Ideal.span {(2 : ℤ)}, PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible⟩
  let p₃ : MaximalSpectrum ℤ :=
    ⟨Ideal.span {(3 : ℤ)}, PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible⟩
  refine ⟨⟨(homeomorphMaximalSpectrum ℤ).symm p₂, (homeomorphMaximalSpectrum ℤ).symm p₃, ?_⟩⟩
  intro hEq
  have hp : p₂ = p₃ := (homeomorphMaximalSpectrum ℤ).symm.injective hEq
  have h2mem : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} := by
    have : (2 : ℤ) ∈ p₂.asIdeal := Ideal.mem_span_singleton_self 2
    rwa [congrArg MaximalSpectrum.asIdeal hp] at this
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2mem
  omega

/-- `Prim(ℤ)` is an irreducible topological space: `Ring.jacobson ℤ = ⊥` and `ℤ` is a domain, so no
two proper closed hulls cover `Prim(ℤ)`. -/
scoped instance instIrreducibleSpaceInt : IrreducibleSpace (TauCeti.PrimitiveSpectrum ℤ) where
  isPreirreducible_univ := by
    intro U V hU hV ⟨P₁, _, hP₁⟩ ⟨P₂, _, hP₂⟩
    obtain ⟨I, hI⟩ := (TauCeti.PrimitiveSpectrum.isClosed_iff Uᶜ).mp hU.isClosed_compl
    obtain ⟨J, hJ⟩ := (TauCeti.PrimitiveSpectrum.isClosed_iff Vᶜ).mp hV.isClosed_compl
    by_contra hdisj
    have hcov : TauCeti.PrimitiveSpectrum.hull (I ⊓ J) = Set.univ := by
      rw [TauCeti.PrimitiveSpectrum.hull_inf, hI, hJ, ← Set.compl_inter]
      ext Q
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_univ, iff_true]
      exact fun hQUV ↦ hdisj ⟨Q, Set.mem_univ Q, hQUV⟩
    have hle : I ⊓ J ≤ (Ring.jacobson ℤ).toTwoSided := by
      rw [← kernel_univ, ← subset_hull_iff_le_kernel, hcov]
    have hbot : I ⊓ J = ⊥ := by
      refine le_bot_iff.mp fun x hx ↦ ?_
      have hx' : x ∈ Ring.jacobson ℤ := Ideal.mem_toTwoSided.mp (hle hx)
      rw [Int.jacobson_eq_bot, Submodule.mem_bot] at hx'
      exact (TwoSidedIdeal.mem_bot ℤ).mpr hx'
    have hI_ne : I ≠ ⊥ := by
      rintro rfl
      rw [hull_bot] at hI
      exact (Set.notMem_compl_iff.mpr hP₁) (hI ▸ Set.mem_univ P₁)
    have hJ_ne : J ≠ ⊥ := by
      rintro rfl
      rw [hull_bot] at hJ
      exact (Set.notMem_compl_iff.mpr hP₂) (hJ ▸ Set.mem_univ P₂)
    obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
      by_contra! hall
      exact hI_ne (eq_bot_iff.mpr fun x hx ↦ (TwoSidedIdeal.mem_bot ℤ).mpr (hall x hx))
    obtain ⟨b, hbJ, hb0⟩ : ∃ b ∈ J, b ≠ 0 := by
      by_contra! hall
      exact hJ_ne (eq_bot_iff.mpr fun x hx ↦ (TwoSidedIdeal.mem_bot ℤ).mpr (hall x hx))
    have hab : a * b ∈ I ⊓ J :=
      (TwoSidedIdeal.mem_inf ℤ).mpr ⟨I.mul_mem_right a b haI, J.mul_mem_left a b hbJ⟩
    rw [hbot, TwoSidedIdeal.mem_bot] at hab
    exact mul_ne_zero ha0 hb0 hab
  toNonempty := inferInstance

private lemma not_quasiSober_of_t1_irreducible_nontrivial {X : Type*} [TopologicalSpace X]
    [T1Space X] [IrreducibleSpace X] [Nontrivial X] : ¬ QuasiSober X := by
  intro _
  let η : X := genericPoint X
  obtain ⟨y, hy⟩ := exists_ne η
  have hcl : closure ({η} : Set X) = Set.univ := genericPoint_closure X
  rw [isClosed_singleton.closure_eq] at hcl
  exact hy (Set.mem_singleton_iff.mp (hcl.symm ▸ Set.mem_univ y))

/-- **Non-sobriety of `Prim(ℤ)`**: `Prim(ℤ)` is irreducible, `T₁`, and has at least two distinct
points, so it admits no generic point and is not `QuasiSober`. -/
theorem not_quasiSober_int : ¬ QuasiSober (TauCeti.PrimitiveSpectrum ℤ) :=
  not_quasiSober_of_t1_irreducible_nontrivial

/-- **Non-sobriety of `Prim(M₂(ℤ))`**: by Morita invariance `Prim(ℤ) ≃ₜ Prim(M₂(ℤ))`, the
noncommutative primitive spectrum `Prim(Matrix (Fin 2) (Fin 2) ℤ)` is not `QuasiSober`. -/
theorem not_quasiSober_matrix_fin_two_int :
    ¬ QuasiSober (TauCeti.PrimitiveSpectrum (Matrix (Fin 2) (Fin 2) ℤ)) := fun _ ↦
  not_quasiSober_int (homeomorphMatrix ℤ (Fin 2)).isClosedEmbedding.quasiSober

/-- The zero two-sided ideal `(⊥ : TwoSidedIdeal (Module.End ℚ (ℕ →₀ ℚ)))` as a point of
`Prim(Module.End ℚ (ℕ →₀ ℚ))`. -/
noncomputable def botEndFinsuppRat : TauCeti.PrimitiveSpectrum (Module.End ℚ (ℕ →₀ ℚ)) :=
  ⟨⊥, by
    rw [TwoSidedIdeal.bot_asIdeal]
    exact isLeftPrimitiveRing_iff_isPrimitive_bot.mp inferInstance⟩

/-- Underlying two-sided ideal of `botEndFinsuppRat` is `⊥`. -/
@[simp, grind =]
theorem botEndFinsuppRat_asTwoSidedIdeal :
    botEndFinsuppRat.asTwoSidedIdeal = (⊥ : TwoSidedIdeal (Module.End ℚ (ℕ →₀ ℚ))) := by
  rfl

/-- `botEndFinsuppRat` is a generic point of the entire primitive spectrum
`Prim(Module.End ℚ (ℕ →₀ ℚ))` (`closure {botEndFinsuppRat} = Set.univ`). -/
theorem isGenericPoint_botEndFinsuppRat :
    IsGenericPoint botEndFinsuppRat
      (Set.univ : Set (TauCeti.PrimitiveSpectrum (Module.End ℚ (ℕ →₀ ℚ)))) := by
  rw [isGenericPoint_def, TauCeti.PrimitiveSpectrum.closure_singleton,
    botEndFinsuppRat_asTwoSidedIdeal, hull_bot]

/-- `Prim(Module.End ℚ (ℕ →₀ ℚ))` is an irreducible topological space (it is the closure of
`{botEndFinsuppRat}`). -/
scoped instance instIrreducibleSpaceEndFinsuppRat :
    IrreducibleSpace (TauCeti.PrimitiveSpectrum (Module.End ℚ (ℕ →₀ ℚ))) where
  isPreirreducible_univ := isGenericPoint_botEndFinsuppRat.isIrreducible.isPreirreducible
  toNonempty := ⟨botEndFinsuppRat⟩

/-- `Prim(Module.End ℚ (ℕ →₀ ℚ))` is a connected topological space. -/
scoped instance instConnectedSpaceEndFinsuppRat :
    ConnectedSpace (TauCeti.PrimitiveSpectrum (Module.End ℚ (ℕ →₀ ℚ))) :=
  inferInstance

private lemma le_finiteRankIdeal_of_ne_top
    {I : TwoSidedIdeal (Module.End ℚ (ℕ →₀ ℚ))} (hI : I ≠ ⊤) :
    I ≤ Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ) := by
  intro T hTI
  by_contra hTF
  rw [Module.End.mem_finiteRankIdeal_iff, ← Module.rank_lt_aleph0_iff, not_lt] at hTF
  have hrank : Module.rank ℚ (LinearMap.range T) = Module.rank ℚ (ℕ →₀ ℚ) :=
    le_antisymm (Submodule.rank_le _)
      ((by simp : Module.rank ℚ (ℕ →₀ ℚ) = Cardinal.aleph0).trans_le hTF)
  let e : (ℕ →₀ ℚ) ≃ₗ[ℚ] LinearMap.range T := LinearEquiv.ofRankEq _ _ hrank.symm
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range T)
  let p : (ℕ →₀ ℚ) →ₗ[ℚ] LinearMap.range T := (LinearMap.range T).projectionOnto Q hQ
  let A : Module.End ℚ (ℕ →₀ ℚ) := e.symm.toLinearMap.comp p
  let B : Module.End ℚ (ℕ →₀ ℚ) := s.comp e.toLinearMap
  have hid : A * T * B = 1 := by
    apply LinearMap.ext
    intro v
    change e.symm (p (T (s (e v)))) = v
    have hTs : T (s (e v)) = (e v : ℕ →₀ ℚ) :=
      congrArg Subtype.val (LinearMap.congr_fun hs (e v))
    rw [hTs, Submodule.projectionOnto_apply_left hQ (e v), e.symm_apply_apply]
  exact hI (I.one_mem_iff.mp (hid ▸ I.mul_mem_right _ B (I.mul_mem_left A T hTI)))

private lemma finiteRankIdeal_le_of_ne_bot {D V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module D V] {J : TwoSidedIdeal (Module.End D V)} (hJ : J ≠ ⊥) :
    Module.End.finiteRankIdeal D V ≤ J := by
  obtain ⟨T₀, hT₀J, hT₀0⟩ : ∃ T₀ ∈ J, T₀ ≠ 0 := by
    by_contra! hall
    exact hJ (eq_bot_iff.mpr fun x hx ↦ (TwoSidedIdeal.mem_bot _).mpr (hall x hx))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, T₀ v₀ ≠ 0 := by
    by_contra! hall
    exact hT₀0 (LinearMap.ext hall)
  have hTv₀_bot : T₀ v₀ ∉ (⊥ : Submodule D V) := by simp [hv₀]
  obtain ⟨φ, _, hφ⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule D V) →ₗ[D] D) hTv₀_bot (1 : D)
  have hrank1 : ∀ (w : V) (ψ : V →ₗ[D] D),
      (LinearMap.toSpanSingleton D V w).comp ψ ∈ J := by
    intro w ψ
    let L : Module.End D V := (LinearMap.toSpanSingleton D V w).comp φ
    let R : Module.End D V := (LinearMap.toSpanSingleton D V v₀).comp ψ
    have heq : L * T₀ * R = (LinearMap.toSpanSingleton D V w).comp ψ := by
      apply LinearMap.ext
      intro x
      change φ (T₀ (ψ x • v₀)) • w = ψ x • w
      rw [map_smul, map_smul, hφ, smul_eq_mul, mul_one]
    rw [← heq]
    exact J.mul_mem_right _ R (J.mul_mem_left L T₀ hT₀J)
  intro F hF
  rw [Module.End.mem_finiteRankIdeal_iff] at hF
  let b := Module.Free.chooseBasis D (LinearMap.range F)
  have : Finite (Module.Free.ChooseBasisIndex D (LinearMap.range F)) :=
    Module.Finite.finite_basis b
  cases nonempty_fintype (Module.Free.ChooseBasisIndex D (LinearMap.range F))
  have hF_sum : F = ∑ i, (LinearMap.toSpanSingleton D V (b i : V)).comp
      ((Finsupp.lapply i).comp (b.repr.toLinearMap.comp F.rangeRestrict)) := by
    apply LinearMap.ext
    intro x
    have hrepr := b.sum_repr (F.rangeRestrict x)
    have hcoe := congrArg (Submodule.subtype (LinearMap.range F)) hrepr
    rw [map_sum] at hcoe
    simpa [LinearMap.sum_apply] using hcoe.symm
  rw [hF_sum]
  exact TwoSidedIdeal.finsetSum_mem J Finset.univ _ fun i _ ↦ hrank1 _ _

private lemma isMaximal_finiteRankIdeal_finsupp_rat :
    (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)).IsMaximal := by
  rw [TwoSidedIdeal.isMaximal_iff]
  refine ⟨Module.End.isLeftPrimitiveRing_and_not_isSimpleRing_finsupp_rat.2.2.2.1,
    fun J hJ ↦ ?_⟩
  by_contra hJtop
  exact hJ.not_ge (le_finiteRankIdeal_of_ne_top hJtop)

/-- `Prim(Module.End ℚ (ℕ →₀ ℚ))` is `QuasiSober`: its nonempty closed subsets are `Set.univ`
(with generic point `botEndFinsuppRat`) and the singleton `{finiteRankIdeal}` (with generic point
itself). -/
scoped instance instQuasiSoberEndFinsuppRat :
    QuasiSober (TauCeti.PrimitiveSpectrum (Module.End ℚ (ℕ →₀ ℚ))) where
  sober {S} hSirr hScl := by
    obtain ⟨I, rfl⟩ := (TauCeti.PrimitiveSpectrum.isClosed_iff S).mp hScl
    have hI_ne_top : I ≠ ⊤ := hull_nonempty_iff.mp hSirr.nonempty
    by_cases hI_bot : I = ⊥
    · subst hI_bot
      rw [hull_bot]
      exact ⟨botEndFinsuppRat, isGenericPoint_botEndFinsuppRat⟩
    · have hI_eq : I = Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ) :=
        le_antisymm (le_finiteRankIdeal_of_ne_top hI_ne_top) (finiteRankIdeal_le_of_ne_bot hI_bot)
      subst hI_eq
      have hF_prim : (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)).asIdeal.IsPrimitive := by
        rw [← TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive]
        have : IsSimpleRing (Module.End ℚ (ℕ →₀ ℚ) ⧸ Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) :=
          TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp isMaximal_finiteRankIdeal_finsupp_rat
        infer_instance
      refine ⟨⟨Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ), hF_prim⟩, ?_⟩
      rw [isGenericPoint_def, TauCeti.PrimitiveSpectrum.closure_singleton]

/-- `Prim(Module.End ℚ (ℕ →₀ ℚ))` is `[Nontrivial]`: extending the proper nonzero finite-rank
ideal `Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)` to a maximal two-sided ideal yields a primitive ideal
strictly larger than `⊥`. -/
scoped instance instNontrivialEndFinsuppRat :
    Nontrivial (TauCeti.PrimitiveSpectrum (Module.End ℚ (ℕ →₀ ℚ))) := by
  have hF_top := Module.End.isLeftPrimitiveRing_and_not_isSimpleRing_finsupp_rat.2.2.2.1
  obtain ⟨M, hMmax, hFM⟩ := TwoSidedIdeal.exists_le_isMaximal hF_top
  have : IsSimpleRing (Module.End ℚ (ℕ →₀ ℚ) ⧸ M) :=
    TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp hMmax
  have hM_prim : M.asIdeal.IsPrimitive :=
    (TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive M).mp inferInstance
  refine ⟨⟨⟨M, hM_prim⟩, botEndFinsuppRat, fun hEq ↦ ?_⟩⟩
  have hMbot : M = ⊥ := congrArg asTwoSidedIdeal hEq
  exact Module.End.finiteRankIdeal_ne_bot ℚ (ℕ →₀ ℚ) (le_bot_iff.mp (hMbot ▸ hFM))

/-- **Non-`T₁` witness**: for the infinite-dimensional endomorphism ring
`E = Module.End ℚ (ℕ →₀ ℚ)`, `Prim(E)` is `T₀`, quasi-compact, quasi-sober, irreducible, and
connected with generic point `(0)`, yet is **not** a `T₁` space because `(0)` specializes to a
distinct maximal two-sided ideal containing the finite-rank operators. -/
theorem not_t1Space_end_finsupp_rat :
    ¬ T1Space (TauCeti.PrimitiveSpectrum (Module.End ℚ (ℕ →₀ ℚ))) := by
  intro _
  obtain ⟨Q, hQ⟩ := exists_ne botEndFinsuppRat
  have hcl : closure ({botEndFinsuppRat} :
      Set (TauCeti.PrimitiveSpectrum (Module.End ℚ (ℕ →₀ ℚ)))) = Set.univ :=
    isGenericPoint_botEndFinsuppRat
  rw [isClosed_singleton.closure_eq] at hcl
  exact hQ (Set.mem_singleton_iff.mp (hcl.symm ▸ Set.mem_univ Q))

end Witnesses

end PrimitiveSpectrum
