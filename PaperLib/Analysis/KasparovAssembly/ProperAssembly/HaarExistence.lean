module

public import PaperLib.Analysis.KasparovAssembly.ProperAssembly.Cutoff

import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Existence of Proper Cutoff Functions and Compact-Group Haar Projections

This module proves the Urysohn existence theorem for proper cutoff functions on cocompact proper
$G$-spaces (together with the characterization of orbit-space compactness via compact covering
sets), constructs and characterizes the unique Haar cutoff function `haarCutoffPUnit` on `PUnit`
for compact groups, proves unimodularity of compact topological groups, and identifies the
integrated form of `haarCutoffPUnit` in any strongly continuous unitary representation $U$ on a
Hilbert space $H$ with the normalized Haar average and the orthogonal projection onto the closed
subspace $H^G$ of $G$-invariant vectors.

## Main declarations

- `ProperSMul.compactSpace_quotient_mulAction_iff`, `ProperSMul.continuous_integral_smul_inv`,
  `ProperSMul.integral_smul_inv_smul`: compactness of the orbit space $X / G$ via compact covering
  sets, continuity and $G$-invariance of orbit integrals.
- `ProperSMul.exists_isProperCutoff`, `ProperSMul.exists_isProperCutoff_of_compactSpace_quotient`:
  Urysohn existence of proper cutoff functions on cocompact proper $G$-spaces.
- `ProperSMul.instProperSMulPUnit`, `ProperSMul.haarCutoffPUnit`,
  `ProperSMul.isProperCutoff_haarCutoffPUnit`, `ProperSMul.eq_haarCutoffPUnit_iff`: canonical
  constant Haar cutoff on `PUnit` and its uniqueness.
- `TauCeti.CStarAction.modularCharacter_eq_one_of_compactSpace`,
  `PaperLib.CStarAction.cutoffProjection_haarCutoffPUnit_apply`,
  `TauCeti.CStarAction.punitScalarRep`,
  `TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit`,
  `TauCeti.CStarAction.isClosed_invariants`,
  `TauCeti.CStarAction.integratedStarAlgHom_cutoffProjection_haarCutoffPUnit_apply`: unimodularity
  of compact groups, covariant assembly on `PUnit`, and identification of the integrated Haar
  cutoff projection with `U.invariants.starProjection`.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped CompactlySupported InnerProductSpace Pointwise ZeroAtInfty

/-! ### Existence of Proper Cutoff Functions and Compact-Group Haar Projections -/

namespace ProperSMul

open PaperLib.ProperSMul

section Existence

/-- For a continuous action of a topological group $G$ on a weakly locally compact space $X$, the
orbit space $X / G$ is compact if and only if $X$ admits a compact subset $L \subseteq X$ whose
$G$-translates cover $X$ ($G \cdot L = X$). -/
theorem compactSpace_quotient_mulAction_iff (G X : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X] :
    CompactSpace (Quotient (MulAction.orbitRel G X)) ↔
      ∃ L : Set X, IsCompact L ∧ ∀ x : X, ∃ g : G, x ∈ g • L := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hopen : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  constructor
  · intro _
    choose K hKc hKnhds using fun x : X ↦ exists_compact_mem_nhds x
    have hcov : univ ⊆ ⋃ x : X, interior (π '' K x) := by
      rintro q -
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr
        (hopen.isOpenMap.image_mem_nhds (hKnhds x))⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ interior (π '' K x))
      (fun _ ↦ isOpen_interior) hcov
    refine ⟨⋃ x ∈ s, K x, s.isCompact_biUnion fun x _ ↦ hKc x, fun x ↦ ?_⟩
    obtain ⟨y, hy_s, hy_int⟩ := mem_iUnion₂.mp (hs (mem_univ (π x)))
    obtain ⟨z, hzK, hπz⟩ := interior_subset hy_int
    have horb : MulAction.orbitRel G X z x := Quotient.exact hπz
    obtain ⟨g, rfl⟩ := horb
    exact ⟨g⁻¹, mem_smul_set.mpr ⟨g • x, mem_biUnion hy_s hzK, inv_smul_smul g x⟩⟩
  · rintro ⟨L, hLc, hLcov⟩
    refine ⟨?_⟩
    have huniv : (univ : Set (Quotient (MulAction.orbitRel G X))) = π '' L := by
      ext q
      simp only [mem_univ, true_iff, mem_image]
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨g, y, hyL, rfl⟩ := hLcov x
      exact ⟨y, hyL, Quotient.sound ⟨g⁻¹, inv_smul_smul g y⟩⟩
    rw [huniv]
    exact hLc.image hopen.continuous

/-- Under `[ProperSMul G X]` on a weakly locally compact space $X$, the orbit integral
$x \mapsto \int_G h(g^{-1} \cdot x)\,d\mu(g)$ of any $h \in C_c(X, \mathbb{R})$ is continuous on
$X$ against any measure finite on compact sets. -/
theorem continuous_integral_smul_inv {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [MulAction G X] [ProperSMul G X] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (h : C_c(X, ℝ)) :
    Continuous fun x : X ↦ ∫ g : G, h (g⁻¹ • x) ∂μ := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  obtain ⟨V, hVc, hVnhds⟩ := exists_compact_mem_nhds x₀
  let T : Set G := {g : G | (g • tsupport h ∩ V).Nonempty}
  have hTc : IsCompact T :=
    ProperSMul.isCompact_setOfPred_inter_nonempty h.hasCompactSupport hVc
  have hcontOn : ContinuousOn (fun x : X ↦ ∫ g : G, h (g⁻¹ • x) ∂μ) V := by
    refine continuousOn_integral_of_compact_support hTc ?_ ?_
    · exact (h.continuous.comp (continuous_snd.inv.smul continuous_fst)).continuousOn
    · intro x g hxV hgT
      by_contra hne
      exact hgT ⟨x, mem_smul_set.mpr ⟨g⁻¹ • x, subset_tsupport h hne, smul_inv_smul g x⟩, hxV⟩
  exact hcontOn.continuousAt hVnhds

/-- Left-invariance of $\mu$ makes the orbit integral $x \mapsto \int_G h(g^{-1} \cdot x)\,d\mu(g)$
$G$-invariant on $X$. -/
theorem integral_smul_inv_smul {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [TopologicalSpace X] [MulAction G X] (μ : Measure G) [μ.IsMulLeftInvariant]
    (h : C_c(X, ℝ)) (s : G) (x : X) :
    ∫ g : G, h (g⁻¹ • (s • x)) ∂μ = ∫ g : G, h (g⁻¹ • x) ∂μ := by
  have heq : (fun g : G ↦ h (g⁻¹ • (s • x))) = fun g : G ↦ h ((s⁻¹ * g)⁻¹ • x) := by
    ext g
    rw [mul_inv_rev, inv_inv, mul_smul]
  rw [heq, integral_mul_left_eq_self (fun g : G ↦ h (g⁻¹ • x)) s⁻¹]

/-- Existence of proper cutoff functions: if a topological group $G$ with a left-invariant locally
finite open-positive measure $\mu$ (in particular, any left Haar measure) acts properly on a
locally compact $\mathrm{R}_1$ (e.g. Hausdorff) space $X$ with a compact subset $L \subseteq X$
satisfying $G \cdot L = X$, then there exists $c \in C_c(X, \mathbb{R})$ such that
`IsProperCutoff G μ c`. -/
theorem exists_isProperCutoff (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    [TopologicalSpace X] [LocallyCompactSpace X] [R1Space X] [MulAction G X] [ProperSMul G X]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hcov : ∃ L : Set X, IsCompact L ∧ ∀ x : X, ∃ g : G, x ∈ g • L) :
    ∃ c : C_c(X, ℝ), IsProperCutoff G μ c := by
  obtain ⟨L, hLc, hLcov⟩ := hcov
  obtain ⟨h0, hh0L, hh0supp, -, hh0Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hLc isOpen_univ (subset_univ L)
  let h : C_c(X, ℝ) := ⟨h0, hh0supp⟩
  let H : X → ℝ := fun x ↦ ∫ g : G, h (g⁻¹ • x) ∂μ
  have hH_cont : Continuous H := continuous_integral_smul_inv μ h
  have hH_inv : ∀ (s : G) (x : X), H (s • x) = H x := integral_smul_inv_smul μ h
  have hH_pos : ∀ x : X, 0 < H x := by
    intro x
    obtain ⟨s, y, hyL, rfl⟩ := hLcov x
    rw [hH_inv s y]
    have hy1 : h ((1 : G)⁻¹ • y) ≠ 0 := by
      rw [inv_one, one_smul]
      change h0 y ≠ 0
      rw [hh0L hyL]
      exact one_ne_zero
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (continuous_smul_inv_const h y) (hasCompactSupport_smul_inv_const h y)
      (fun g ↦ (hh0Icc (g⁻¹ • y)).1) hy1
  let c : C_c(X, ℝ) :=
    { toFun x := h x / H x
      continuous_toFun := h.continuous.div hH_cont fun x ↦ (hH_pos x).ne'
      hasCompactSupport' := h.hasCompactSupport.mono fun x hx h0_eq ↦ hx (by simp [h0_eq]) }
  refine ⟨c, fun x ↦ div_nonneg (hh0Icc x).1 (hH_pos x).le, fun x ↦ ?_⟩
  have hrew : (fun g : G ↦ c (g⁻¹ • x)) = fun g : G ↦ (H x)⁻¹ * h (g⁻¹ • x) := by
    ext g
    simp only [c, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, hH_inv g⁻¹ x,
      div_eq_inv_mul]
  rw [hrew, integral_const_mul]
  exact inv_mul_cancel₀ (hH_pos x).ne'

/-- Existence of proper cutoff functions formulated directly in terms of compactness of the orbit
quotient `Quotient (MulAction.orbitRel G X)`. -/
theorem exists_isProperCutoff_of_compactSpace_quotient (G X : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    [TopologicalSpace X] [LocallyCompactSpace X] [R1Space X] [MulAction G X] [ProperSMul G X]
    [CompactSpace (Quotient (MulAction.orbitRel G X))]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] :
    ∃ c : C_c(X, ℝ), IsProperCutoff G μ c :=
  exists_isProperCutoff G X μ ((compactSpace_quotient_mulAction_iff G X).mp inferInstance)

end Existence

section CompactGroupPUnit

/-- Every compact topological group acts properly on `PUnit`. -/
instance instProperSMulPUnit (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] :
    ProperSMul G PUnit :=
  TauCeti.properSMul_of_compactSpace G PUnit

/-- The canonical constant Haar cutoff function $c(\mathrm{pt}) = \mu(G)^{-1}$ on `PUnit` for a
compact group $G$. -/
def haarCutoffPUnit (G : Type*) [MeasurableSpace G] (μ : Measure G) :
    C_c(PUnit, ℝ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv (ContinuousMap.const PUnit (μ.real univ)⁻¹)

lemma haarCutoffPUnit_def (G : Type*) [MeasurableSpace G] (μ : Measure G) :
    haarCutoffPUnit G μ =
      CompactlySupportedContinuousMap.continuousMapEquiv
        (ContinuousMap.const PUnit (μ.real univ)⁻¹) := by rfl

@[simp, grind =]
theorem haarCutoffPUnit_apply (G : Type*) [MeasurableSpace G]
    (μ : Measure G) (x : PUnit) :
    haarCutoffPUnit G μ x = (μ.real univ)⁻¹ := by rfl

/-- On a compact group $G$ with Haar measure $\mu$, `haarCutoffPUnit G μ` is a proper cutoff
function on `PUnit`. -/
theorem isProperCutoff_haarCutoffPUnit (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    IsProperCutoff G μ (haarCutoffPUnit G μ) := by
  have hpos : 0 < μ.real univ := measureReal_univ_pos
  refine ⟨fun _ ↦ inv_nonneg.mpr hpos.le, fun _ ↦ ?_⟩
  simp only [haarCutoffPUnit_apply]
  rw [integral_const, smul_eq_mul, mul_inv_cancel₀ hpos.ne']

/-- Uniqueness of the cutoff function on `PUnit`: for a compact group $G$ with Haar measure $\mu$,
`c : C_c(PUnit, ℝ)` is a proper cutoff function if and only if `c = haarCutoffPUnit G μ`. -/
theorem eq_haarCutoffPUnit_iff (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure] (c : C_c(PUnit, ℝ)) :
    IsProperCutoff G μ c ↔ c = haarCutoffPUnit G μ := by
  refine ⟨fun hc ↦ ?_, fun h ↦ h ▸ isProperCutoff_haarCutoffPUnit G μ⟩
  ext ⟨⟩
  have h1 := hc.integral_eq_one PUnit.unit
  have hconst : (fun g : G ↦ c (g⁻¹ • PUnit.unit)) = fun _ ↦ c PUnit.unit := rfl
  rw [hconst, integral_const, smul_eq_mul] at h1
  rw [haarCutoffPUnit_apply]
  exact eq_inv_of_mul_eq_one_right h1

end CompactGroupPUnit

end ProperSMul

namespace TauCeti.CStarAction

open PaperLib.CStarAction

section CompactHaarAveraging

/-- Every compact topological group is unimodular: its modular character evaluates identically to
$1$. -/
@[simp, grind =]
theorem modularCharacter_eq_one_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (g : G) :
    Measure.modularCharacter g = 1 := by
  borelize G
  let μ := (Measure.haar : Measure G)
  have : μ.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  rw [TauCeti.modularCharacter_apply, Measure.modularCharacterFun_eq_haarScalarFactor μ g]
  simp [Measure.IsMulRightInvariant.map_mul_right_eq_self g]

/-- For a compact group $G$ with Haar measure $\mu$ acting on `PUnit`, the cutoff projection
$p_c$ of `haarCutoffPUnit G μ` evaluates identically to $\mu(G)^{-1}$ at every $g \in G$. -/
theorem cutoffProjection_haarCutoffPUnit_apply (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] (μ : Measure G)
    (g : G) (x : PUnit) :
    (cutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ)).ofConv g x =
      (((μ.real univ)⁻¹ : ℝ) : ℂ) := by
  have hpos : 0 ≤ (μ.real univ)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  rw [cutoffProjection_ofConv_apply, modularCharacter_eq_one_of_compactSpace g, NNReal.coe_one,
    Real.sqrt_one, one_mul, ProperSMul.haarCutoffPUnit_apply, Real.sqrt_mul_self hpos]

/-- Scalar representation of $C_0(\mathrm{PUnit}, \mathbb{C}) \cong \mathbb{C}$ on any Hilbert
space $H$ sending $f$ to $f(\mathrm{pt}) \cdot 1_H$. -/
def punitScalarRep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    C₀(PUnit.{1}, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun f := f PUnit.unit • (1 : H →L[ℂ] H)
  map_smul' _ _ := by ext; simp [mul_smul]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_smul]
  map_mul' f g := by
    ext v
    change (f PUnit.unit * g PUnit.unit) • v = f PUnit.unit • (g PUnit.unit • v)
    rw [mul_smul]
  map_star' _ := by ext; simp [star_smul, star_one]

lemma punitScalarRep_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : C₀(PUnit.{1}, ℂ)) :
    punitScalarRep H f = f PUnit.unit • (1 : H →L[ℂ] H) := by rfl

@[simp, grind =]
theorem punitScalarRep_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : C₀(PUnit.{1}, ℂ)) (v : H) :
    punitScalarRep H f v = f PUnit.unit • v := by rfl

/-- Strongly continuous unitary representations $U$ of $G$ on $H$ assemble with `punitScalarRep H`
into covariant representations of `ofZeroAtInfty G PUnit`. -/
def CovariantRepresentation.ofUnitaryPUnit {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ContRepresentation ℂ G H) (hU : U.IsUnitary)
    (hcont : ∀ v : H, Continuous fun g : G ↦ U g v) :
    CovariantRepresentation (ofZeroAtInfty G PUnit.{1}) H where
  coefficient := punitScalarRep H
  group := U
  isUnitary := hU
  continuous_orbit := hcont
  covariance g f v := by simp

lemma CovariantRepresentation.ofUnitaryPUnit_def {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ContRepresentation ℂ G H) (hU : U.IsUnitary)
    (hcont : ∀ v : H, Continuous fun g : G ↦ U g v) :
    (CovariantRepresentation.ofUnitaryPUnit U hU hcont).coefficient = punitScalarRep H ∧
      (CovariantRepresentation.ofUnitaryPUnit U hU hcont).group = U := by exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem CovariantRepresentation.ofUnitaryPUnit_coefficient {G H : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ContRepresentation ℂ G H) (hU : U.IsUnitary)
    (hcont : ∀ v : H, Continuous fun g : G ↦ U g v) :
    (CovariantRepresentation.ofUnitaryPUnit U hU hcont).coefficient = punitScalarRep H := by rfl

@[simp, grind =]
theorem CovariantRepresentation.ofUnitaryPUnit_group {G H : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ContRepresentation ℂ G H) (hU : U.IsUnitary)
    (hcont : ∀ v : H, Continuous fun g : G ↦ U g v) :
    (CovariantRepresentation.ofUnitaryPUnit U hU hcont).group = U := by rfl

/-- The invariant subspace `U.invariants` of any continuous group representation on a Hausdorff
topological module is closed. -/
theorem isClosed_invariants {G H : Type*} [Group G] [AddCommGroup H] [TopologicalSpace H]
    [T2Space H] [IsTopologicalAddGroup H] [Module ℂ H] (U : ContRepresentation ℂ G H) :
    IsClosed (U.invariants : Set H) := by
  have heq : (U.invariants : Set H) = ⋂ g : G, {w : H | U g w = w} := by
    ext w
    simp [ContRepresentation.mem_invariants]
  rw [heq]
  exact isClosed_iInter fun g ↦ isClosed_eq (U g).continuous continuous_id

/-- In any strongly continuous unitary representation $U$ of a compact group $G$ on a complex
Hilbert space $H$, the integrated form of the Haar cutoff projection `haarCutoffPUnit G μ` acts by
the normalized Haar average $\mu(G)^{-1} \int_G U_g v\,d\mu(g)$ and equals the orthogonal
projection `U.invariants.starProjection` onto the subspace $H^G$ of $G$-fixed vectors. -/
theorem integratedStarAlgHom_cutoffProjection_haarCutoffPUnit_apply {G H : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ContRepresentation ℂ G H) (hU : U.IsUnitary)
    (hcont : ∀ v : H, Continuous fun g : G ↦ U g v)
    (μ : Measure G) [μ.IsHaarMeasure] (v : H) :
    let _ : CompleteSpace U.invariants := (isClosed_invariants U).completeSpace_coe
    (CovariantRepresentation.ofUnitaryPUnit U hU hcont).integratedStarAlgHom μ
        (cutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ))) v =
      (((μ.real univ)⁻¹ : ℝ) : ℂ) • (∫ g : G, U g v ∂μ) ∧
    (CovariantRepresentation.ofUnitaryPUnit U hU hcont).integratedStarAlgHom μ
        (cutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ))) v =
      U.invariants.starProjection v := by
  have : CompleteSpace U.invariants := (isClosed_invariants U).completeSpace_coe
  have hpos : 0 < μ.real univ := measureReal_univ_pos
  have hint : Integrable (fun g : G ↦ U g v) μ :=
    (hcont v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have havg : (CovariantRepresentation.ofUnitaryPUnit U hU hcont).integratedStarAlgHom μ
      (cutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ))) v =
      (((μ.real univ)⁻¹ : ℝ) : ℂ) • (∫ g : G, U g v ∂μ) := by
    rw [CovariantRepresentation.integratedStarAlgHom_apply,
      CovariantRepresentation.integratedOperator_apply]
    simp only [CovariantRepresentation.ofUnitaryPUnit_coefficient,
      CovariantRepresentation.ofUnitaryPUnit_group, punitScalarRep_apply,
      cutoffProjection_haarCutoffPUnit_apply]
    exact integral_smul (((μ.real univ)⁻¹ : ℝ) : ℂ) (fun g : G ↦ U g v)
  refine ⟨havg, havg.trans ?_⟩
  set w : H := (((μ.real univ)⁻¹ : ℝ) : ℂ) • (∫ g : G, U g v ∂μ)
  have hw_mem : w ∈ U.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro h
    simp only [w, map_smul]
    rw [← (U h).integral_comp_comm hint]
    congr 1
    have heq : (fun g : G ↦ U h (U g v)) = fun g : G ↦ U (h * g) v := by
      ext g
      rw [map_mul, mul_apply_eq_comp]
    rw [heq, integral_mul_left_eq_self (fun g : G ↦ U g v) h]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem fun u hu ↦ ?_).symm
  rw [inner_sub_left, sub_eq_zero, ← inner_conj_symm v u, ← inner_conj_symm w u]
  congr 1
  simp only [w, inner_smul_right, ← integral_inner hint u]
  have hinner_eq : (fun g : G ↦ ⟪u, U g v⟫_ℂ) = fun _ ↦ ⟪u, v⟫_ℂ := by
    ext g
    rw [hU.inner_map_right, hu g⁻¹]
  rw [hinner_eq, integral_const, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]

end CompactHaarAveraging

end TauCeti.CStarAction

end
