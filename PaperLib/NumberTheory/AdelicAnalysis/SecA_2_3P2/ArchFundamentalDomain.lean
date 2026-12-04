module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P2.InfiniteIdele
public import TauCeti.NumberTheory.NumberField.Units.Log.Hyperplane

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Fundamental Domain $E_0$ for the Unit Action on $K_\infty^{\times,1}$

Let $K$ be a number field and fix an infinite place $v_0$ of $K$. Let $w_K = |\mu_K|$ be the
number of roots of unity in $K$. Using the unit lattice $\mathrm{Reg}(\mathcal{O}_K^\times) \subset
H_{\log}$ and a $\mathbb{Z}$-basis of the full unit lattice `TauCeti.fullUnitLattice K`, we form
the fundamental parallelepiped $P \subset H_{\log}$ and cut down $\mathcal{L}^{-1}(P)$ at the place
$v_0$ to a fundamental domain $E_0 \subset K_\infty^{\times,1}$ for the multiplicative action of
$\mathcal{O}_K^\times$ on $K_\infty^{\times,1}$:

* if $v_0$ is real, we require the $v_0$-coordinate to be positive ($\iota_{v_0}(x_{v_0}) > 0$);
* if $v_0$ is complex, we require the argument of $\iota_{v_0}(x_{v_0})$ to lie in
  $[0, 2\pi / w_K)$.

This module establishes the three assertions of the archimedean fundamental domain theorem:

1. $E_0$ is relatively compact in $K_\infty^{\times,1}$ (and in $K_\infty^\times$) and has
   nonempty interior in $K_\infty^{\times,1}$;
2. $E_0$ is a strict (disjoint) fundamental domain for the multiplicative action of
   $\mathcal{O}_K^\times$ on $K_\infty^{\times,1}$: every $x \in K_\infty^{\times,1}$ is uniquely
   written as $u \cdot y$ with $u \in \mathcal{O}_K^\times$ and $y \in E_0$;
3. for every compact subset $C \subset K_\infty^{\times,1}$, the set of global units
   $\{u \in \mathcal{O}_K^\times : u \cdot E_0 \cap C \neq \emptyset\}$ (and the same with
   $\overline{E_0}$) is finite.

We also prove the compact-ray properties for $K_{v_0} \cdot \overline{E_0}$ inside
$K_\infty^\times$ and $K_\infty$: compactness, nonemptiness of interior when $K_{v_0}$ has nonempty
interior in $T_{v_0,\infty}$, disjointness from $\bigcup_{v \mid \infty} H_v$, and equality of the
interiors in $K_\infty^\times$ and in $K_\infty$.

## Main definitions

* `NumberField.InfiniteIdele.unitLogBasis`: an $\mathbb{R}$-basis of $H_{\log}$ whose
  $\mathbb{Z}$-span is `TauCeti.fullUnitLattice K`.
* `NumberField.InfiniteIdele.logFundamentalBox`: the half-open fundamental parallelepiped
  $P = \mathrm{ZSpan.fundamentalDomain}(\mathrm{unitLogBasis}\ K) \subset H_{\log}$.
* `NumberField.InfiniteIdele.torsionSector`: the fundamental sector in $K_{v_0}^\times$ for the
  action of $\mu_K$.
* `NumberField.InfiniteIdele.archFundamentalDomain`: the fundamental domain
  $E_0 \subset K_\infty^{\times,1}$ for $\mathcal{O}_K^\times$.

## Main results

* `NumberField.InfiniteIdele.isCompact_closure_archFundamentalDomain`: $\overline{E_0}$ is compact
  in $K_\infty^{\times,1}$.
* `NumberField.InfiniteIdele.nonempty_interior_archFundamentalDomain`: $E_0$ has nonempty interior
  in $K_\infty^{\times,1}$.
* `NumberField.InfiniteIdele.existsUnique_unit_mul_mem_archFundamentalDomain`: strict fundamental
  domain property for $\mathcal{O}_K^\times$ acting on $K_\infty^{\times,1}$.
* `NumberField.InfiniteIdele.finite_unit_mul_closure_archFundamentalDomain_inter`: local finiteness
  of translates of $\overline{E_0}$ meeting any compact subset of $K_\infty^{\times,1}$.
* `NumberField.InfiniteIdele.isCompact_posRay_mul_closure_archFundamentalDomain`,
  `NumberField.InfiniteIdele.nonempty_interior_posRay_mul_closure_archFundamentalDomain`,
  `NumberField.InfiniteIdele.disjoint_coe_posRay_mul_closure_iUnion_coordHyperplane`,
  `NumberField.InfiniteIdele.interior_coe_posRay_mul_closure_eq`: the compact-ray lemma for
  $K_{v_0} \cdot \overline{E_0}$.
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace NumberField.Units Topology
open scoped NNReal NumberField Real

namespace NumberField.InfiniteIdele

variable {K : Type*} [Field K] [NumberField K]

/-! ### The fundamental parallelepiped $P \subset H_{\log}$ -/

variable (K) in
/-- An $\mathbb{R}$-basis of $H_{\log}$ whose $\mathbb{Z}$-span is `TauCeti.fullUnitLattice K`,
obtained by transporting Mathlib's unit lattice basis through `TauCeti.unitLogCoordinates`. -/
def unitLogBasis :
    Module.Basis (Fin (NumberField.Units.rank K)) ℝ (logHyperplane K) := by
  classical
  exact ((NumberField.Units.basisUnitLattice K).ofZLatticeBasis ℝ
    (NumberField.Units.unitLattice K)).map (TauCeti.unitLogCoordinates K).symm

/-- The $\mathbb{Z}$-span of `unitLogBasis K` is `TauCeti.fullUnitLattice K`. -/
theorem span_unitLogBasis :
    Submodule.span ℤ (Set.range (unitLogBasis K)) = TauCeti.fullUnitLattice K := by
  classical
  unfold unitLogBasis
  rw [← ZSpan.map]
  rw [Module.Basis.ofZLatticeBasis_span ℝ (NumberField.Units.unitLattice K)]
  ext x
  rw [Submodule.mem_map, TauCeti.mem_fullUnitLattice]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, _, hu⟩ := hy
    refine ⟨u, ?_⟩
    rw [← hu]
    apply (TauCeti.unitLogCoordinates K).injective
    simp
  · rintro ⟨u, rfl⟩
    refine ⟨NumberField.Units.logEmbedding K u, ⟨u, Submodule.mem_top, rfl⟩, ?_⟩
    apply (TauCeti.unitLogCoordinates K).injective
    simp

variable (K) in
/-- The half-open fundamental parallelepiped $P \subset H_{\log}$ for the unit lattice. -/
def logFundamentalBox : Set (logHyperplane K) :=
  ZSpan.fundamentalDomain (unitLogBasis K)

/-- Membership in `logFundamentalBox K`. -/
@[simp, grind =]
theorem mem_logFundamentalBox_iff {y : logHyperplane K} :
    y ∈ logFundamentalBox K ↔
      ∀ i : Fin (NumberField.Units.rank K), (unitLogBasis K).repr y i ∈ Set.Ico (0 : ℝ) 1 :=
  Iff.rfl

/-- `logFundamentalBox K` is measurable. -/
theorem measurableSet_logFundamentalBox :
    MeasurableSet (logFundamentalBox K) :=
  ZSpan.fundamentalDomain_measurableSet (unitLogBasis K)

/-- `logFundamentalBox K` is relatively compact in $H_{\log}$. -/
theorem isCompact_closure_logFundamentalBox :
    IsCompact (closure (logFundamentalBox K)) :=
  (ZSpan.fundamentalDomain_isBounded (unitLogBasis K)).isCompact_closure

/-- Every point of $H_{\log}$ translates uniquely by a vector of `fullUnitLattice K` into
`logFundamentalBox K`. -/
theorem existsUnique_fullUnitLattice_add_mem_logFundamentalBox (y : logHyperplane K) :
    ∃! v : TauCeti.fullUnitLattice K, (v : logHyperplane K) + y ∈ logFundamentalBox K := by
  have h := ZSpan.exist_unique_vadd_mem_fundamentalDomain (unitLogBasis K) y
  have hspan : Submodule.span ℤ (Set.range (unitLogBasis K)) = TauCeti.fullUnitLattice K :=
    span_unitLogBasis (K := K)
  obtain ⟨v, hv, huniq⟩ := h
  refine ⟨⟨v.1, hspan ▸ v.2⟩, ?_, ?_⟩
  · exact hv
  · intro w hw
    have hw' : (⟨w.1, hspan.symm ▸ w.2⟩ : Submodule.span ℤ (Set.range (unitLogBasis K))) +ᵥ y ∈
        ZSpan.fundamentalDomain (unitLogBasis K) := hw
    have heq := huniq ⟨w.1, hspan.symm ▸ w.2⟩ hw'
    exact Subtype.ext
      (congrArg (fun z : Submodule.span ℤ (Set.range (unitLogBasis K)) ↦ (z : logHyperplane K)) heq)

/-- The interior of `logFundamentalBox K` in $H_{\log}$ consists of points whose basis coordinates
all lie in $(0, 1)$, and is nonempty (containing the center $(\frac{1}{2}, \dots, \frac{1}{2})$). -/
theorem mem_interior_logFundamentalBox_iff {y : logHyperplane K} :
    y ∈ interior (logFundamentalBox K) ↔
      ∀ i : Fin (NumberField.Units.rank K), (unitLogBasis K).repr y i ∈ Set.Ioo (0 : ℝ) 1 := by
  let e : logHyperplane K ≃L[ℝ] (Fin (NumberField.Units.rank K) → ℝ) :=
    (unitLogBasis K).equivFun.toContinuousLinearEquiv
  have hpre : logFundamentalBox K =
      e.toHomeomorph ⁻¹' Set.pi Set.univ
        (fun _ : Fin (NumberField.Units.rank K) ↦ Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [logFundamentalBox, e]
  rw [hpre, ← e.toHomeomorph.preimage_interior, interior_pi_set Set.finite_univ]
  simp only [Set.mem_preimage, Set.mem_univ_pi, interior_Ico]
  rfl

/-- `logFundamentalBox K` has nonempty interior in $H_{\log}$. -/
theorem nonempty_interior_logFundamentalBox :
    (interior (logFundamentalBox K)).Nonempty := by
  refine ⟨(unitLogBasis K).equivFun.symm (fun _ ↦ (1 / 2 : ℝ)), ?_⟩
  rw [mem_interior_logFundamentalBox_iff]
  intro i
  change (unitLogBasis K).equivFun ((unitLogBasis K).equivFun.symm (fun _ ↦ (1 / 2 : ℝ))) i ∈
    Set.Ioo (0 : ℝ) 1
  rw [LinearEquiv.apply_symm_apply]
  constructor <;> norm_num

/-- Only finitely many vectors of `fullUnitLattice K` translate `closure (logFundamentalBox K)` to
meet a given compact subset of $H_{\log}$. -/
theorem finite_fullUnitLattice_add_closure_logFundamentalBox_inter
    {C : Set (logHyperplane K)} (hC : IsCompact C) :
    {v : TauCeti.fullUnitLattice K |
      ((fun x ↦ (v : logHyperplane K) + x) ''
        closure (logFundamentalBox K) ∩ C).Nonempty}.Finite := by
  -- Every such `v` lies in the compact difference set `C - closure P`.
  let D : Set (logHyperplane K) :=
    (fun p : logHyperplane K × logHyperplane K ↦ p.1 - p.2) ''
      (C ×ˢ closure (logFundamentalBox K))
  have hD : IsCompact D :=
    (hC.prod (isCompact_closure_logFundamentalBox (K := K))).image
      (continuous_fst.sub continuous_snd)
  have hclosed : IsClosed (TauCeti.fullUnitLattice K : Set (logHyperplane K)) := by
    have hdisc : DiscreteTopology (TauCeti.fullUnitLattice K).toAddSubgroup :=
      TauCeti.discreteTopology_fullUnitLattice K
    exact (TauCeti.fullUnitLattice K).toAddSubgroup.isClosed_of_discreteTopology
  have hcomp : IsCompact ((Subtype.val : TauCeti.fullUnitLattice K → logHyperplane K) ⁻¹' D) :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hD
  have hfin : ((Subtype.val : TauCeti.fullUnitLattice K → logHyperplane K) ⁻¹' D).Finite :=
    hcomp.finite_of_discrete
  refine hfin.subset ?_
  rintro v ⟨y, ⟨x, hx, rfl⟩, hyC⟩
  exact ⟨((v : logHyperplane K) + x, x), ⟨hyC, hx⟩, by simp⟩

/-! ### Angular sector at $v_0$ for the action of $\mu_K$ -/

/-- The argument of a nonzero complex number normalized to $[0, 2\pi)$. -/
def posArg (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * π

/-- `posArg z` lies in $[0, 2\pi)$ for every $z \in \mathbb{C}$. -/
theorem posArg_mem_Ico (z : ℂ) : posArg z ∈ Set.Ico 0 (2 * π) := by
  unfold posArg
  split_ifs with h
  · exact ⟨h, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
  · push Not at h
    exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩

/-- Polar decomposition using `posArg`. -/
theorem norm_mul_exp_posArg_mul_I (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((posArg z : ℂ) * Complex.I) = z := by
  unfold posArg
  split_ifs with h
  · exact Complex.norm_mul_exp_arg_mul_I z
  · push_cast
    rw [add_mul, Complex.exp_add]
    have h2pi : Complex.exp ((2 * π : ℂ) * Complex.I) = 1 := by
      simpa [mul_comm, mul_assoc] using Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- `posArg` of $r e^{i\theta}$ for $r > 0$ and $\theta \in [0, 2\pi)$ is $\theta$. -/
theorem posArg_mul_exp_I {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    posArg ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  unfold posArg
  by_cases hle : θ ≤ π
  · have harg : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
      rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self (hp := Real.two_pi_pos)).mpr
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩
    rw [harg, ite_eq_left hθ.1]
  · push Not at hle
    have harg : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).arg = θ - 2 * π := by
      rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
      have hsub : toIocMod Real.two_pi_pos (-π) (θ - 2 * π) = θ - 2 * π :=
        (toIocMod_eq_self (hp := Real.two_pi_pos)).mpr ⟨by linarith, by linarith [hθ.2]⟩
      rw [← hsub]
      exact (toIocMod_sub Real.two_pi_pos (-π) θ).symm
    rw [harg, ite_eq_right (not_le.mpr (by linarith [hθ.2]))]
    ring

/-- The open complex sector $\{z \in \mathbb{C}^\times : \mathrm{posArg}(z) \in (0, 2\pi / w)\}$
is open in $\mathbb{C}$ for any $w \ge 2$. -/
private lemma isOpen_complexSectorOpen {w : ℕ} (hw : 2 ≤ w) :
    IsOpen {z : ℂ | z ≠ 0 ∧ posArg z ∈ Set.Ioo 0 (2 * π / w)} := by
  have hw_pos : (0 : ℝ) < w := by positivity
  have hle_pi : 2 * π / w ≤ π := by
    rw [div_le_iff₀ hw_pos]
    have hw2 : (2 : ℝ) ≤ w := by exact_mod_cast hw
    nlinarith [Real.pi_pos]
  have heq : {z : ℂ | z ≠ 0 ∧ posArg z ∈ Set.Ioo 0 (2 * π / w)} =
      {z : ℂ | 0 < z.im ∧ z.arg < 2 * π / w} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨hz, hpos, hlt⟩
      have harg_nonneg : 0 ≤ z.arg := by
        by_contra hneg
        have hposArg : posArg z = z.arg + 2 * π := ite_eq_right hneg
        have hgt : π < z.arg + 2 * π := by linarith [Complex.neg_pi_lt_arg z]
        linarith
      have harg_eq : posArg z = z.arg := ite_eq_left harg_nonneg
      rw [harg_eq] at hpos hlt
      have him_pos : 0 < z.im := by
        by_contra him
        push Not at him
        rcases lt_or_eq_of_le him with him_lt | him_eq
        · exact not_lt_of_ge harg_nonneg (Complex.arg_neg_iff.mpr him_lt)
        · have hre_ne : z.re ≠ 0 := by
            intro hre
            exact hz (Complex.ext hre him_eq)
          rcases lt_or_gt_of_ne hre_ne with hre_lt | hre_gt
          · have hpi : z.arg = π := Complex.arg_eq_pi_iff.mpr ⟨hre_lt, him_eq⟩
            linarith
          · have hzero : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre_gt.le, him_eq⟩
            linarith
      exact ⟨him_pos, hlt⟩
    · rintro ⟨him_pos, hlt⟩
      have hz : z ≠ 0 := fun h ↦ by simp [h] at him_pos
      have harg_nonneg : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him_pos.le
      have harg_pos : 0 < z.arg := by
        refine lt_of_le_of_ne harg_nonneg ?_
        intro h0
        have := (Complex.arg_eq_zero_iff.mp h0.symm).2
        linarith
      have hposArg : posArg z = z.arg := ite_eq_left harg_nonneg
      exact ⟨hz, by rwa [hposArg], by rwa [hposArg]⟩
  rw [heq]
  have hsub_slit : ∀ z : ℂ, 0 < z.im → z ∈ Complex.slitPlane := fun z hz ↦ Or.inr hz.ne'
  rw [isOpen_iff_mem_nhds]
  intro z ⟨him_pos, hlt⟩
  have hcont : ContinuousAt Complex.arg z := Complex.continuousAt_arg (hsub_slit z him_pos)
  have h1 : {z' : ℂ | 0 < z'.im} ∈ nhds z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds him_pos
  have h2 : {z' : ℂ | z'.arg < 2 * π / w} ∈ nhds z :=
    hcont.preimage_mem_nhds (Iio_mem_nhds hlt)
  exact Filter.inter_mem h1 h2

/-- The fundamental sector in $K_{v_0}^\times$ for the multiplicative action of $\mu_K$:
* if $v_0$ is real: $\iota_{v_0}^{-1}(\mathbb{R}_{>0})$;
* if $v_0$ is complex: $\iota_{v_0}^{-1}(\mathbb{R}_{>0} e^{i [0, 2\pi / w_K)})$. -/
def torsionSector (v₀ : InfinitePlace K) : Set v₀.Completionˣ := by
  classical
  exact if hv : v₀.IsReal then
    {u | 0 < Completion.extensionEmbeddingOfIsReal hv (u : v₀.Completion)}
  else
    {u | posArg (Completion.extensionEmbedding v₀ (u : v₀.Completion)) ∈
      Set.Ico 0 (2 * π / NumberField.Units.torsionOrder K)}

/-- The open interior piece of `torsionSector v₀`:
* if $v_0$ is real: $\iota_{v_0}^{-1}(\mathbb{R}_{>0})$;
* if $v_0$ is complex: $\iota_{v_0}^{-1}(\mathbb{R}_{>0} e^{i (0, 2\pi / w_K)})$. -/
def torsionSectorOpen (v₀ : InfinitePlace K) : Set v₀.Completionˣ := by
  classical
  exact if hv : v₀.IsReal then
    {u | 0 < Completion.extensionEmbeddingOfIsReal hv (u : v₀.Completion)}
  else
    {u | posArg (Completion.extensionEmbedding v₀ (u : v₀.Completion)) ∈
      Set.Ioo 0 (2 * π / NumberField.Units.torsionOrder K)}

omit [NumberField K] in
/-- `torsionSectorOpen v₀` is contained in `torsionSector v₀`. -/
theorem torsionSectorOpen_subset_torsionSector (v₀ : InfinitePlace K) :
    torsionSectorOpen v₀ ⊆ torsionSector v₀ := by
  classical
  unfold torsionSectorOpen torsionSector
  split_ifs with hv
  · exact subset_rfl
  · intro u hu
    exact Set.Ioo_subset_Ico_self hu

/-- `torsionSectorOpen v₀` is open in $K_{v_0}^\times$. -/
theorem isOpen_torsionSectorOpen (v₀ : InfinitePlace K) :
    IsOpen (torsionSectorOpen v₀) := by
  classical
  unfold torsionSectorOpen
  split_ifs with hv
  · exact isOpen_lt continuous_const
      ((Completion.isometry_extensionEmbeddingOfIsReal hv).continuous.comp Units.continuous_val)
  · have hw2 : 2 ≤ NumberField.Units.torsionOrder K := by
      have heven := NumberField.Units.even_torsionOrder K
      have hpos := NumberField.Units.torsionOrder_pos K
      obtain ⟨k, hk⟩ := heven
      omega
    have hopen := isOpen_complexSectorOpen hw2
    have hpre : {u : v₀.Completionˣ |
        posArg (Completion.extensionEmbedding v₀ (u : v₀.Completion)) ∈
          Set.Ioo 0 (2 * π / NumberField.Units.torsionOrder K)} =
        (fun u : v₀.Completionˣ ↦ Completion.extensionEmbedding v₀ (u : v₀.Completion)) ⁻¹'
          {z : ℂ | z ≠ 0 ∧ posArg z ∈ Set.Ioo 0 (2 * π / NumberField.Units.torsionOrder K)} := by
      ext u
      simp
    rw [hpre]
    exact hopen.preimage
      ((Completion.isometry_extensionEmbedding v₀).continuous.comp Units.continuous_val)

/-- Every norm $r > 0$ is realized by an element of `torsionSectorOpen v₀`. -/
theorem exists_mem_torsionSectorOpen_norm_eq (v₀ : InfinitePlace K) {r : ℝ} (hr : 0 < r) :
    ∃ u ∈ torsionSectorOpen v₀, ‖(u : v₀.Completion)‖ = r := by
  classical
  unfold torsionSectorOpen
  split_ifs with hv
  · let x : v₀.Completion := Completion.ofReal v₀ r
    have hx0 : x ≠ 0 := by
      intro h
      have := congrArg (Completion.extensionEmbeddingOfIsReal hv) h
      simp [x] at this
      linarith
    refine ⟨Units.mk0 x hx0, ?_, ?_⟩
    · simp [x, hr]
    · simp [x, abs_of_pos hr]
  · have hc : v₀.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
    let θ : ℝ := π / NumberField.Units.torsionOrder K
    have hw_pos : (0 : ℝ) < NumberField.Units.torsionOrder K :=
      Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos hw_pos
    have hθ_lt : θ < 2 * π / NumberField.Units.torsionOrder K := by
      dsimp only [θ]
      exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hw_pos
    have hθ_lt2 : θ < 2 * π := by
      have hw1 : (1 : ℝ) ≤ NumberField.Units.torsionOrder K := by
        exact_mod_cast NumberField.Units.torsionOrder_pos K
      have h1 : θ ≤ π := div_le_self Real.pi_pos.le hw1
      linarith [Real.pi_pos]
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let x : v₀.Completion := (Completion.ringEquivComplexOfIsComplex hc).symm z
    have hx_eq : Completion.extensionEmbedding v₀ x = z :=
      (Completion.ringEquivComplexOfIsComplex hc).apply_symm_apply z
    have hnorm_z : ‖z‖ = r := by
      simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
    have hnorm_x : ‖x‖ = r := by
      rw [← (Completion.isometry_extensionEmbedding v₀).norm_map_of_map_zero (map_zero _),
        hx_eq, hnorm_z]
    have hx0 : x ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm_x]
      exact hr.ne'
    refine ⟨Units.mk0 x hx0, ?_, by simpa using hnorm_x⟩
    simp only [Set.mem_ofPred_eq, Units.val_mk0, hx_eq]
    rw [posArg_mul_exp_I hr ⟨hθ_pos.le, hθ_lt2⟩]
    exact ⟨hθ_pos, hθ_lt⟩

/-- At a real place $v_0$, the torsion subgroup $\mu_K$ consists solely of $\{\pm 1\}$. -/
theorem torsion_eq_one_or_neg_one_of_isReal {v₀ : InfinitePlace K} (hv : v₀.IsReal)
    {ζ : (𝓞 K)ˣ} (hζ : ζ ∈ NumberField.Units.torsion K) :
    ζ = 1 ∨ ζ = -1 := by
  let φ : K →+* ℝ := v₀.embedding_of_isReal hv
  have hpow : (ζ : (𝓞 K)ˣ) ^ NumberField.Units.torsionOrder K = 1 :=
    NumberField.Units.pow_torsionOrder_eq_one K hζ
  have hreal_pow : (φ (ζ : K)) ^ NumberField.Units.torsionOrder K = 1 := by
    rw [← map_pow, ← NumberField.Units.coe_pow, hpow, NumberField.Units.coe_one, map_one]
  have habs : |φ (ζ : K)| = 1 := by
    have h1 : |φ (ζ : K)| ^ NumberField.Units.torsionOrder K = 1 := by
      rw [← abs_pow, hreal_pow, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _)
      (NumberField.Units.torsionOrder_ne_zero K)).mp h1
  rcases eq_or_eq_neg_of_abs_eq habs with h1 | hm1
  · left
    exact NumberField.Units.coe_injective K (φ.injective (by simpa using h1))
  · right
    exact NumberField.Units.coe_injective K (φ.injective (by simpa using hm1))

/-- The action of $\mu_K$ on $K_{v_0}^\times$ via the diagonal embedding has `torsionSector v₀` as
a strict fundamental domain: every $u \in K_{v_0}^\times$ has a unique $\zeta \in \mu_K$ with
$\zeta \cdot u \in \mathrm{torsionSector}(v_0)$. -/
theorem existsUnique_torsion_mul_mem_torsionSector (v₀ : InfinitePlace K) (u : v₀.Completionˣ) :
    ∃! ζ : NumberField.Units.torsion K,
      Units.map (algebraMap K v₀.Completion).toMonoidHom
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom ζ.1) * u ∈ torsionSector v₀ := by
  classical
  unfold torsionSector
  split_ifs with hv
  · let r : ℝ := Completion.extensionEmbeddingOfIsReal hv (u : v₀.Completion)
    have hr : r ≠ 0 := (map_ne_zero _).mpr u.ne_zero
    have hneg_one_tor : (-1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K := by
      rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
      exact ⟨2, by positivity, by simp⟩
    have heval (ζ : NumberField.Units.torsion K) :
        Completion.extensionEmbeddingOfIsReal hv
          ((Units.map (algebraMap K v₀.Completion).toMonoidHom
            (Units.map (algebraMap (𝓞 K) K).toMonoidHom ζ.1) * u : v₀.Completionˣ) :
            v₀.Completion) =
          v₀.embedding_of_isReal hv (ζ.1 : K) * r := by
      simp only [Units.val_mul, map_mul, Units.coe_map, MonoidHom.coe_ofClass,
        RingHom.toMonoidHom_eq_coe, AbsoluteValue.Completion.algebraMap_def]
      rw [WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply,
        Completion.extensionEmbeddingOfIsReal_coe]
      rfl
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · refine ⟨⟨-1, hneg_one_tor⟩, ?_, ?_⟩
      · change 0 < Completion.extensionEmbeddingOfIsReal hv _
        rw [heval ⟨-1, hneg_one_tor⟩]
        simp only [NumberField.Units.coe_neg_one, map_neg, map_one, neg_mul, one_mul,
          Left.neg_pos_iff]
        exact hr_neg
      · rintro ⟨ζ, hζ⟩ hmem
        apply Subtype.ext
        rcases torsion_eq_one_or_neg_one_of_isReal hv hζ with rfl | rfl
        · change 0 < Completion.extensionEmbeddingOfIsReal hv _ at hmem
          rw [heval ⟨1, hζ⟩] at hmem
          simp only [NumberField.Units.coe_one, map_one, one_mul] at hmem
          linarith
        · rfl
    · refine ⟨⟨1, one_mem _⟩, ?_, ?_⟩
      · change 0 < Completion.extensionEmbeddingOfIsReal hv _
        rw [heval ⟨1, one_mem _⟩]
        simp only [NumberField.Units.coe_one, map_one, one_mul]
        exact hr_pos
      · rintro ⟨ζ, hζ⟩ hmem
        apply Subtype.ext
        rcases torsion_eq_one_or_neg_one_of_isReal hv hζ with rfl | rfl
        · rfl
        · change 0 < Completion.extensionEmbeddingOfIsReal hv _ at hmem
          rw [heval ⟨-1, hζ⟩] at hmem
          simp only [NumberField.Units.coe_neg_one, map_neg, map_one, neg_mul, one_mul,
            Left.neg_pos_iff] at hmem
          linarith
  · -- Complex case: `v₀.embedding : K →+* ℂ` identifies `torsion K` with `rootsOfUnity w_K ℂ`.
    let w : ℕ := NumberField.Units.torsionOrder K
    have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K)
    have hstep_pos : 0 < 2 * π / w := div_pos Real.two_pi_pos hw_pos
    let z : ℂ := Completion.extensionEmbedding v₀ (u : v₀.Completion)
    have hz : z ≠ 0 := (map_ne_zero _).mpr u.ne_zero
    have hrz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hmap_tor : (NumberField.Units.torsion K).map
        (NumberField.Units.complexEmbedding v₀.embedding) = rootsOfUnity w ℂ :=
      NumberField.Units.map_complexEmbedding_torsion K v₀.embedding
    -- Express every `ζ ∈ torsion K` via `exp (2π i k / w)` for a unique `k : Fin w`.
    have heval_emb (ζ : NumberField.Units.torsion K) :
        Completion.extensionEmbedding v₀
          ((Units.map (algebraMap K v₀.Completion).toMonoidHom
            (Units.map (algebraMap (𝓞 K) K).toMonoidHom ζ.1) * u : v₀.Completionˣ) :
            v₀.Completion) =
          v₀.embedding (ζ.1 : K) * z := by
      simp only [Units.val_mul, map_mul, Units.coe_map, MonoidHom.coe_ofClass,
        RingHom.toMonoidHom_eq_coe, AbsoluteValue.Completion.algebraMap_def]
      rw [WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply,
        Completion.extensionEmbedding_coe]
      rfl
    -- Choose `q ∈ {0, ..., w-1}` so that `posArg z - q * (2π/w) ∈ [0, 2π/w)`, then negate mod `w`.
    let q : ℤ := ⌊posArg z / (2 * π / w)⌋
    have hposArg := posArg_mem_Ico z
    have hq_nonneg : 0 ≤ q := Int.floor_nonneg.mpr (div_nonneg hposArg.1 hstep_pos.le)
    have hq_lt : q < w := by
      have hdiv_lt : posArg z / (2 * π / w) < w := by
        rw [div_lt_iff₀ hstep_pos]
        have : (w : ℝ) * (2 * π / w) = 2 * π := mul_div_cancel₀ _ hw_pos.ne'
        linarith [hposArg.2]
      exact Int.floor_lt.mpr hdiv_lt
    -- Let `ζℂ = exp (-2π i q / w) ∈ rootsOfUnity w ℂ`.
    let m : ℕ := ((w - q.toNat) % w)
    have hm_lt : m < w := Nat.mod_lt _ (NumberField.Units.torsionOrder_pos K)
    let ζℂ : ℂˣ := Units.mk0 (Complex.exp (2 * π * Complex.I * (m / w)))
      (Complex.exp_ne_zero _)
    have hζℂ_mem : ζℂ ∈ rootsOfUnity w ℂ := by
      rw [Complex.mem_rootsOfUnity]
      refine ⟨m, hm_lt, ?_⟩
      simp only [ζℂ, Units.val_mk0]
    rw [← hmap_tor, Subgroup.mem_map] at hζℂ_mem
    obtain ⟨ζ₀, hζ₀_tor, hζ₀_eq⟩ := hζℂ_mem
    have hζ₀_val : v₀.embedding (ζ₀ : K) = Complex.exp (2 * π * Complex.I * (m / w)) := by
      have := congrArg Units.val hζ₀_eq
      simpa [NumberField.Units.complexEmbedding_apply, ζℂ] using this
    -- Compute `posArg (v₀.embedding ζ₀ * z)`.
    have hθ_mem : posArg z - (q : ℝ) * (2 * π / w) ∈ Set.Ico 0 (2 * π / w) := by
      constructor
      · have hle : (q : ℝ) ≤ posArg z / (2 * π / w) := Int.floor_le (posArg z / (2 * π / w))
        have := (le_div_iff₀ hstep_pos).mp hle
        linarith
      · have hlt : posArg z / (2 * π / w) < (q : ℝ) + 1 :=
          Int.lt_floor_add_one (posArg z / (2 * π / w))
        have := (div_lt_iff₀ hstep_pos).mp hlt
        linarith
    have hstep_le : 2 * π / w ≤ 2 * π := by
      exact div_le_self Real.two_pi_pos.le (by exact_mod_cast NumberField.Units.torsionOrder_pos K)
    have hθ_Ico2pi : posArg z - (q : ℝ) * (2 * π / w) ∈ Set.Ico 0 (2 * π) :=
      ⟨hθ_mem.1, lt_of_lt_of_le hθ_mem.2 hstep_le⟩
    have hm_int : (m : ℝ) = (if q = 0 then 0 else (w : ℝ) - (q : ℝ)) := by
      have hq_nat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
      have hq_nat_lt : q.toNat < w := by omega
      by_cases hq0 : q = 0
      · simp [m, hq0]
      · have hq_pos_nat : 0 < q.toNat := by omega
        have hsub_lt : w - q.toNat < w := by omega
        have hm_eq : m = w - q.toNat := Nat.mod_eq_of_lt hsub_lt
        rw [ite_eq_right hq0, hm_eq, Nat.cast_sub hq_nat_lt.le]
        have : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast hq_nat
        rw [this]
    have hprod_eq : v₀.embedding (ζ₀ : K) * z =
        (‖z‖ : ℂ) * Complex.exp (((posArg z - (q : ℝ) * (2 * π / w) : ℝ) : ℂ) * Complex.I) := by
      have hexp_diff : 2 * π * Complex.I * ((m : ℂ) / w) + (posArg z : ℂ) * Complex.I =
          ((posArg z - (q : ℝ) * (2 * π / w) : ℝ) : ℂ) * Complex.I +
            ((if q = 0 then (0 : ℤ) else (1 : ℤ)) : ℂ) * (2 * π * Complex.I) := by
        have hm_c : (m : ℂ) = if q = 0 then 0 else (w : ℂ) - (q : ℂ) := by
          split_ifs with hq0
          · have hmr : (m : ℝ) = 0 := by simpa [hq0] using hm_int
            exact_mod_cast hmr
          · have hmr : (m : ℝ) = (w : ℝ) - (q : ℝ) := by simpa [hq0] using hm_int
            exact_mod_cast hmr
        rw [hm_c]
        have hw_ne : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_ne_zero K)
        split_ifs with hq0
        · simp [hq0]
        · push_cast
          field_simp [hw_ne]
          ring
      conv_lhs => rw [hζ₀_val, ← norm_mul_exp_posArg_mul_I z]
      rw [mul_left_comm, ← Complex.exp_add, hexp_diff, Complex.exp_add]
      split_ifs
      · simp
      · simp [Complex.exp_two_pi_mul_I]
    refine ⟨⟨ζ₀, hζ₀_tor⟩, ?_, ?_⟩
    · change posArg (Completion.extensionEmbedding v₀ _) ∈ Set.Ico 0 (2 * π / w)
      rw [heval_emb ⟨ζ₀, hζ₀_tor⟩, hprod_eq, posArg_mul_exp_I hrz hθ_Ico2pi]
      exact hθ_mem
    · -- Uniqueness: if `ζ` also lands in `[0, 2π / w)`, then `ζ / ζ₀` maps to `exp(i δ)` with
      -- `|δ| < 2π / w`, forcing `ζ = ζ₀`.
      rintro ⟨ζ, hζ_tor⟩ hζ_mem
      apply Subtype.ext
      -- Express `ζ * ζ₀⁻¹` as a `w`-th root of unity `exp (2π i j / w)` with `0 ≤ j < w`.
      have hrat_tor : ζ * ζ₀⁻¹ ∈ NumberField.Units.torsion K :=
        mul_mem hζ_tor (inv_mem hζ₀_tor)
      have hrat_root : NumberField.Units.complexEmbedding v₀.embedding (ζ * ζ₀⁻¹) ∈
          rootsOfUnity w ℂ := by
        rw [← hmap_tor]
        exact Subgroup.mem_map.mpr ⟨ζ * ζ₀⁻¹, hrat_tor, rfl⟩
      rw [Complex.mem_rootsOfUnity] at hrat_root
      obtain ⟨j, hj_lt, hj_eq⟩ := hrat_root
      have hrat_val : v₀.embedding ((ζ * ζ₀⁻¹ : (𝓞 K)ˣ) : K) =
          Complex.exp (2 * π * Complex.I * (j / w)) := by
        simpa [NumberField.Units.complexEmbedding_apply] using hj_eq.symm
      -- Let `z₁ = v₀.embedding ζ₀ * z` and `z₂ = v₀.embedding ζ * z`,
      -- so that `z₂ = exp(2π i j / w) * z₁`.
      let z₁ : ℂ := v₀.embedding (ζ₀ : K) * z
      let z₂ : ℂ := v₀.embedding (ζ : K) * z
      have hz₁_arg : posArg z₁ ∈ Set.Ico 0 (2 * π / w) := by
        change posArg (v₀.embedding (ζ₀ : K) * z) ∈ _
        rw [hprod_eq, posArg_mul_exp_I hrz hθ_Ico2pi]
        exact hθ_mem
      have hz₂_arg : posArg z₂ ∈ Set.Ico 0 (2 * π / w) := by
        change posArg (Completion.extensionEmbedding v₀ _) ∈ Set.Ico 0 (2 * π / w) at hζ_mem
        rwa [heval_emb ⟨ζ, hζ_tor⟩] at hζ_mem
      have hz₂_eq : z₂ = Complex.exp (2 * π * Complex.I * (j / w)) * z₁ := by
        rw [← hrat_val]
        simp only [z₁, z₂, NumberField.Units.coe_mul, map_mul, mul_assoc]
        rw [← mul_assoc (v₀.embedding (ζ₀⁻¹ : (𝓞 K)ˣ))]
        have hinv : v₀.embedding ((ζ₀⁻¹ : (𝓞 K)ˣ) : K) * v₀.embedding (ζ₀ : K) = 1 := by
          rw [← map_mul, ← NumberField.Units.coe_mul, inv_mul_cancel,
            NumberField.Units.coe_one, map_one]
        rw [hinv, one_mul]
      have hnorm_z₁ : 0 < ‖z₁‖ := by
        dsimp only [z₁]
        rw [hprod_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrz.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hrz
      -- Now `z₂ = ‖z₁‖ * exp (i (posArg z₁ + 2π j / w))`, and `posArg z₁ + 2π j / w ∈ [0, 2π)`!
      have hsum_mem : posArg z₁ + (j : ℝ) * (2 * π / w) ∈ Set.Ico 0 (2 * π) := by
        constructor
        · have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith [hz₁_arg.1, hstep_pos]
        · have hj_le : (j : ℝ) + 1 ≤ w := by exact_mod_cast hj_lt
          have h1 : (j : ℝ) * (2 * π / w) + 2 * π / w ≤ 2 * π := by
            have : ((j : ℝ) + 1) * (2 * π / w) ≤ (w : ℝ) * (2 * π / w) :=
              mul_le_mul_of_nonneg_right hj_le hstep_pos.le
            rw [mul_div_cancel₀ _ hw_pos.ne'] at this
            linarith
          linarith [hz₁_arg.2]
      have hz₂_polar : z₂ = (‖z₁‖ : ℂ) *
          Complex.exp (((posArg z₁ + (j : ℝ) * (2 * π / w) : ℝ) : ℂ) * Complex.I) := by
        rw [hz₂_eq]
        conv_lhs => rw [← norm_mul_exp_posArg_mul_I z₁]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have hposArg_z₂ : posArg z₂ = posArg z₁ + (j : ℝ) * (2 * π / w) := by
        rw [hz₂_polar, posArg_mul_exp_I hnorm_z₁ hsum_mem]
      -- Since `posArg z₂ < 2π / w` and `posArg z₁ ≥ 0`, we must have `j = 0`.
      have hj0 : j = 0 := by
        by_contra hj_ne
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj_ne
        have : 2 * π / w ≤ (j : ℝ) * (2 * π / w) := le_mul_of_one_le_left hstep_pos.le hj1
        linarith [hz₁_arg.1, hz₂_arg.2]
      subst hj0
      have hrat_one : v₀.embedding ((ζ * ζ₀⁻¹ : (𝓞 K)ˣ) : K) = 1 := by
        simpa using hrat_val
      have hmul_inv : ζ * ζ₀⁻¹ = 1 :=
        NumberField.Units.coe_injective K (v₀.embedding.injective (by simpa using hrat_one))
      exact mul_inv_eq_one.mp hmul_inv

/-! ### The archimedean fundamental domain $E_0 \subset K_\infty^{\times,1}$ -/

/-- **The archimedean fundamental domain** $E_0 \subset K_\infty^{\times,1}$ for the multiplicative
action of $\mathcal{O}_K^\times$ on $K_\infty^{\times,1}$, associated to a fixed infinite place
$v_0$:
$$E_0 = \{x \in K_\infty^{\times,1} : \mathcal{L}(x) \in P \text{ and }
  x_{v_0} \in \mathrm{torsionSector}(v_0)\}.$$ -/
def archFundamentalDomain (v₀ : InfinitePlace K) : Set (normOne K) :=
  {x | normOneLogHom K (Additive.ofMul x) ∈ logFundamentalBox K ∧
    coord v₀ (x : (InfiniteAdeleRing K)ˣ) ∈ torsionSector v₀}

/-- Membership in `archFundamentalDomain v₀`. -/
@[simp, grind =]
theorem mem_archFundamentalDomain_iff {v₀ : InfinitePlace K} {x : normOne K} :
    x ∈ archFundamentalDomain v₀ ↔
      normOneLogHom K (Additive.ofMul x) ∈ logFundamentalBox K ∧
        coord v₀ (x : (InfiniteAdeleRing K)ˣ) ∈ torsionSector v₀ :=
  Iff.rfl

/-- $E_0$ is contained in $\mathcal{L}^{-1}(P)$. -/
theorem archFundamentalDomain_subset_preimage_logFundamentalBox (v₀ : InfinitePlace K) :
    archFundamentalDomain v₀ ⊆
      (fun x : normOne K ↦ normOneLogHom K (Additive.ofMul x)) ⁻¹' logFundamentalBox K :=
  fun _ hx ↦ hx.1

/-- The preimage $\mathcal{L}^{-1}(\overline{P})$ is compact in $K_\infty^{\times,1}$. -/
theorem isCompact_preimage_closure_logFundamentalBox :
    IsCompact ((fun x : normOne K ↦ normOneLogHom K (Additive.ofMul x)) ⁻¹'
      closure (logFundamentalBox K)) := by
  have h1 := isCompact_preimage_normOneLogHom (isCompact_closure_logFundamentalBox (K := K))
  have hcomp : ((fun x : normOne K ↦ normOneLogHom K (Additive.ofMul x)) ⁻¹'
      closure (logFundamentalBox K)) =
      Additive.toMul '' ((normOneLogHom K) ⁻¹' closure (logFundamentalBox K)) := by
    ext x
    constructor
    · intro hx
      exact ⟨Additive.ofMul x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hcomp]
  exact h1.image continuous_toMul

/-- **Assertion (1a): $E_0$ is relatively compact in $K_\infty^{\times,1}$** (its closure is
compact). -/
theorem isCompact_closure_archFundamentalDomain (v₀ : InfinitePlace K) :
    IsCompact (closure (archFundamentalDomain v₀)) := by
  have hsub : closure (archFundamentalDomain v₀) ⊆
      (fun x : normOne K ↦ normOneLogHom K (Additive.ofMul x)) ⁻¹'
        closure (logFundamentalBox K) := by
    refine closure_minimal ?_ ?_
    · exact (archFundamentalDomain_subset_preimage_logFundamentalBox v₀).trans
        (Set.preimage_mono subset_closure)
    · exact isClosed_closure.preimage (continuous_normOneLogHom.comp continuous_ofMul)
  exact (isCompact_preimage_closure_logFundamentalBox (K := K)).of_isClosed_subset
    isClosed_closure hsub

/-- **Assertion (1b): $E_0$ is relatively compact in $K_\infty^\times$**
(since $K_\infty^{\times,1}$ is closed in $K_\infty^\times$). -/
theorem isCompact_closure_coe_archFundamentalDomain (v₀ : InfinitePlace K) :
    IsCompact (closure ((Subtype.val : normOne K → (InfiniteAdeleRing K)ˣ) ''
      archFundamentalDomain v₀)) := by
  have hcl_eq : closure ((Subtype.val : normOne K → (InfiniteAdeleRing K)ˣ) ''
      archFundamentalDomain v₀) =
      (Subtype.val : normOne K → (InfiniteAdeleRing K)ˣ) ''
        closure (archFundamentalDomain v₀) :=
    (isClosed_normOne (K := K)).isClosedEmbedding_subtypeVal.closure_image_eq _
  rw [hcl_eq]
  exact (isCompact_closure_archFundamentalDomain v₀).image continuous_subtype_val

/-- **Assertion (1c): $E_0$ has nonempty interior in $K_\infty^{\times,1}$.** -/
theorem nonempty_interior_archFundamentalDomain (v₀ : InfinitePlace K) :
    (interior (archFundamentalDomain v₀)).Nonempty := by
  -- Define the open subset `V = L⁻¹(Int P) ∩ {x : coord v₀ x ∈ torsionSectorOpen v₀}`.
  let V : Set (normOne K) :=
    ((fun x : normOne K ↦ normOneLogHom K (Additive.ofMul x)) ⁻¹'
      interior (logFundamentalBox K)) ∩
    {x : normOne K | coord v₀ (x : (InfiniteAdeleRing K)ˣ) ∈ torsionSectorOpen v₀}
  have hV_open : IsOpen V :=
    (isOpen_interior.preimage (continuous_normOneLogHom.comp continuous_ofMul)).inter
      ((isOpen_torsionSectorOpen v₀).preimage
        ((continuous_coord v₀).comp continuous_subtype_val))
  have hV_sub : V ⊆ archFundamentalDomain v₀ := fun x hx ↦
    ⟨interior_subset hx.1, torsionSectorOpen_subset_torsionSector v₀ hx.2⟩
  -- Pick `y ∈ interior (logFundamentalBox K)` and realize it by `x ∈ normOne K` whose
  -- `v₀`-coordinate lies in `torsionSectorOpen v₀`.
  obtain ⟨y, hy⟩ := nonempty_interior_logFundamentalBox (K := K)
  let x₀ : normOne K := (normOneLogSection y).toMul
  have hx₀_log : normOneLogHom K (Additive.ofMul x₀) = y := by
    change normOneLogHom K (normOneLogSection y) = y
    exact normOneLogHom_normOneLogSection y
  -- Replace the `v₀`-coordinate of `x₀` by an element of `torsionSectorOpen v₀` with the same norm.
  let r₀ : ℝ := ‖(coord v₀ (x₀ : (InfiniteAdeleRing K)ˣ) : v₀.Completion)‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr (coord v₀ (x₀ : (InfiniteAdeleRing K)ˣ)).ne_zero
  obtain ⟨u₀, hu₀_mem, hu₀_norm⟩ := exists_mem_torsionSectorOpen_norm_eq v₀ hr₀
  -- Modify `x₀` at `v₀` only: `x₁ = x₀ * ofCompletion v₀ ((coord v₀ x₀)⁻¹ * u₀)`.
  let x₁_raw : (InfiniteAdeleRing K)ˣ :=
    (x₀ : (InfiniteAdeleRing K)ˣ) *
      ofCompletion v₀ ((coord v₀ (x₀ : (InfiniteAdeleRing K)ˣ))⁻¹ * u₀)
  have hx₁_coord_self : coord v₀ x₁_raw = u₀ := by
    simp [x₁_raw]
  have hx₁_coord_ne : ∀ w : InfinitePlace K, w ≠ v₀ →
      coord w x₁_raw = coord w (x₀ : (InfiniteAdeleRing K)ˣ) := by
    intro w hw
    simp [x₁_raw, coord_ofCompletion_of_ne w hw]
  have hx₁_norm_at : ∀ w : InfinitePlace K,
      ‖(coord w x₁_raw : w.Completion)‖ =
        ‖(coord w (x₀ : (InfiniteAdeleRing K)ˣ) : w.Completion)‖ := by
    intro w
    by_cases hw : w = v₀
    · subst hw
      rw [hx₁_coord_self, hu₀_norm]
    · rw [hx₁_coord_ne w hw]
  have hx₁_mem : x₁_raw ∈ normOne K := by
    rw [mem_normOne_iff_prod_eq_one]
    have hx₀_prod := mem_normOne_iff_prod_eq_one.mp x₀.2
    rw [← hx₀_prod]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    simpa only [coe_coord] using congrArg (· ^ w.mult) (hx₁_norm_at w)
  let x₁ : normOne K := ⟨x₁_raw, hx₁_mem⟩
  have hx₁_log : normOneLogHom K (Additive.ofMul x₁) = y := by
    rw [← hx₀_log]
    ext w
    rw [coe_normOneLogHom, coe_normOneLogHom, logHom_apply_eq_mult_mul_log,
      logHom_apply_eq_mult_mul_log]
    have := hx₁_norm_at w
    simp only [coe_coord] at this
    rw [this]
  have hx₁_V : x₁ ∈ V := ⟨by simpa [hx₁_log] using hy, by simpa [x₁, hx₁_coord_self] using hu₀_mem⟩
  exact ⟨x₁, interior_maximal hV_sub hV_open hx₁_V⟩

/-- **Assertion (2): $E_0$ is a strict fundamental domain for $\mathcal{O}_K^\times$ acting on
$K_\infty^{\times,1}$.** Every $x \in K_\infty^{\times,1}$ is uniquely written as
`unitEmbedding K u * y` with $u \in \mathcal{O}_K^\times$ and $y \in E_0$. -/
theorem existsUnique_unit_mul_mem_archFundamentalDomain (v₀ : InfinitePlace K) (x : normOne K) :
    ∃! u : (𝓞 K)ˣ, unitEmbedding K u * x ∈ archFundamentalDomain v₀ := by
  -- Step 1: uniquely determine `u` modulo torsion via `logFundamentalBox K`.
  obtain ⟨v, hv_mem, hv_uniq⟩ :=
    existsUnique_fullUnitLattice_add_mem_logFundamentalBox (normOneLogHom K (Additive.ofMul x))
  obtain ⟨u₀, hu₀⟩ := (TauCeti.mem_fullUnitLattice K v.1).mp v.2
  -- Step 2: adjust `u₀` by a unique root of unity `ζ ∈ torsion K` so `coord v₀` lands in
  -- `torsionSector v₀`.
  let x' : normOne K := unitEmbedding K u₀.toMul * x
  obtain ⟨ζ, hζ_mem, hζ_uniq⟩ :=
    existsUnique_torsion_mul_mem_torsionSector v₀ (coord v₀ (x' : (InfiniteAdeleRing K)ˣ))
  have hlog_eq (w : (𝓞 K)ˣ) :
      normOneLogHom K (Additive.ofMul (unitEmbedding K w * x)) =
        TauCeti.unitLogEmbedding K (Additive.ofMul w) + normOneLogHom K (Additive.ofMul x) := by
    rw [ofMul_mul, map_add, normOneLogHom_unitEmbedding]
  have hcoord_unit (w : (𝓞 K)ˣ) :
      coord v₀ (unitEmbedding K w : (InfiniteAdeleRing K)ˣ) =
        Units.map (algebraMap K v₀.Completion).toMonoidHom
          (Units.map (algebraMap (𝓞 K) K).toMonoidHom w) := by
    apply Units.ext
    rw [coe_coord, coe_unitEmbedding_apply]
    rfl
  refine ⟨ζ.1 * u₀.toMul, ?_, ?_⟩
  · dsimp only
    rw [mem_archFundamentalDomain_iff]
    constructor
    · rw [hlog_eq, ofMul_mul, map_add,
        (TauCeti.unitLogEmbedding_eq_zero_iff K (Additive.ofMul ζ.1)).mpr ζ.2, zero_add]
      simpa only [ofMul_toMul, hu₀] using hv_mem
    · have hmul : coord v₀ ((unitEmbedding K (ζ.1 * u₀.toMul) * x : normOne K) :
          (InfiniteAdeleRing K)ˣ) =
          Units.map (algebraMap K v₀.Completion).toMonoidHom
            (Units.map (algebraMap (𝓞 K) K).toMonoidHom ζ.1) *
            coord v₀ (x' : (InfiniteAdeleRing K)ˣ) := by
        simp only [map_mul, Subgroup.coe_mul, mul_assoc, hcoord_unit, x']
      rw [hmul]
      exact hζ_mem
  · intro u hu
    rw [mem_archFundamentalDomain_iff] at hu
    -- First show `u * u₀⁻¹ ∈ torsion K`.
    have hu_log : (⟨TauCeti.unitLogEmbedding K (Additive.ofMul u),
        (TauCeti.mem_fullUnitLattice K _).mpr ⟨Additive.ofMul u, rfl⟩⟩ :
        TauCeti.fullUnitLattice K) = v :=
      hv_uniq _ (by simpa only [hlog_eq] using hu.1)
    have hlog_same : TauCeti.unitLogEmbedding K (Additive.ofMul u) =
        TauCeti.unitLogEmbedding K u₀ := by
      rw [hu₀]
      exact congrArg Subtype.val hu_log
    have htor : u * u₀.toMul⁻¹ ∈ NumberField.Units.torsion K := by
      change (Additive.ofMul (u * u₀.toMul⁻¹)).toMul ∈ NumberField.Units.torsion K
      rw [← TauCeti.unitLogEmbedding_eq_zero_iff K (Additive.ofMul (u * u₀.toMul⁻¹))]
      rw [ofMul_mul, ofMul_inv, map_add, map_neg, hlog_same, ofMul_toMul, add_neg_cancel]
    -- Then `⟨u * u₀⁻¹, htor⟩` satisfies the torsion sector condition for `x'`.
    have hsec : Units.map (algebraMap K v₀.Completion).toMonoidHom
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom (u * u₀.toMul⁻¹)) *
        coord v₀ (x' : (InfiniteAdeleRing K)ˣ) ∈ torsionSector v₀ := by
      have heq : Units.map (algebraMap K v₀.Completion).toMonoidHom
          (Units.map (algebraMap (𝓞 K) K).toMonoidHom (u * u₀.toMul⁻¹)) *
          coord v₀ (x' : (InfiniteAdeleRing K)ˣ) =
          coord v₀ ((unitEmbedding K u * x : normOne K) : (InfiniteAdeleRing K)ˣ) := by
        rw [← hcoord_unit]
        simp only [x', Subgroup.coe_mul, map_mul, ← mul_assoc]
        congr 1
        rw [mul_assoc, map_inv, Subgroup.coe_inv, map_inv, inv_mul_cancel, mul_one]
      rw [heq]
      exact hu.2
    have hζ_eq : (⟨u * u₀.toMul⁻¹, htor⟩ : NumberField.Units.torsion K) = ζ := hζ_uniq _ hsec
    have hval : u * u₀.toMul⁻¹ = ζ.1 := congrArg Subtype.val hζ_eq
    exact eq_mul_of_mul_inv_eq hval

/-- Covering form of Assertion (2):
$\bigcup_{u \in \mathcal{O}_K^\times} u \cdot E_0 = K_\infty^{\times,1}$. -/
theorem iUnion_unitEmbedding_mul_archFundamentalDomain (v₀ : InfinitePlace K) :
    (⋃ u : (𝓞 K)ˣ, (fun y : normOne K ↦ unitEmbedding K u * y) '' archFundamentalDomain v₀) =
      Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨u, hu, -⟩ := existsUnique_unit_mul_mem_archFundamentalDomain v₀ x
  exact ⟨u⁻¹, unitEmbedding K u * x, hu, by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩

/-- Pairwise disjointness form of Assertion (2): distinct global units give disjoint translates of
$E_0$. -/
theorem pairwise_disjoint_unitEmbedding_mul_archFundamentalDomain (v₀ : InfinitePlace K) :
    Pairwise (Function.onFun Disjoint fun u : (𝓞 K)ˣ ↦
      (fun y : normOne K ↦ unitEmbedding K u * y) '' archFundamentalDomain v₀) := by
  intro u₁ u₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
  dsimp only at hxy
  have h1 : unitEmbedding K u₁⁻¹ * (unitEmbedding K u₁ * y₁) ∈ archFundamentalDomain v₀ := by
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have h2 : unitEmbedding K u₂⁻¹ * (unitEmbedding K u₁ * y₁) ∈ archFundamentalDomain v₀ := by
    rw [← hxy, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact hy₂
  have huniq := (existsUnique_unit_mul_mem_archFundamentalDomain v₀
    (unitEmbedding K u₁ * y₁)).unique h1 h2
  exact hne (inv_injective huniq)

/-- **Assertion (3): Local finiteness of unit translates of $\overline{E_0}$.** For every compact
subset $C \subset K_\infty^{\times,1}$, only finitely many global units $u \in \mathcal{O}_K^\times$
satisfy $(u \cdot \overline{E_0}) \cap C \neq \emptyset$. -/
theorem finite_unit_mul_closure_archFundamentalDomain_inter (v₀ : InfinitePlace K)
    {C : Set (normOne K)} (hC : IsCompact C) :
    {u : (𝓞 K)ˣ |
      ((fun y : normOne K ↦ unitEmbedding K u * y) ''
        closure (archFundamentalDomain v₀) ∩ C).Nonempty}.Finite := by
  -- Project to `H_log` using `normOneLogHom`; the fibers of `unitLogEmbedding` are finite cosets
  -- of `torsion K`.
  let f : (𝓞 K)ˣ → TauCeti.fullUnitLattice K := fun u ↦
    ⟨TauCeti.unitLogEmbedding K (Additive.ofMul u),
      (TauCeti.mem_fullUnitLattice K _).mpr ⟨Additive.ofMul u, rfl⟩⟩
  let LC : Set (logHyperplane K) :=
    (fun y : normOne K ↦ normOneLogHom K (Additive.ofMul y)) '' C
  have hLC : IsCompact LC := hC.image (continuous_normOneLogHom.comp continuous_ofMul)
  let S_lat : Set (TauCeti.fullUnitLattice K) :=
    {v | ((fun x ↦ (v : logHyperplane K) + x) '' closure (logFundamentalBox K) ∩ LC).Nonempty}
  have hS_lat : S_lat.Finite :=
    finite_fullUnitLattice_add_closure_logFundamentalBox_inter hLC
  have hsub : {u : (𝓞 K)ˣ |
      ((fun y : normOne K ↦ unitEmbedding K u * y) ''
        closure (archFundamentalDomain v₀) ∩ C).Nonempty} ⊆ f ⁻¹' S_lat := by
    rintro u ⟨z, ⟨y, hy, rfl⟩, hzC⟩
    have hyP : normOneLogHom K (Additive.ofMul y) ∈ closure (logFundamentalBox K) := by
      have hcont : Continuous (fun w : normOne K ↦ normOneLogHom K (Additive.ofMul w)) :=
        continuous_normOneLogHom.comp continuous_ofMul
      have hmem := image_closure_subset_closure_image hcont ⟨y, hy, rfl⟩
      exact closure_mono (Set.image_subset_iff.mpr
        (archFundamentalDomain_subset_preimage_logFundamentalBox v₀)) hmem
    refine ⟨normOneLogHom K (Additive.ofMul (unitEmbedding K u * y)), ?_, ⟨_, hzC, rfl⟩⟩
    refine ⟨normOneLogHom K (Additive.ofMul y), hyP, ?_⟩
    rw [ofMul_mul, map_add, normOneLogHom_unitEmbedding]
  refine (Set.Finite.preimage' hS_lat ?_).subset hsub
  intro v _
  -- Each fiber of `f` has cardinality at most `#(torsion K)`, hence is finite.
  by_cases hne : (f ⁻¹' {v}).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hfiber : f ⁻¹' {v} ⊆ (fun ζ : NumberField.Units.torsion K ↦ ζ.1 * u₀) '' Set.univ := by
      intro u hu
      have heq : TauCeti.unitLogEmbedding K (Additive.ofMul u) =
          TauCeti.unitLogEmbedding K (Additive.ofMul u₀) := by
        have h1 : f u = v := hu
        have h2 : f u₀ = v := hu₀
        exact congrArg Subtype.val (h1.trans h2.symm)
      have htor : u * u₀⁻¹ ∈ NumberField.Units.torsion K := by
        change (Additive.ofMul (u * u₀⁻¹)).toMul ∈ NumberField.Units.torsion K
        rw [← TauCeti.unitLogEmbedding_eq_zero_iff K (Additive.ofMul (u * u₀⁻¹))]
        rw [ofMul_mul, ofMul_inv, map_add, map_neg, heq, add_neg_cancel]
      exact ⟨⟨u * u₀⁻¹, htor⟩, Set.mem_univ _, inv_mul_cancel_right u u₀⟩
    exact (Set.finite_univ.image _).subset hfiber
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- Variant of Assertion (3) for translates of $E_0$ itself meeting any compact subset of
$K_\infty^{\times,1}$. -/
theorem finite_unit_mul_archFundamentalDomain_inter (v₀ : InfinitePlace K)
    {C : Set (normOne K)} (hC : IsCompact C) :
    {u : (𝓞 K)ˣ |
      ((fun y : normOne K ↦ unitEmbedding K u * y) ''
        archFundamentalDomain v₀ ∩ C).Nonempty}.Finite :=
  (finite_unit_mul_closure_archFundamentalDomain_inter v₀ hC).subset fun _ ⟨z, ⟨y, hy, hzy⟩, hzC⟩ ↦
    ⟨z, ⟨y, subset_closure hy, hzy⟩, hzC⟩

/-! ### Compact-ray properties for $K_{v_0} \cdot \overline{E_0}$ in $K_\infty^\times$ -/

/-- The product subset $K_{v_0} \cdot \overline{E_0} \subset K_\infty^\times$ formed from a subset
$K_{v_0} \subset \mathbb{R}_{>0}$ (embedded along the ray $T_{v_0,\infty}$) and the closure
$\overline{E_0} \subset K_\infty^{\times,1}$. -/
def rayMulClosureDomain (v₀ : InfinitePlace K) (K₀ : Set ℝ≥0ˣ) : Set (InfiniteAdeleRing K)ˣ :=
  {z | ∃ t ∈ K₀, ∃ y ∈ closure (archFundamentalDomain v₀),
    posRay K v₀ t * (y : (InfiniteAdeleRing K)ˣ) = z}

/-- `rayMulClosureDomain v₀ K₀` is the image of $\overline{E_0} \times K_0$ under the splitting
homeomorphism `(normOneProdEquiv v₀).symm`. -/
theorem rayMulClosureDomain_eq_image (v₀ : InfinitePlace K) (K₀ : Set ℝ≥0ˣ) :
    rayMulClosureDomain v₀ K₀ =
      (normOneProdEquiv v₀).symm '' (closure (archFundamentalDomain v₀) ×ˢ K₀) :=
  posRay_mul_coe_eq_image v₀ K₀ (closure (archFundamentalDomain v₀))

/-- **Compactness of $K_{v_0} \cdot \overline{E_0}$**: if $K_{v_0} \subset \mathbb{R}_{>0}$ is
compact, then $K_{v_0} \cdot \overline{E_0}$ is compact in $K_\infty^\times$. -/
theorem isCompact_rayMulClosureDomain (v₀ : InfinitePlace K) {K₀ : Set ℝ≥0ˣ} (hK₀ : IsCompact K₀) :
    IsCompact (rayMulClosureDomain v₀ K₀) := by
  rw [rayMulClosureDomain_eq_image]
  exact ((isCompact_closure_archFundamentalDomain v₀).prod hK₀).image
    (normOneProdEquiv v₀).symm.continuous

/-- **Nonempty interior in $K_\infty^\times$**: if $K_{v_0}$ has nonempty interior in
$\mathbb{R}_{>0}$, then $K_{v_0} \cdot \overline{E_0}$ has nonempty interior in
$K_\infty^\times$. -/
theorem nonempty_interior_rayMulClosureDomain (v₀ : InfinitePlace K) {K₀ : Set ℝ≥0ˣ}
    (hK₀ : (interior K₀).Nonempty) :
    (interior (rayMulClosureDomain v₀ K₀)).Nonempty := by
  rw [rayMulClosureDomain_eq_image]
  have himg : interior ((normOneProdEquiv v₀).symm ''
      (closure (archFundamentalDomain v₀) ×ˢ K₀)) =
      (normOneProdEquiv v₀).symm ''
        interior (closure (archFundamentalDomain v₀) ×ˢ K₀) :=
    ((normOneProdEquiv v₀).symm.toHomeomorph.image_interior _).symm
  rw [himg, interior_prod_eq]
  have hE₀ : (interior (closure (archFundamentalDomain v₀))).Nonempty :=
    (nonempty_interior_archFundamentalDomain v₀).mono (interior_mono subset_closure)
  exact (hE₀.prod hK₀).image _

/-- **Disjointness from the coordinate hyperplanes**: viewed in $K_\infty$,
$K_{v_0} \cdot \overline{E_0}$ is disjoint from $\bigcup_{v \mid \infty} H_v$. -/
theorem disjoint_coe_rayMulClosureDomain_iUnion_coordHyperplane (v₀ : InfinitePlace K)
    (K₀ : Set ℝ≥0ˣ) :
    Disjoint ((Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) ''
        rayMulClosureDomain v₀ K₀)
      (⋃ w : InfinitePlace K, coordHyperplane w) :=
  disjoint_image_coe_iUnion_coordHyperplane _

/-- **Equality of interiors in $K_\infty^\times$ and $K_\infty$**: viewed in $K_\infty$, the
interior of $K_{v_0} \cdot \overline{E_0}$ in $K_\infty$ coincides with the image of its interior
in $K_\infty^\times$. -/
theorem interior_coe_rayMulClosureDomain_eq (v₀ : InfinitePlace K) (K₀ : Set ℝ≥0ˣ) :
    interior ((Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) ''
        rayMulClosureDomain v₀ K₀) =
      (Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) ''
        interior (rayMulClosureDomain v₀ K₀) :=
  interior_image_coe _

/-- **Nonempty interior in $K_\infty$**: if $K_{v_0}$ has nonempty interior in $\mathbb{R}_{>0}$,
then $K_{v_0} \cdot \overline{E_0}$ has nonempty interior inside $K_\infty$. -/
theorem nonempty_interior_coe_rayMulClosureDomain (v₀ : InfinitePlace K) {K₀ : Set ℝ≥0ˣ}
    (hK₀ : (interior K₀).Nonempty) :
    (interior ((Units.val : (InfiniteAdeleRing K)ˣ → InfiniteAdeleRing K) ''
      rayMulClosureDomain v₀ K₀)).Nonempty := by
  rw [interior_coe_rayMulClosureDomain_eq]
  exact (nonempty_interior_rayMulClosureDomain v₀ hK₀).image _

end NumberField.InfiniteIdele
