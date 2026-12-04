module

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Cup

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import PaperLib.AlgebraicTopology.ConfigurationSpace.CohenBraidBridge
import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.Twisted.ConstantNaturality

/-!
# Infinite Configuration Contractibility and Cohen's Prime Configuration Cohomology

This module develops, under standard Lean axioms together with one atomic published pillar from
F. R. Cohen (1973, 1976), the equivariant/twisted cohomology infrastructure and odd-prime
cohomology decompositions of Euclidean unordered configuration spaces
$\mathrm{F}(\mathbb{R}^d, p)/\mathfrak{S}_p$:

1. **Contractibility of $\mathrm{F}(\mathbb{R}^\infty, n)$ and stabilization maps** (proved under
   standard Lean axioms):
   - `PaperLib.AlgebraicTopology.instContractibleSpaceOrderedConfigHilbert`: explicit two-stage
     linear contraction of $\mathrm{F}(\ell^2(\mathbb{N}, \mathbb{R}), n)$ via the isometric
     Hilbert right shift $(1 - t)\mathrm{id} + t S$ followed by straight-line interpolation to the
     first-axis basepoint $i \mapsto i\,e_0$, realizing $\mathrm{F}(\mathbb{R}^\infty, n) \to
     \mathrm{F}(\mathbb{R}^\infty, n)/\mathfrak{S}_n$ as a contractible free
     $\mathfrak{S}_n$-cover.
   - `PaperLib.AlgebraicTopology.euclideanToHilbert`,
     `PaperLib.AlgebraicTopology.orderedConfigStabilizeHilbert`, and
     `PaperLib.AlgebraicTopology.unorderedConfigStabilizeHilbert`: $\mathfrak{S}_n$-equivariant
     stabilization maps $\iota_{d, n}$ and $\iota_{d, n}/\mathfrak{S}_n$.
2. **Sign-power module $\mathcal{F}_n(q)$, self-duality, and twisted configuration cohomology**
   (proved under standard Lean axioms):
   - `PaperLib.AlgebraicTopology.paritySignRep`: the rank-$1$ $\mathfrak{S}_n$-representation
     $\mathcal{F}_n(q)$ over $R$ with action $\pi \cdot x = \mathrm{sgn}(\pi)^q x$, together with
     `paritySignRepEvenIsoTrivial` (`Even q`), `paritySignRepCharTwoIsoTrivial` (`CharP R 2`),
     self-duality `ihomParitySignRepIso` ($\mathrm{Hom}_R(\mathcal{F}_n(q), R) \cong
     \mathcal{F}_n(q)$), and the concrete nontriviality witness `paritySignRep_three_nontrivial` for
     odd $q$ in characteristic $3$.
   - `PaperLib.AlgebraicTopology.unorderedConfigLocalSystem`,
     `PaperLib.AlgebraicTopology.unorderedConfigTwistedCohomology`, and the untwisting isomorphisms
     `PaperLib.AlgebraicTopology.unorderedConfigTwistedCohomologyEvenIso` and
     `PaperLib.AlgebraicTopology.unorderedConfigTwistedCohomologyCharTwoIso`, together with the
     classifying-space comparison
     `PaperLib.AlgebraicTopology.unorderedConfigHilbertTwistedCohomologyIsoGroupCohomology`
     ($H^k(\mathrm{F}(\mathbb{R}^\infty, n)/\mathfrak{S}_n; \mathcal{F}_n(q)) \cong
     H^k(\mathfrak{S}_n; \mathcal{F}_n(q))$), geometric stabilization pullback
     `PaperLib.AlgebraicTopology.unorderedConfigStabilizeTwistedPullback`, and untwisted-on-twisted
     cup-product action `PaperLib.AlgebraicTopology.unorderedConfigUntwistedCupAction`.
3. **Connected $\sqcap$-product algebras and Cohen's exterior fiber algebra** (proved under
   standard Lean axioms):
   - `PaperLib.AlgebraicTopology.ConnectedWedgeSubalgebra`: augmented fiber-product subalgebra
     $A \sqcap B = \{(a, b) \in A \times B : \varepsilon_A(a) = \varepsilon_B(b)\}$, with projection
     algebra homomorphisms `connectedWedgeFst`, `connectedWedgeSnd` and cross-annihilation
     `connectedWedgeInl_mul_connectedWedgeInr` ($A_+ \cdot B_+ = 0$).
   - `PaperLib.AlgebraicTopology.cohenFiberAlg`: $\Lambda_R(a)$ ($\deg a = d - 1$) when `Even d`
     and $R$ when `Odd d`, with augmentation `cohenFiberAug` and nonvanishing generator
     `cohenFiberGen_ne_zero`.
4. **Cohen's unified odd-prime twisted configuration cohomology theorem (1973, 1976)**
   (`megatheorem`) and its two derived corollaries:
   - `PaperLib.AlgebraicTopology.cohen_primeUnorderedConfig_twisted_cohomology`: for $d \ge 2$,
     odd prime $p$, and arbitrary twist exponent $q \in \mathbb{N}$,
     $(\iota_{d, p}/\mathfrak{S}_p)^*$ is injective for $k \le (d - 1)(p - 1)$, zero for
     $k \ge (d - 1)(p - 1) + 1$, surjective in every degree when `Odd (d + q)`, and when
     `Even (d + q)` surjective away from degree $m_0 = d - 1$ (`Even q`) or
     $m_0 = \frac{1}{2}(d - 1)(p - 1)$ (`Odd q`) with a complementary nonzero class $\lambda$
     cup-annihilated by all positive-degree untwisted classes.
   - `PaperLib.AlgebraicTopology.cohen_primeUnorderedConfig_even_cohomology` (derived corollary):
     for $d \ge 2$ and odd prime $p$, $H^*(\mathrm{F}(\mathbb{R}^d, p)/\mathfrak{S}_p; \mathbb{F}_p)
     \cong A_d \sqcap \mathrm{im}(\iota_{d, p}/\mathfrak{S}_p)^*$ as $\mathbb{F}_p$-algebras.
   - `PaperLib.AlgebraicTopology.cohen_primeUnorderedConfig_odd_cohomology` (derived corollary):
     specialization to odd $q$.

## Main definitions

- `PaperLib.AlgebraicTopology.HilbertInfty`,
  `PaperLib.AlgebraicTopology.hilbertRightShiftIso`,
  `PaperLib.AlgebraicTopology.instContractibleSpaceOrderedConfigHilbert`
- `PaperLib.AlgebraicTopology.euclideanToHilbert`,
  `PaperLib.AlgebraicTopology.orderedConfigStabilizeHilbert`,
  `PaperLib.AlgebraicTopology.unorderedConfigStabilizeHilbert`
- `PaperLib.AlgebraicTopology.paritySignRepresentation`,
  `PaperLib.AlgebraicTopology.paritySignRep`,
  `PaperLib.AlgebraicTopology.paritySignRepEvenIsoTrivial`,
  `PaperLib.AlgebraicTopology.paritySignRepCharTwoIsoTrivial`,
  `PaperLib.AlgebraicTopology.ihomParitySignRepIso`
- `PaperLib.AlgebraicTopology.unorderedConfigLocalSystem`,
  `PaperLib.AlgebraicTopology.unorderedConfigTwistedCohomology`,
  `PaperLib.AlgebraicTopology.unorderedConfigTwistedCohomologyEvenIso`,
  `PaperLib.AlgebraicTopology.unorderedConfigTwistedCohomologyCharTwoIso`,
  `PaperLib.AlgebraicTopology.unorderedConfigHilbertTwistedCohomologyIsoGroupCohomology`,
  `PaperLib.AlgebraicTopology.unorderedConfigStabilizeTwistedPullback`,
  `PaperLib.AlgebraicTopology.unorderedConfigUntwistedCupAction`
- `PaperLib.AlgebraicTopology.ConnectedWedgeSubalgebra`,
  `PaperLib.AlgebraicTopology.connectedWedgeFst`,
  `PaperLib.AlgebraicTopology.connectedWedgeSnd`,
  `PaperLib.AlgebraicTopology.connectedWedgeInl`,
  `PaperLib.AlgebraicTopology.connectedWedgeInr`
- `PaperLib.AlgebraicTopology.cohenFiberModule`,
  `PaperLib.AlgebraicTopology.cohenFiberAlg`,
  `PaperLib.AlgebraicTopology.cohenFiberAug`,
  `PaperLib.AlgebraicTopology.cohenFiberGen`,
  `PaperLib.AlgebraicTopology.cohenFiberAlgOddEquiv`
- `PaperLib.AlgebraicTopology.singularCohomologyAugmentation`,
  `PaperLib.AlgebraicTopology.euclideanStandardOrderedConfig`

## Main results

- `PaperLib.AlgebraicTopology.instContractibleSpaceOrderedConfigHilbert`
- `PaperLib.AlgebraicTopology.unorderedConfigTwistedCohomologyEvenIso`
- `PaperLib.AlgebraicTopology.unorderedConfigTwistedCohomologyCharTwoIso`
- `PaperLib.AlgebraicTopology.unorderedConfigHilbertTwistedCohomologyIsoGroupCohomology`
- `PaperLib.AlgebraicTopology.connectedWedgeInl_mul_connectedWedgeInr`
- `PaperLib.AlgebraicTopology.cohenFiberGen_ne_zero`
- `PaperLib.AlgebraicTopology.paritySignRep_three_nontrivial`
- `PaperLib.AlgebraicTopology.cohen_primeUnorderedConfig_twisted_cohomology`
- `PaperLib.AlgebraicTopology.cohen_primeUnorderedConfig_even_cohomology`
- `PaperLib.AlgebraicTopology.cohen_primeUnorderedConfig_odd_cohomology`

## References

- F. R. Cohen, *Cohomology of braid spaces*, Bull. Amer. Math. Soc. **79** (1973), 763–766,
  doi:10.1090/s0002-9904-1973-13306-3.
- F. R. Cohen, T. J. Lada, and J. P. May, *The Homology of Iterated Loop Spaces*, Lecture Notes
  in Mathematics **533**, Springer, Berlin, 1976, doi:10.1007/bfb0080464.
- E. R. Fadell and S. Y. Husseini, *Geometry and Topology of Configuration Spaces*, Springer
  Monographs in Mathematics, Springer, Berlin, 2001, doi:10.1007/978-3-642-56446-8.

## Tags

configuration space, braid space, symmetric group, twisted cohomology, Cohen
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology TauCeti TauCeti.LocalCoefficientSystem
open PaperLib.Topology
open scoped ENNReal

namespace PaperLib.AlgebraicTopology

/-! ### 1. Contractibility of $\mathrm{F}(\mathbb{R}^\infty, n)$ and Stabilization Maps -/

/-- Separable Hilbert model $\mathbb{R}^\infty := \ell^2(\mathbb{N}, \mathbb{R})$. -/
abbrev HilbertInfty : Type :=
  lp (fun _ : ℕ ↦ ℝ) 2

private def hilbertShiftSeq (v : HilbertInfty) : ℕ → ℝ
  | 0 => 0
  | n + 1 => v n

private lemma memℓp_hilbertShiftSeq (v : HilbertInfty) : Memℓp (hilbertShiftSeq v) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  obtain ⟨S, hS⟩ := v.2.summable hp
  have hS' : HasSum (fun n : ℕ ↦ ‖hilbertShiftSeq v n‖ ^ (2 : ℝ≥0∞).toReal) S := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [hilbertShiftSeq] using hS
  exact memℓp_gen hS'.summable

/-- Isometric right-shift operator $S \colon \ell^2(\mathbb{N}, \mathbb{R}) \to
\ell^2(\mathbb{N}, \mathbb{R})$, $(v_0, v_1, \dots) \mapsto (0, v_0, v_1, \dots)$. -/
def hilbertRightShiftIso : HilbertInfty →ₗᵢ[ℝ] HilbertInfty where
  toFun v := ⟨hilbertShiftSeq v, memℓp_hilbertShiftSeq v⟩
  map_add' u v := by
    ext k
    change hilbertShiftSeq (u + v) k = hilbertShiftSeq u k + hilbertShiftSeq v k
    cases k <;> simp [hilbertShiftSeq]
  map_smul' c v := by
    ext k
    change hilbertShiftSeq (c • v) k = c * hilbertShiftSeq v k
    cases k <;> simp [hilbertShiftSeq]
  norm_map' v := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    obtain ⟨S, hS⟩ := v.2.summable hp
    have hS' : HasSum (fun n : ℕ ↦ ‖hilbertShiftSeq v n‖ ^ (2 : ℝ≥0∞).toReal) S := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [hilbertShiftSeq] using hS
    exact hS'.tsum_eq.trans hS.tsum_eq.symm

@[simp]
theorem hilbertRightShiftIso_apply_zero (v : HilbertInfty) :
    (hilbertRightShiftIso v : ℕ → ℝ) 0 = 0 :=
  (rfl)

@[simp]
theorem hilbertRightShiftIso_apply_succ (v : HilbertInfty) (n : ℕ) :
    (hilbertRightShiftIso v : ℕ → ℝ) (n + 1) = v n :=
  (rfl)

private lemma hilbertShift_interp_injective (t : unitInterval) :
    Function.Injective (fun v : HilbertInfty ↦
      (1 - (t : ℝ)) • v + (t : ℝ) • hilbertRightShiftIso v) := by
  intro u v huv
  let w : HilbertInfty := u - v
  have hw0 : (1 - (t : ℝ)) • w + (t : ℝ) • hilbertRightShiftIso w = 0 := by
    dsimp only [w]
    rw [smul_sub, map_sub, smul_sub, ← add_sub_add_comm]
    exact sub_eq_zero.mpr huv
  suffices h : w = 0 by exact sub_eq_zero.mp h
  by_cases ht1 : (t : ℝ) = 1
  · rw [ht1, sub_self, zero_smul, zero_add, one_smul] at hw0
    exact hilbertRightShiftIso.injective (hw0.trans (map_zero _).symm)
  · have h1t : (1 - (t : ℝ)) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    have hcoord : ∀ k : ℕ, (w : ℕ → ℝ) k = 0 := by
      intro k
      induction k with
      | zero =>
        have h0 := congrArg (fun x : HilbertInfty ↦ (x : ℕ → ℝ) 0) hw0
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hilbertRightShiftIso_apply_zero, mul_zero, add_zero, lp.coeFn_zero, Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_left h1t
      | succ k ih =>
        have hk := congrArg (fun x : HilbertInfty ↦ (x : ℕ → ℝ) (k + 1)) hw0
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hilbertRightShiftIso_apply_succ, ih, mul_zero, add_zero, lp.coeFn_zero,
          Pi.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left h1t
    ext k
    exact hcoord k

private def hilbertConfigBasepoint (n : ℕ) :
    OrderedConfigurationSpace HilbertInfty (Fin n) :=
  ⟨fun i : Fin n ↦ lp.single 2 0 (i.1 : ℝ), fun i j hij ↦ by
    have h0 := congrArg (fun x : HilbertInfty ↦ (x : ℕ → ℝ) 0) hij
    simp only [lp.single_apply_self] at h0
    exact Fin.ext (Nat.cast_injective h0)⟩

/-- **Contractibility of $\mathrm{F}(\mathbb{R}^\infty, n)$**: for every $n \in \mathbb{N}$, the
ordered configuration space `OrderedConfigurationSpace HilbertInfty (Fin n)` is contractible. -/
instance instContractibleSpaceOrderedConfigHilbert (n : ℕ) :
    ContractibleSpace (OrderedConfigurationSpace HilbertInfty (Fin n)) := by
  rw [contractible_iff_id_nullhomotopic]
  let shiftConfig :
      C(OrderedConfigurationSpace HilbertInfty (Fin n),
        OrderedConfigurationSpace HilbertInfty (Fin n)) :=
    Topology.OrderedConfigurationSpace.mapOfEmbedding hilbertRightShiftIso.isEmbedding
  let H₁ : ContinuousMap.Homotopy
      (ContinuousMap.id (OrderedConfigurationSpace HilbertInfty (Fin n))) shiftConfig :=
    { toFun := fun tp ↦
        ⟨fun i ↦ (1 - (tp.1 : ℝ)) • tp.2 i + (tp.1 : ℝ) • hilbertRightShiftIso (tp.2 i),
          fun i j hij ↦ tp.2.injective (hilbertShift_interp_injective tp.1 hij)⟩
      continuous_toFun :=
        Topology.OrderedConfigurationSpace.continuous_iff.mpr fun i ↦
          ((((continuous_const (y := (1 : ℝ))).sub
              (continuous_subtype_val.comp continuous_fst)).smul
            ((OrderedConfigurationSpace.continuous_eval i).comp continuous_snd)).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (hilbertRightShiftIso.continuous.comp
                ((OrderedConfigurationSpace.continuous_eval i).comp continuous_snd))))
      map_zero_left := fun p ↦ Topology.OrderedConfigurationSpace.ext fun i ↦ by
        simp
      map_one_left := fun p ↦ Topology.OrderedConfigurationSpace.ext fun i ↦ by
        simp [shiftConfig] }
  let H₂ : ContinuousMap.Homotopy shiftConfig
      (ContinuousMap.const _ (hilbertConfigBasepoint n)) :=
    { toFun := fun sp ↦
        ⟨fun i ↦
            (1 - (sp.1 : ℝ)) • hilbertRightShiftIso (sp.2 i) +
              (sp.1 : ℝ) • lp.single 2 0 (i.1 : ℝ),
          fun i j hij ↦ by
            by_cases hs0 : (sp.1 : ℝ) = 0
            · simp only [hs0, sub_zero, one_smul, zero_smul, add_zero] at hij
              exact sp.2.injective (hilbertRightShiftIso.injective hij)
            · have h0 := congrArg (fun x : HilbertInfty ↦ (x : ℕ → ℝ) 0) hij
              simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                hilbertRightShiftIso_apply_zero, mul_zero, zero_add, lp.single_apply_self] at h0
              exact Fin.ext (Nat.cast_injective ((mul_right_inj' hs0).mp h0))⟩
      continuous_toFun :=
        Topology.OrderedConfigurationSpace.continuous_iff.mpr fun i ↦
          ((((continuous_const (y := (1 : ℝ))).sub
              (continuous_subtype_val.comp continuous_fst)).smul
            (hilbertRightShiftIso.continuous.comp
              ((OrderedConfigurationSpace.continuous_eval i).comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
      map_zero_left := fun p ↦ Topology.OrderedConfigurationSpace.ext fun i ↦ by
        simp [shiftConfig]
      map_one_left := fun p ↦ Topology.OrderedConfigurationSpace.ext fun i ↦ by
        simp [hilbertConfigBasepoint]
        rfl }
  exact ⟨hilbertConfigBasepoint n, ContinuousMap.Homotopic.trans ⟨H₁⟩ ⟨H₂⟩⟩

private def zeroPadHilbertSeq (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  if h : n < d then v ⟨n, h⟩ else 0

private lemma memℓp_zeroPadHilbertSeq (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    Memℓp (zeroPadHilbertSeq d v) 2 := by
  refine memℓp_gen (hasSum_sum_of_ne_finset_zero (s := Finset.range d) fun n hn ↦ ?_).summable
  have hge : ¬ n < d := by simpa [Finset.mem_range] using hn
  simp [zeroPadHilbertSeq, hge]

/-- Canonical linear isometric inclusion $\mathbb{R}^d \hookrightarrow \ell^2(\mathbb{N},
\mathbb{R})$ padding trailing coordinates with $0$. -/
def euclideanToHilbert (d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] HilbertInfty where
  toFun v := ⟨zeroPadHilbertSeq d v, memℓp_zeroPadHilbertSeq d v⟩
  map_add' u v := by
    ext n; simp only [lp.coeFn_add, Pi.add_apply, zeroPadHilbertSeq]; split_ifs <;> simp
  map_smul' c v := by
    ext n; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, zeroPadHilbertSeq]
    split_ifs <;> simp
  norm_map' v := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, h2, EuclideanSpace.norm_eq]
    have htsum : (∑' n : ℕ, ‖zeroPadHilbertSeq d v n‖ ^ (2 : ℝ)) =
        ∑ i : Fin d, ‖v i‖ ^ 2 := by
      rw [tsum_eq_sum (s := Finset.range d)]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i : ℕ) < d := i.2
        simp [zeroPadHilbertSeq, hi]
      · intro n hn
        have hge : ¬ n < d := by simpa [Finset.mem_range] using hn
        simp [zeroPadHilbertSeq, hge]
    change (∑' n : ℕ, ‖zeroPadHilbertSeq d v n‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = _
    rw [htsum, ← Real.sqrt_eq_rpow]

@[simp]
theorem euclideanToHilbert_apply_lt {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : n < d) :
    (euclideanToHilbert d v : ℕ → ℝ) n = v ⟨n, hn⟩ := by
  change zeroPadHilbertSeq d v n = v ⟨n, hn⟩
  simp [zeroPadHilbertSeq, hn]

@[simp]
theorem euclideanToHilbert_apply_ge {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : d ≤ n) :
    (euclideanToHilbert d v : ℕ → ℝ) n = 0 := by
  have hge : ¬ n < d := not_lt.mpr hn
  change zeroPadHilbertSeq d v n = 0
  simp [zeroPadHilbertSeq, hge]

/-- Ordered stabilization map $\iota_{d, n} \colon \mathrm{F}(\mathbb{R}^d, n) \to
\mathrm{F}(\mathbb{R}^\infty, n)$. -/
def orderedConfigStabilizeHilbert (d n : ℕ) :
    C(OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n),
      OrderedConfigurationSpace HilbertInfty (Fin n)) :=
  Topology.OrderedConfigurationSpace.mapOfEmbedding (euclideanToHilbert d).isEmbedding

@[simp]
theorem orderedConfigStabilizeHilbert_apply (d n : ℕ)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) (i : Fin n) :
    orderedConfigStabilizeHilbert d n p i = euclideanToHilbert d (p i) := by
  simp [orderedConfigStabilizeHilbert]

theorem orderedConfigStabilizeHilbert_smul (d n : ℕ) (σ : Equiv.Perm (Fin n))
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) :
    orderedConfigStabilizeHilbert d n (σ • p) = σ • orderedConfigStabilizeHilbert d n p :=
  Topology.OrderedConfigurationSpace.ext fun i ↦ by
    simp [orderedConfigStabilizeHilbert]

/-- Unordered stabilization map $\iota_{d, n}/\mathfrak{S}_n \colon \mathrm{F}(\mathbb{R}^d, n) /
\mathfrak{S}_n \to \mathrm{F}(\mathbb{R}^\infty, n)/\mathfrak{S}_n$. -/
def unorderedConfigStabilizeHilbert (d n : ℕ) :
    C(Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n),
      Topology.UnorderedConfigurationSpace HilbertInfty (Fin n)) :=
  Topology.UnorderedConfigurationSpace.mapOfEmbedding (euclideanToHilbert d).isEmbedding

@[simp]
theorem unorderedConfigStabilizeHilbert_mk (d n : ℕ)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) :
    unorderedConfigStabilizeHilbert d n (Topology.UnorderedConfigurationSpace.mk p) =
      Topology.UnorderedConfigurationSpace.mk (orderedConfigStabilizeHilbert d n p) :=
  Topology.UnorderedConfigurationSpace.mapOfEmbedding_mk (euclideanToHilbert d).isEmbedding p

/-! ### 2. Sign-Power Representation $\mathcal{F}_n(q)$ and Twisted Configuration Cohomology -/

/-- Underlying rank-$1$ `Representation` $\mathcal{F}_n(q)$ of `Equiv.Perm (Fin n)` on `R`. -/
def paritySignRepresentation (R : Type) [CommRing R] (n q : ℕ) :
    Representation R (Equiv.Perm (Fin n)) R where
  toFun σ := (((Equiv.Perm.sign σ : ℤ) : R) ^ q) • (LinearMap.id : R →ₗ[R] R)
  map_one' := by
    ext
    simp
  map_mul' σ τ := by
    ext
    simp only [map_mul, Units.val_mul, Int.cast_mul, mul_pow, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, mul_one, mul_apply_eq_comp]

/-- Explicit action of `paritySignRepresentation R n q` on elements of `R`. -/
@[simp]
theorem paritySignRepresentation_apply (R : Type) [CommRing R] (n q : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : R) :
    paritySignRepresentation R n q σ x = (((Equiv.Perm.sign σ : ℤ) : R) ^ q) * x :=
  (rfl)

/-- Rank-$1$ parity-sign representation $\mathcal{F}_n(q)$ of `Equiv.Perm (Fin n)` on a commutative
ring `R`, acting via `((Equiv.Perm.sign π : ℤ) : R) ^ q`. -/
abbrev paritySignRep (R : Type) [CommRing R] (n q : ℕ) : Rep.{0} R (Equiv.Perm (Fin n)) :=
  Rep.of (paritySignRepresentation R n q)

theorem paritySignRep_ρ_apply (R : Type) [CommRing R] (n q : ℕ) (σ : Equiv.Perm (Fin n))
    (x : R) :
    (paritySignRep R n q).ρ σ x = (((Equiv.Perm.sign σ : ℤ) : R) ^ q) * x :=
  (rfl)

private lemma sign_int_pow_even {n q : ℕ} (hq : Even q) (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) ^ q) = 1 := by
  obtain ⟨m, rfl⟩ := hq
  rw [← two_mul, pow_mul]
  have hsq : ((Equiv.Perm.sign σ : ℤ) ^ 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsq, one_pow]

/-- **Concrete Nontriviality Witness (Standard Lean Axioms)**: for an odd exponent `q`, the
transposition `(0 1) ∈ 𝔖_3` acts non-trivially on `paritySignRep (ZMod 3) 3 q`. -/
theorem paritySignRep_three_nontrivial {q : ℕ} (hq : Odd q) :
    (paritySignRep (ZMod 3) 3 q).ρ (Equiv.swap (0 : Fin 3) 1) (1 : ZMod 3) ≠ 1 := by
  rw [paritySignRep_ρ_apply, mul_one]
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
  rw [hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, hq.neg_one_pow]
  exact (by decide : (-1 : ZMod 3) ≠ 1)

/-- When `Even q`, `paritySignRep R n q` is canonically isomorphic to the trivial representation
`Rep.trivial R (Equiv.Perm (Fin n)) R`. -/
def paritySignRepEvenIsoTrivial (R : Type) [CommRing R] (n : ℕ) {q : ℕ} (hq : Even q) :
    paritySignRep R n q ≅ Rep.trivial R (Equiv.Perm (Fin n)) R :=
  Rep.mkIso <| .mk (LinearEquiv.refl R R) fun σ ↦ LinearMap.ext fun x ↦ by
    have hs : (((Equiv.Perm.sign σ : ℤ) : R) ^ q) = 1 := by
      rw [← Int.cast_pow, sign_int_pow_even hq σ, Int.cast_one]
    change (((Equiv.Perm.sign σ : ℤ) : R) ^ q) * x = x
    rw [hs, one_mul]

/-- The underlying map of `paritySignRepEvenIsoTrivial` is the identity on `R`. -/
theorem paritySignRepEvenIsoTrivial_apply (R : Type) [CommRing R] (n : ℕ) {q : ℕ}
    (hq : Even q) (x : R) :
    (paritySignRepEvenIsoTrivial R n hq).hom.hom x = x :=
  (rfl)

/-- In characteristic $2$, `paritySignRep R n q` is isomorphic to the trivial representation for
every $q \in \mathbb{N}$. -/
def paritySignRepCharTwoIsoTrivial (R : Type) [CommRing R] [CharP R 2] (n q : ℕ) :
    paritySignRep R n q ≅ Rep.trivial R (Equiv.Perm (Fin n)) R :=
  Rep.mkIso <| .mk (LinearEquiv.refl R R) fun σ ↦ LinearMap.ext fun x ↦ by
    have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp [h]
      · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        exact CharTwo.neg_eq (1 : R)
    change (((Equiv.Perm.sign σ : ℤ) : R) ^ q) * x = x
    rw [hsign, one_pow, one_mul]

/-- The underlying map of `paritySignRepCharTwoIsoTrivial` is the identity on `R`. -/
theorem paritySignRepCharTwoIsoTrivial_apply (R : Type) [CommRing R] [CharP R 2] (n q : ℕ)
    (x : R) :
    (paritySignRepCharTwoIsoTrivial R n q).hom.hom x = x :=
  (rfl)

/-- Self-duality $\mathrm{Hom}_R(\mathcal{F}_n(q), R) \cong \mathcal{F}_n(q)$ as
$\mathfrak{S}_n$-representations. -/
def ihomParitySignRepIso (R : Type) [CommRing R] (n q : ℕ) :
    ((Rep.ihom (paritySignRep R n q)).obj (Rep.trivial R (Equiv.Perm (Fin n)) R)) ≅
      paritySignRep R n q :=
  Rep.mkIso <| .mk (LinearMap.ringLmapEquivSelf R R R) fun σ ↦ LinearMap.ext fun ℓ ↦ by
    have hinv_sign : Equiv.Perm.sign σ⁻¹ = Equiv.Perm.sign σ := by
      rw [map_inv, Int.units_inv_eq_self]
    change ℓ (((paritySignRep R n q).ρ σ⁻¹) (1 : R)) =
      (((Equiv.Perm.sign σ : ℤ) : R) ^ q) * ℓ 1
    rw [paritySignRep_ρ_apply, hinv_sign, mul_one, ← smul_eq_mul (a := (_ ^ q)), ← map_smul,
      smul_eq_mul, mul_one]

/-- Self-duality `ihomParitySignRepIso` evaluates a linear functional at `1 : R`. -/
theorem ihomParitySignRepIso_apply (R : Type) [CommRing R] (n q : ℕ)
    (ℓ : R →ₗ[R] R) :
    (ihomParitySignRepIso R n q).hom.hom ℓ = ℓ 1 :=
  (rfl)

/-- Associated parity-sign local coefficient system on $\mathrm{F}(X, n)/\mathfrak{S}_n$. -/
abbrev unorderedConfigLocalSystem (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    [T2Space X] (n q : ℕ) :
    LocalCoefficientSystem R (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))) :=
  IsQuotientCoveringMap.associatedLocalSystem
    (E := TopCat.of (OrderedConfigurationSpace X (Fin n)))
    (p := TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩)
    (Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk (X := X) (I := Fin n))
    R (paritySignRep R n q)

/-- Twisted equivariant cohomology $H^k(\mathrm{F}(X, n)/\mathfrak{S}_n; \mathcal{F}_n(q))$ of an
unordered configuration space with coefficients in `paritySignRep R n q`. -/
abbrev unorderedConfigTwistedCohomology (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    [T2Space X] (n q k : ℕ) : ModuleCat.{0} R :=
  (unorderedConfigLocalSystem R X n q).twistedCohomology R (ModuleCat.of R R) k

private def quotientCoveringTrivialLocalSystemIso {E B : TopCat.{0}} {p : E ⟶ B} {G : Type}
    [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G) (R : Type) [CommRing R] :
    hG.associatedLocalSystem R (Rep.trivial R G R) ≅
      (constantFunctor B).obj (ModuleCat.of R R) := by
  let sheet (x : FundamentalGroupoid B) : p ⁻¹' {x.as} :=
    ⟨Classical.choose (hG.surjective x.as), Classical.choose_spec (hG.surjective x.as)⟩
  refine NatIso.ofComponents
    (fun x ↦ hG.associatedLocalSystemFiberIso R (Rep.trivial R G R) (sheet x))
    (fun {x y} γ ↦ ?_)
  apply Rep.coinvariantsTensor_hom_ext
  refine LinearMap.ext fun a ↦ Finsupp.lhom_ext' fun e' ↦ LinearMap.ext fun r ↦ ?_
  change (hG.associatedLocalSystemFiberIso R (Rep.trivial R G R) (sheet y)).hom.hom
      (((hG.associatedLocalSystem R (Rep.trivial R G R)).map γ).hom
        (Rep.coinvariantsTensorMk (Rep.trivial R G R)
          (Rep.of (hG.fiberRepresentation R x.as)) a (Finsupp.single e' r))) =
    (hG.associatedLocalSystemFiberIso R (Rep.trivial R G R) (sheet x)).hom.hom
      (Rep.coinvariantsTensorMk (Rep.trivial R G R)
        (Rep.of (hG.fiberRepresentation R x.as)) a (Finsupp.single e' r))
  rw [hG.associatedLocalSystem_map_coinvariantsTensorMk R (Rep.trivial R G R) γ a
      (Finsupp.single e' r),
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    hG.associatedLocalSystemFiberIso_hom_coinvariantsTensorMk,
    hG.associatedLocalSystemFiberIso_hom_coinvariantsTensorMk]
  rfl

private lemma quotientCoveringTrivialLocalSystemIso_apply {E B : TopCat.{0}} {p : E ⟶ B}
    {G : Type} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G) (R : Type) [CommRing R]
    (x : FundamentalGroupoid B) (e' : p ⁻¹' {x.as}) (a r : R) :
    ((quotientCoveringTrivialLocalSystemIso hG R).hom.app x).hom
        (Rep.coinvariantsTensorMk (Rep.trivial R G R)
          (Rep.of (hG.fiberRepresentation R x.as)) a (Finsupp.single e' r)) =
      r • a := by
  let sheet : p ⁻¹' {x.as} :=
    ⟨Classical.choose (hG.surjective x.as), Classical.choose_spec (hG.surjective x.as)⟩
  change (hG.associatedLocalSystemFiberIso R (Rep.trivial R G R) sheet).hom.hom
      (Rep.coinvariantsTensorMk (Rep.trivial R G R)
        (Rep.of (hG.fiberRepresentation R x.as)) a (Finsupp.single e' r)) = r • a
  rw [hG.associatedLocalSystemFiberIso_hom_coinvariantsTensorMk]
  rfl

/-- When `Even q`, the sign-power local system `unorderedConfigLocalSystem R X n q` on
$\mathrm{F}(X, n)/\mathfrak{S}_n$ is canonically isomorphic to the constant local system $R$. -/
def unorderedConfigEvenLocalSystemIso (R : Type) [CommRing R] (X : Type)
    [TopologicalSpace X] [T2Space X] (n : ℕ) {q : ℕ} (hq : Even q) :
    unorderedConfigLocalSystem R X n q ≅
      (constantFunctor (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n)))).obj
        (ModuleCat.of R R) :=
  let B := TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))
  let pTop : TopCat.of (OrderedConfigurationSpace X (Fin n)) ⟶ B :=
    TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩
  let hCov : IsQuotientCoveringMap pTop (Equiv.Perm (Fin n)) :=
    Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk (X := X) (I := Fin n)
  (hCov.associatedLocalSystemFunctor R).mapIso (paritySignRepEvenIsoTrivial R n hq) ≪≫
    quotientCoveringTrivialLocalSystemIso hCov R

/-- Fiberwise evaluation of `unorderedConfigEvenLocalSystemIso` on basic coinvariant tensors over
any sheet point `e'`. -/
theorem unorderedConfigEvenLocalSystemIso_apply_coinvariantsTensorMk (R : Type) [CommRing R]
    (X : Type) [TopologicalSpace X] [T2Space X] (n : ℕ) {q : ℕ} (hq : Even q)
    {x : FundamentalGroupoid (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n)))}
    (e' : (TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩ :
      TopCat.of (OrderedConfigurationSpace X (Fin n)) ⟶
        TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))) ⁻¹' {x.as})
    (a r : R) :
    ((unorderedConfigEvenLocalSystemIso R X n hq).hom.app x).hom
        (Rep.coinvariantsTensorMk (paritySignRep R n q)
          (Rep.of ((Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
            (X := X) (I := Fin n)).fiberRepresentation R x.as)) a (Finsupp.single e' r)) =
      r • a := by
  let pTop : TopCat.of (OrderedConfigurationSpace X (Fin n)) ⟶
      TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n)) :=
    TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩
  let hCov : IsQuotientCoveringMap pTop (Equiv.Perm (Fin n)) :=
    Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk (X := X) (I := Fin n)
  change ((quotientCoveringTrivialLocalSystemIso hCov R).hom.app x).hom
      (((hCov.associatedLocalSystemMap R (paritySignRepEvenIsoTrivial R n hq).hom).app x).hom
        (Rep.coinvariantsTensorMk (paritySignRep R n q)
          (Rep.of (hCov.fiberRepresentation R x.as)) a (Finsupp.single e' r))) = r • a
  rw [IsQuotientCoveringMap.associatedLocalSystemMap_app_coinvariantsTensorMk,
    quotientCoveringTrivialLocalSystemIso_apply]
  rfl

/-- In characteristic $2$, `unorderedConfigLocalSystem R X n q` is canonically isomorphic to the
constant local system $R$ for every $q \in \mathbb{N}$. -/
def unorderedConfigCharTwoLocalSystemIso (R : Type) [CommRing R] [CharP R 2] (X : Type)
    [TopologicalSpace X] [T2Space X] (n q : ℕ) :
    unorderedConfigLocalSystem R X n q ≅
      (constantFunctor (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n)))).obj
        (ModuleCat.of R R) :=
  let B := TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))
  let pTop : TopCat.of (OrderedConfigurationSpace X (Fin n)) ⟶ B :=
    TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩
  let hCov : IsQuotientCoveringMap pTop (Equiv.Perm (Fin n)) :=
    Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk (X := X) (I := Fin n)
  (hCov.associatedLocalSystemFunctor R).mapIso (paritySignRepCharTwoIsoTrivial R n q) ≪≫
    quotientCoveringTrivialLocalSystemIso hCov R

/-- Fiberwise evaluation of `unorderedConfigCharTwoLocalSystemIso` on basic coinvariant tensors over
any sheet point `e'`. -/
theorem unorderedConfigCharTwoLocalSystemIso_apply_coinvariantsTensorMk (R : Type) [CommRing R]
    [CharP R 2] (X : Type) [TopologicalSpace X] [T2Space X] (n q : ℕ)
    {x : FundamentalGroupoid (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n)))}
    (e' : (TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩ :
      TopCat.of (OrderedConfigurationSpace X (Fin n)) ⟶
        TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))) ⁻¹' {x.as})
    (a r : R) :
    ((unorderedConfigCharTwoLocalSystemIso R X n q).hom.app x).hom
        (Rep.coinvariantsTensorMk (paritySignRep R n q)
          (Rep.of ((Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
            (X := X) (I := Fin n)).fiberRepresentation R x.as)) a (Finsupp.single e' r)) =
      r • a := by
  let pTop : TopCat.of (OrderedConfigurationSpace X (Fin n)) ⟶
      TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n)) :=
    TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩
  let hCov : IsQuotientCoveringMap pTop (Equiv.Perm (Fin n)) :=
    Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk (X := X) (I := Fin n)
  change ((quotientCoveringTrivialLocalSystemIso hCov R).hom.app x).hom
      (((hCov.associatedLocalSystemMap R (paritySignRepCharTwoIsoTrivial R n q).hom).app x).hom
        (Rep.coinvariantsTensorMk (paritySignRep R n q)
          (Rep.of (hCov.fiberRepresentation R x.as)) a (Finsupp.single e' r))) = r • a
  rw [IsQuotientCoveringMap.associatedLocalSystemMap_app_coinvariantsTensorMk,
    quotientCoveringTrivialLocalSystemIso_apply]
  rfl

/-- **Standard-Lean-Axioms Even-Twist Comparison**: when `Even q`, twisted cohomology
$H^k(\mathrm{F}(X, n)/\mathfrak{S}_n; \mathcal{F}_n(q))$ is canonically isomorphic to untwisted
singular cohomology $H^k(\mathrm{F}(X, n)/\mathfrak{S}_n; R)$. -/
def unorderedConfigTwistedCohomologyEvenIso (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    [T2Space X] (n : ℕ) {q : ℕ} (hq : Even q) (k : ℕ) :
    unorderedConfigTwistedCohomology R X n q k ≅
      (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) k :=
  (twistedCohomologyCoefficientIso R (ModuleCat.of R R)
      (unorderedConfigEvenLocalSystemIso R X n hq).symm k) ≪≫
    twistedCohomologyConstantIso R (ModuleCat.of R R)
      (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))) (ModuleCat.of R R) k

/-- Definitional unfolding of `unorderedConfigTwistedCohomologyEvenIso`. -/
theorem unorderedConfigTwistedCohomologyEvenIso_def (R : Type) [CommRing R] (X : Type)
    [TopologicalSpace X] [T2Space X] (n : ℕ) {q : ℕ} (hq : Even q) (k : ℕ) :
    unorderedConfigTwistedCohomologyEvenIso R X n hq k =
      (twistedCohomologyCoefficientIso R (ModuleCat.of R R)
          (unorderedConfigEvenLocalSystemIso R X n hq).symm k) ≪≫
        twistedCohomologyConstantIso R (ModuleCat.of R R)
          (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))) (ModuleCat.of R R) k :=
  (rfl)

/-- **Standard-Lean-Axioms Characteristic-2 Comparison**: when `CharP R 2`, twisted cohomology
$H^k(\mathrm{F}(X, n)/\mathfrak{S}_n; \mathcal{F}_n(q))$ is canonically isomorphic to untwisted
singular cohomology $H^k(\mathrm{F}(X, n)/\mathfrak{S}_n; R)$ for every $q \in \mathbb{N}$. -/
def unorderedConfigTwistedCohomologyCharTwoIso (R : Type) [CommRing R] [CharP R 2] (X : Type)
    [TopologicalSpace X] [T2Space X] (n q k : ℕ) :
    unorderedConfigTwistedCohomology R X n q k ≅
      (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) k :=
  (twistedCohomologyCoefficientIso R (ModuleCat.of R R)
      (unorderedConfigCharTwoLocalSystemIso R X n q).symm k) ≪≫
    twistedCohomologyConstantIso R (ModuleCat.of R R)
      (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))) (ModuleCat.of R R) k

/-- Definitional unfolding of `unorderedConfigTwistedCohomologyCharTwoIso`. -/
theorem unorderedConfigTwistedCohomologyCharTwoIso_def (R : Type) [CommRing R] [CharP R 2]
    (X : Type) [TopologicalSpace X] [T2Space X] (n q k : ℕ) :
    unorderedConfigTwistedCohomologyCharTwoIso R X n q k =
      (twistedCohomologyCoefficientIso R (ModuleCat.of R R)
          (unorderedConfigCharTwoLocalSystemIso R X n q).symm k) ≪≫
        twistedCohomologyConstantIso R (ModuleCat.of R R)
          (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))) (ModuleCat.of R R) k :=
  (rfl)

/-- **Standard-Lean-Axioms Classifying Identification**: because $\mathrm{F}(\mathbb{R}^\infty, n)$
is contractible, twisted cohomology of $\mathrm{F}(\mathbb{R}^\infty, n)/\mathfrak{S}_n$ with
coefficients in $\mathcal{F}_n(q)$ is canonically isomorphic to Mathlib's group cohomology
`groupCohomology (paritySignRep R n q) k`. -/
def unorderedConfigHilbertTwistedCohomologyIsoGroupCohomology (R : Type) [CommRing R]
    (n q k : ℕ) :
    unorderedConfigTwistedCohomology R HilbertInfty n q k ≅
      groupCohomology (paritySignRep R n q) k :=
  (IsQuotientCoveringMap.twistedCohomologyIsoGroupCohomology
      (E := TopCat.of (OrderedConfigurationSpace HilbertInfty (Fin n)))
      (p := TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
        Topology.UnorderedConfigurationSpace.continuous_mk⟩)
      (Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
        (X := HilbertInfty) (I := Fin n))
      R (paritySignRep R n q) R k) ≪≫
    (groupCohomology.functor R (Equiv.Perm (Fin n)) k).mapIso (ihomParitySignRepIso R n q)

/-- Definitional unfolding of `unorderedConfigHilbertTwistedCohomologyIsoGroupCohomology`. -/
theorem unorderedConfigHilbertTwistedCohomologyIsoGroupCohomology_def (R : Type) [CommRing R]
    (n q k : ℕ) :
    unorderedConfigHilbertTwistedCohomologyIsoGroupCohomology R n q k =
      (IsQuotientCoveringMap.twistedCohomologyIsoGroupCohomology
          (E := TopCat.of (OrderedConfigurationSpace HilbertInfty (Fin n)))
          (p := TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
            Topology.UnorderedConfigurationSpace.continuous_mk⟩)
          (Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
            (X := HilbertInfty) (I := Fin n))
          R (paritySignRep R n q) R k) ≪≫
        (groupCohomology.functor R (Equiv.Perm (Fin n)) k).mapIso (ihomParitySignRepIso R n q) :=
  (rfl)

/-- Geometric stabilization pullback
$(\iota_{d, n}/\mathfrak{S}_n)^* \colon H^k(\mathrm{F}(\mathbb{R}^\infty, n)/\mathfrak{S}_n;
\mathcal{F}_n(q)) \to H^k(\mathrm{F}(\mathbb{R}^d, n)/\mathfrak{S}_n; \mathcal{F}_n(q))$. -/
def unorderedConfigStabilizeTwistedPullback (R : Type) [CommRing R] (d n q k : ℕ) :
    unorderedConfigTwistedCohomology R HilbertInfty n q k ⟶
      unorderedConfigTwistedCohomology R (EuclideanSpace ℝ (Fin d)) n q k := by
  let pEd : TopCat.of (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) ⟶
      TopCat.of (Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) :=
    TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩
  let pInf : TopCat.of (OrderedConfigurationSpace HilbertInfty (Fin n)) ⟶
      TopCat.of (Topology.UnorderedConfigurationSpace HilbertInfty (Fin n)) :=
    TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩
  let hE : IsQuotientCoveringMap pEd (Equiv.Perm (Fin n)) :=
    Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
      (X := EuclideanSpace ℝ (Fin d)) (I := Fin n)
  let hF : IsQuotientCoveringMap pInf (Equiv.Perm (Fin n)) :=
    Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
      (X := HilbertInfty) (I := Fin n)
  let fTop : TopCat.of (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) ⟶
      TopCat.of (OrderedConfigurationSpace HilbertInfty (Fin n)) :=
    TopCat.ofHom (orderedConfigStabilizeHilbert d n)
  let bTop : TopCat.of (Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) ⟶
      TopCat.of (Topology.UnorderedConfigurationSpace HilbertInfty (Fin n)) :=
    TopCat.ofHom (unorderedConfigStabilizeHilbert d n)
  have hb : pEd ≫ bTop = fTop ≫ pInf :=
    ConcreteCategory.hom_ext _ _ fun p ↦ unorderedConfigStabilizeHilbert_mk d n p
  let ξ : paritySignRep R n q ⟶
      Rep.res (MonoidHom.id (Equiv.Perm (Fin n))) (paritySignRep R n q) :=
    𝟙 (paritySignRep R n q)
  exact twistedCohomologyMap R (ModuleCat.of R R) bTop
      (unorderedConfigLocalSystem R HilbertInfty n q) k ≫
    twistedCohomologyCoefficientMap R (ModuleCat.of R R)
      (hE.associatedLocalSystemMapOver R hF fTop (orderedConfigStabilizeHilbert_smul d n) bTop hb ξ)
      k

/-- Definitional unfolding of `unorderedConfigStabilizeTwistedPullback`. -/
theorem unorderedConfigStabilizeTwistedPullback_def (R : Type) [CommRing R] (d n q k : ℕ) :
    let pEd : TopCat.of (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) ⟶
        TopCat.of (Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) :=
      TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
        Topology.UnorderedConfigurationSpace.continuous_mk⟩
    let pInf : TopCat.of (OrderedConfigurationSpace HilbertInfty (Fin n)) ⟶
        TopCat.of (Topology.UnorderedConfigurationSpace HilbertInfty (Fin n)) :=
      TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
        Topology.UnorderedConfigurationSpace.continuous_mk⟩
    let hE : IsQuotientCoveringMap pEd (Equiv.Perm (Fin n)) :=
      Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
        (X := EuclideanSpace ℝ (Fin d)) (I := Fin n)
    let hF : IsQuotientCoveringMap pInf (Equiv.Perm (Fin n)) :=
      Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
        (X := HilbertInfty) (I := Fin n)
    let fTop : TopCat.of (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) ⟶
        TopCat.of (OrderedConfigurationSpace HilbertInfty (Fin n)) :=
      TopCat.ofHom (orderedConfigStabilizeHilbert d n)
    let bTop : TopCat.of (Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) ⟶
        TopCat.of (Topology.UnorderedConfigurationSpace HilbertInfty (Fin n)) :=
      TopCat.ofHom (unorderedConfigStabilizeHilbert d n)
    let ξ : paritySignRep R n q ⟶
        Rep.res (MonoidHom.id (Equiv.Perm (Fin n))) (paritySignRep R n q) :=
      𝟙 (paritySignRep R n q)
    unorderedConfigStabilizeTwistedPullback R d n q k =
      twistedCohomologyMap R (ModuleCat.of R R) bTop
        (unorderedConfigLocalSystem R HilbertInfty n q) k ≫
      twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        (hE.associatedLocalSystemMapOver R hF fTop (orderedConfigStabilizeHilbert_smul d n) bTop
          (ConcreteCategory.hom_ext _ _ fun p ↦ unorderedConfigStabilizeHilbert_mk d n p) ξ)
        k :=
  (rfl)

/-- Untwisted-on-twisted cup-product action
$H^r(\mathrm{F}(X, n)/\mathfrak{S}_n; R) \to_R H^s(\mathrm{F}(X, n)/\mathfrak{S}_n;
\mathcal{F}_n(q)) \to_R H^{r + s}(\mathrm{F}(X, n)/\mathfrak{S}_n; \mathcal{F}_n(q))$. -/
def unorderedConfigUntwistedCupAction (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    [T2Space X] (n q r s m : ℕ) (h : r + s = m) :
    (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) r →ₗ[R]
      unorderedConfigTwistedCohomology R X n q s →ₗ[R]
        unorderedConfigTwistedCohomology R X n q m := by
  let B := TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))
  let U : ModuleCat.{0} R := 𝟙_ (ModuleCat.{0} R)
  let Lconst := (constantFunctor B).obj U
  let Lsign := unorderedConfigLocalSystem R X n q
  let constIso : B.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r ≅
      Lconst.twistedCohomology R U r :=
    (B.singularCohomologyChainCoefficientIso R (ModuleCat.of R R) (Iso.refl _) r) ≪≫
      (twistedCohomologyConstantIso R U B U r).symm
  let unitTensorIso : Lconst ⊗ Lsign ≅ Lsign :=
    NatIso.ofComponents (fun x ↦ λ_ (Lsign.obj x)) (fun f ↦ leftUnitor_naturality (Lsign.map f))
  let coeffIso : (Lconst ⊗ Lsign).twistedCohomology R U m ≅
      Lsign.twistedCohomology R U m :=
    twistedCohomologyCoefficientIso R U unitTensorIso.symm m
  exact
    { toFun := fun α ↦
        coeffIso.toLinearEquiv.toLinearMap.comp
          (twistedCup Lconst Lsign (λ_ U).hom r s m h (constIso.hom α))
      map_add' := fun α₁ α₂ ↦ by
        ext β
        simp [map_add]
      map_smul' := fun c α ↦ by
        ext β
        simp [map_smul] }

/-- Explicit evaluation formula for `unorderedConfigUntwistedCupAction`. -/
theorem unorderedConfigUntwistedCupAction_apply (R : Type) [CommRing R] (X : Type)
    [TopologicalSpace X] [T2Space X] (n q r s m : ℕ) (h : r + s = m)
    (α : (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) r)
    (β : unorderedConfigTwistedCohomology R X n q s) :
    let B := TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))
    let U : ModuleCat.{0} R := 𝟙_ (ModuleCat.{0} R)
    let Lconst := (constantFunctor B).obj U
    let Lsign := unorderedConfigLocalSystem R X n q
    let constIso : B.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) r ≅
        Lconst.twistedCohomology R U r :=
      (B.singularCohomologyChainCoefficientIso R (ModuleCat.of R R) (Iso.refl _) r) ≪≫
        (twistedCohomologyConstantIso R U B U r).symm
    let unitTensorIso : Lconst ⊗ Lsign ≅ Lsign :=
      NatIso.ofComponents (fun x ↦ λ_ (Lsign.obj x)) (fun f ↦ leftUnitor_naturality (Lsign.map f))
    let coeffIso : (Lconst ⊗ Lsign).twistedCohomology R U m ≅
        Lsign.twistedCohomology R U m :=
      twistedCohomologyCoefficientIso R U unitTensorIso.symm m
    unorderedConfigUntwistedCupAction R X n q r s m h α β =
      coeffIso.hom (twistedCup Lconst Lsign (λ_ U).hom r s m h (constIso.hom α) β) :=
  (rfl)

/-! ### 3. Connected $\sqcap$-Product Algebras and Cohen's Exterior Fiber Algebra -/

/-- Augmented fiber-product ($\sqcap$-product) subalgebra
$A \sqcap B := \{(a, b) \in A \times B \mid \varepsilon_A(a) = \varepsilon_B(b)\}$ of two augmented
$R$-algebras $(A, \varepsilon_A)$ and $(B, \varepsilon_B)$. -/
def ConnectedWedgeSubalgebra {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) : Subalgebra R (A × B) :=
  AlgHom.equalizer (εA.comp (AlgHom.fst R A B)) (εB.comp (AlgHom.snd R A B))

/-- Membership characterization for `ConnectedWedgeSubalgebra εA εB`. -/
@[simp]
theorem mem_connectedWedgeSubalgebra_iff {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {εA : A →ₐ[R] R} {εB : B →ₐ[R] R} {x : A × B} :
    x ∈ ConnectedWedgeSubalgebra εA εB ↔ εA x.1 = εB x.2 := by
  rw [ConnectedWedgeSubalgebra, AlgHom.mem_equalizer]
  rfl

/-- First-factor algebra projection $A \sqcap B \to_{\mathrm{alg}} A$. -/
def connectedWedgeFst {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) :
    ConnectedWedgeSubalgebra εA εB →ₐ[R] A :=
  (AlgHom.fst R A B).comp (ConnectedWedgeSubalgebra εA εB).val

/-- Evaluation of `connectedWedgeFst`. -/
@[simp]
theorem connectedWedgeFst_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    (x : ConnectedWedgeSubalgebra εA εB) :
    connectedWedgeFst εA εB x = x.1.1 :=
  (rfl)

/-- Second-factor algebra projection $A \sqcap B \to_{\mathrm{alg}} B$. -/
def connectedWedgeSnd {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) :
    ConnectedWedgeSubalgebra εA εB →ₐ[R] B :=
  (AlgHom.snd R A B).comp (ConnectedWedgeSubalgebra εA εB).val

/-- Evaluation of `connectedWedgeSnd`. -/
@[simp]
theorem connectedWedgeSnd_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {εA : A →ₐ[R] R} {εB : B →ₐ[R] R}
    (x : ConnectedWedgeSubalgebra εA εB) :
    connectedWedgeSnd εA εB x = x.1.2 :=
  (rfl)

/-- Augmentation-ideal left inclusion $\ker(\varepsilon_A) \to A \sqcap B$, $a \mapsto (a, 0)$. -/
def connectedWedgeInl {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {εA : A →ₐ[R] R} (εB : B →ₐ[R] R) {a : A} (ha : εA a = 0) :
    ConnectedWedgeSubalgebra εA εB :=
  ⟨(a, 0), by
    rw [ConnectedWedgeSubalgebra, AlgHom.mem_equalizer]
    simp [ha]⟩

/-- Underlying product element of `connectedWedgeInl`. -/
@[simp]
theorem connectedWedgeInl_coe {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {εA : A →ₐ[R] R} (εB : B →ₐ[R] R) {a : A} (ha : εA a = 0) :
    (connectedWedgeInl εB ha : A × B) = (a, 0) :=
  (rfl)

/-- Augmentation-ideal right inclusion $\ker(\varepsilon_B) \to A \sqcap B$, $b \mapsto (0, b)$. -/
def connectedWedgeInr {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (εA : A →ₐ[R] R) {εB : B →ₐ[R] R} {b : B} (hb : εB b = 0) :
    ConnectedWedgeSubalgebra εA εB :=
  ⟨(0, b), by
    rw [ConnectedWedgeSubalgebra, AlgHom.mem_equalizer]
    simp [hb]⟩

/-- Underlying product element of `connectedWedgeInr`. -/
@[simp]
theorem connectedWedgeInr_coe {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (εA : A →ₐ[R] R) {εB : B →ₐ[R] R} {b : B} (hb : εB b = 0) :
    (connectedWedgeInr εA hb : A × B) = (0, b) :=
  (rfl)

/-- Cross-annihilation $A_+ \cdot B_+ = 0$ in $A \sqcap B$. -/
@[simp]
theorem connectedWedgeInl_mul_connectedWedgeInr {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {εA : A →ₐ[R] R} {εB : B →ₐ[R] R} {a : A} (ha : εA a = 0)
    {b : B} (hb : εB b = 0) :
    connectedWedgeInl εB ha * connectedWedgeInr εA hb = 0 := by
  ext <;> simp

/-- Underlying $R$-submodule of Cohen's exterior generator: equals $\top \cong R$ when `Even d`
and $\bot = \{0\}$ when `¬ Even d`. -/
@[expose]
def cohenFiberModule (R : Type*) [Semiring R] (d : ℕ) : Submodule R R where
  carrier := {x : R | Even d ∨ x = 0}
  add_mem' {a b} ha hb := by
    rcases ha with hd | rfl
    · exact Or.inl hd
    · simpa using hb
  zero_mem' := Or.inr rfl
  smul_mem' c {a} ha := by
    rcases ha with hd | rfl
    · exact Or.inl hd
    · simp

/-- Cohen's exterior fiber algebra $A_d := \Lambda_R(\mathrm{cohenFiberModule}\;R\;d)$: isomorphic
to $\Lambda_R(R)$ when `Even d` and to $\Lambda_R(0) \cong R$ when `¬ Even d`. -/
abbrev cohenFiberAlg (R : Type*) [CommRing R] (d : ℕ) : Type _ :=
  ExteriorAlgebra R (cohenFiberModule R d)

/-- Canonical $R$-algebra augmentation $\varepsilon_d \colon \mathrm{cohenFiberAlg}\;R\;d
\to_{\mathrm{alg}} R$ sending the exterior generator submodule to $0$. -/
@[expose]
def cohenFiberAug (R : Type*) [CommRing R] (d : ℕ) : cohenFiberAlg R d →ₐ[R] R :=
  ExteriorAlgebra.lift R ⟨0, fun _ ↦ mul_zero 0⟩

/-- Canonical exterior generator of `cohenFiberAlg R d` when `Even d`. -/
def cohenFiberGen (R : Type*) [CommRing R] {d : ℕ} (hev : Even d) : cohenFiberAlg R d :=
  ExteriorAlgebra.ι R ⟨1, Or.inl hev⟩

/-- Definitional unfolding of `cohenFiberGen`. -/
theorem cohenFiberGen_def (R : Type*) [CommRing R] {d : ℕ} (hev : Even d) :
    cohenFiberGen R hev = ExteriorAlgebra.ι R ⟨1, Or.inl hev⟩ :=
  (rfl)

/-- `cohenFiberGen R hev` lies in the augmentation ideal $\ker(\varepsilon_d)$. -/
theorem cohenFiberGenAug_eq_zero (R : Type*) [CommRing R] {d : ℕ} (hev : Even d) :
    cohenFiberAug R d (cohenFiberGen R hev) = 0 := by
  simp [cohenFiberAug, cohenFiberGen]

/-- **Exterior Generator Nonvanishing (Standard Lean Axioms)**: for any nontrivial commutative ring
`R` and even `d`, `cohenFiberGen R hev` is nonzero in `cohenFiberAlg R d` (witnessed in the
square-zero extension `TrivSqZeroExt R (cohenFiberModule R d)`). -/
theorem cohenFiberGen_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {d : ℕ} (hev : Even d) :
    cohenFiberGen R hev ≠ 0 := by
  intro hzero
  have hsnd := congrArg
    (fun z : cohenFiberAlg R d ↦ (ExteriorAlgebra.toTrivSqZeroExt z).snd) hzero
  rw [cohenFiberGen_def, ExteriorAlgebra.toTrivSqZeroExt_ι, TrivSqZeroExt.snd_inr,
    map_zero, TrivSqZeroExt.snd_zero] at hsnd
  have hval : (1 : R) = 0 := congrArg Subtype.val hsnd
  exact one_ne_zero hval

/-- When `¬ Even d` (i.e. `Odd d`), `cohenFiberAug R d` is an $R$-algebra isomorphism
$\mathrm{cohenFiberAlg}\;R\;d \simeq_{\mathrm{alg}} R$. -/
def cohenFiberAlgOddEquiv (R : Type*) [CommRing R] {d : ℕ} (hd : ¬ Even d) :
    cohenFiberAlg R d ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (cohenFiberAug R d) (Algebra.ofId R (cohenFiberAlg R d))
    (AlgHom.ext fun _ ↦ AlgHom.commutes _ _)
    (ExteriorAlgebra.hom_ext (LinearMap.ext fun ⟨x, hx⟩ ↦ by
      rcases hx with hev | rfl
      · exact absurd hev hd
      · have hzero : (⟨0, Or.inr rfl⟩ : cohenFiberModule R d) = 0 := rfl
        rw [hzero, map_zero, map_zero]))

/-- Evaluation of `cohenFiberAlgOddEquiv` coincides with the augmentation `cohenFiberAug`. -/
@[simp]
theorem cohenFiberAlgOddEquiv_apply (R : Type*) [CommRing R] {d : ℕ} (hd : ¬ Even d)
    (x : cohenFiberAlg R d) :
    cohenFiberAlgOddEquiv R hd x = cohenFiberAug R d x :=
  (rfl)

/-! ### 4. F. R. Cohen's Odd-Prime Unordered Configuration Cohomology Theorems (1973, 1976) -/

/-- Canonical degree-$0$ augmentation $H^*(X; R) \to_{\mathrm{alg}} R$ induced by evaluating at a
chosen point $x_0 \in X$. -/
def singularCohomologyAugmentation (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (x₀ : X) :
    (TopCat.of X).SingularCohomologyRing R →ₐ[R] R :=
  (TopCat.singularCohomologyRingPointAlgEquiv R (TopCat.of PUnit.{1})).toAlgHom.comp
    (TopCat.singularCohomologyRingMap R (TopCat.ofHom (ContinuousMap.const PUnit.{1} x₀)))

/-- Definitional unfolding of `singularCohomologyAugmentation`. -/
theorem singularCohomologyAugmentation_def (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (x₀ : X) :
    singularCohomologyAugmentation R x₀ =
      (TopCat.singularCohomologyRingPointAlgEquiv R (TopCat.of PUnit.{1})).toAlgHom.comp
        (TopCat.singularCohomologyRingMap R (TopCat.ofHom (ContinuousMap.const PUnit.{1} x₀))) :=
  (rfl)

/-- Canonical ordered base configuration $i \mapsto (i, 0, \dots, 0) \in \mathrm{F}(\mathbb{R}^d,
n)$ for $d \ge 1$. -/
def euclideanStandardOrderedConfig {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n) :=
  ⟨fun i : Fin n ↦ EuclideanSpace.single ⟨0, hd⟩ (i.1 : ℝ), fun i j hij ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) hij
    simp only [PiLp.single_apply, ↓reduceIte] at h0
    exact Fin.ext (Nat.cast_injective h0)⟩

/-- Coordinate formula for `euclideanStandardOrderedConfig`. -/
@[simp]
theorem euclideanStandardOrderedConfig_apply {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (i : Fin n) :
    euclideanStandardOrderedConfig hd n i = EuclideanSpace.single ⟨0, hd⟩ (i.1 : ℝ) :=
  (rfl)

/-- **Cohen's Unified Twisted Prime Configuration Cohomology Theorem (1973 Thms. 1–2; 1976 LNM 533,
Part III, Thms. 5.2–5.3)**: let $d \ge 2$, let $p$ be an odd prime, and let $q \in \mathbb{N}$ be
an arbitrary twist exponent. Let
$\iota_{d, p}^* := \mathrm{unorderedConfigStabilizeTwistedPullback}\;(\mathrm{ZMod}\;p)\;d\;p\;q$.
Then:
1. For $k \le (d - 1)(p - 1)$, $\iota_{d, p}^* k$ is injective, and for $k \ge (d - 1)(p - 1) + 1$,
   $\iota_{d, p}^* k = 0$;
2. When `Odd (d + q)`, $\iota_{d, p}^* k$ is surjective in every degree $k \in \mathbb{N}$;
3. When `Even (d + q)`, setting $m_0 := d - 1$ for even $q$ and
   $m_0 := \frac{1}{2}(d - 1)(p - 1)$ for odd $q$, $\iota_{d, p}^* k$ is surjective in every degree
   $k \neq m_0$, and in degree $m_0$ there exists a nonzero class $\lambda$ cup-annihilated by all
   positive-degree untwisted classes in
   $H^{r \ge 1}(\mathrm{F}(\mathbb{R}^d, p)/\mathfrak{S}_p; \mathbb{F}_p)$ whose
   $\mathbb{F}_p$-span is complementary to $\mathrm{im}(\iota_{d, p}^* m_0)$.

References:
- F. R. Cohen, *Cohomology of braid spaces*, Bull. Amer. Math. Soc. **79** (1973), 763–766,
  Thms. 1–2, doi:10.1090/s0002-9904-1973-13306-3.
- F. R. Cohen, T. J. Lada, and J. P. May, *The Homology of Iterated Loop Spaces*, Lecture Notes
  in Mathematics **533**, Springer, Berlin, 1976, Part III, Thms. 5.2–5.3,
  doi:10.1007/bfb0080464. -/
megatheorem cohen_primeUnorderedConfig_twisted_cohomology {d p q : ℕ} (hd : 2 ≤ d)
    [Fact (Nat.Prime p)] (hp : Odd p) :
    (∀ k : ℕ, k ≤ (d - 1) * (p - 1) →
      Function.Injective
        ((unorderedConfigStabilizeTwistedPullback (R := ZMod p) (d := d) (n := p) (q := q)
          (k := k)).hom)) ∧
    (∀ k : ℕ, (d - 1) * (p - 1) + 1 ≤ k →
      unorderedConfigStabilizeTwistedPullback (R := ZMod p) (d := d) (n := p) (q := q)
        (k := k) = 0) ∧
    (Odd (d + q) → ∀ k : ℕ,
      Function.Surjective
        ((unorderedConfigStabilizeTwistedPullback (R := ZMod p) (d := d) (n := p) (q := q)
          (k := k)).hom)) ∧
    (Even (d + q) →
      let m₀ := if Even q then d - 1 else (d - 1) * (p - 1) / 2
      (∀ k : ℕ, k ≠ m₀ →
        Function.Surjective
          ((unorderedConfigStabilizeTwistedPullback (R := ZMod p) (d := d) (n := p) (q := q)
            (k := k)).hom)) ∧
      ∃ lam : (unorderedConfigTwistedCohomology (ZMod p) (EuclideanSpace ℝ (Fin d)) p q m₀ : Type),
        lam ≠ 0 ∧
        IsCompl (Submodule.span (ZMod p) {lam})
          (LinearMap.range
            (unorderedConfigStabilizeTwistedPullback (R := ZMod p) (d := d) (n := p) (q := q)
              (k := m₀)).hom) ∧
        ∀ (r : ℕ), 1 ≤ r →
          ∀ α : (TopCat.of
              (Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d))
                (Fin p))).singularCohomology
              (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) r,
            unorderedConfigUntwistedCupAction (R := ZMod p)
              (X := EuclideanSpace ℝ (Fin d)) (n := p) (q := q)
              (r := r) (s := m₀) (m := r + m₀) rfl α lam = 0)

private lemma unorderedConfigTwistedCohomologyEvenIso_naturality (R : Type) [CommRing R]
    (d n : ℕ) {q : ℕ} (hq : Even q) (k : ℕ) :
    unorderedConfigStabilizeTwistedPullback R d n q k ≫
        (unorderedConfigTwistedCohomologyEvenIso R (EuclideanSpace ℝ (Fin d)) n hq k).hom =
      (unorderedConfigTwistedCohomologyEvenIso R HilbertInfty n hq k).hom ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (TopCat.ofHom (unorderedConfigStabilizeHilbert d n)) k := by
  let bTop : TopCat.of (Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) ⟶
      TopCat.of (Topology.UnorderedConfigurationSpace HilbertInfty (Fin n)) :=
    TopCat.ofHom (unorderedConfigStabilizeHilbert d n)
  let pEd : TopCat.of (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) ⟶ _ :=
    TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩
  let pInf : TopCat.of (OrderedConfigurationSpace HilbertInfty (Fin n)) ⟶ _ :=
    TopCat.ofHom ⟨Topology.UnorderedConfigurationSpace.mk,
      Topology.UnorderedConfigurationSpace.continuous_mk⟩
  let hE : IsQuotientCoveringMap pEd (Equiv.Perm (Fin n)) :=
    Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
  let hF : IsQuotientCoveringMap pInf (Equiv.Perm (Fin n)) :=
    Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk
  let fTop : TopCat.of (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) ⟶ _ :=
    TopCat.ofHom (orderedConfigStabilizeHilbert d n)
  have hb : pEd ≫ bTop = fTop ≫ pInf :=
    ConcreteCategory.hom_ext _ _ fun p ↦ unorderedConfigStabilizeHilbert_mk d n p
  let ξ : paritySignRep R n q ⟶
      Rep.res (MonoidHom.id (Equiv.Perm (Fin n))) (paritySignRep R n q) := 𝟙 _
  let η := hE.associatedLocalSystemMapOver R hF fTop (orderedConfigStabilizeHilbert_smul d n)
    bTop hb ξ
  have hLS : η ≫ (LocalCoefficientSystem.pullback bTop.hom).map
        (unorderedConfigEvenLocalSystemIso R HilbertInfty n hq).hom =
      (unorderedConfigEvenLocalSystemIso R (EuclideanSpace ℝ (Fin d)) n hq).hom ≫
        (pullbackConstantIso bTop.hom (ModuleCat.of R R)).inv := by
    refine NatTrans.ext (funext fun x ↦ ?_)
    obtain ⟨e0, he0⟩ := hE.surjective x.as; let e : pEd ⁻¹' {x.as} := ⟨e0, he0⟩
    apply (cancel_epi (hE.associatedLocalSystemFiberIso R (paritySignRep R n q) e).inv).1
    refine ModuleCat.hom_ext <| LinearMap.ext fun a ↦ ?_
    dsimp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [pullbackConstantIso_inv_app, hE.associatedLocalSystemFiberIso_inv_apply]
    have hstep := hE.associatedLocalSystemMapOver_app_coinvariantsTensorMk R hF fTop
      (orderedConfigStabilizeHilbert_smul d n) bTop hb ξ x a (Finsupp.single e 1)
    have hperm := hE.permutationRepMap_app_hom_apply R hF fTop (φ := MonoidHom.id _)
      (orderedConfigStabilizeHilbert_smul d n) bTop hb x (Finsupp.single e 1)
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hperm
    have hlhs : ((unorderedConfigEvenLocalSystemIso R HilbertInfty n hq).hom.app
        ((FundamentalGroupoid.map bTop.hom).obj x)).hom ((η.app x).hom
          (((paritySignRep R n q).coinvariantsTensorMk ((hE.permutationRepFunctor R).obj x))
            a (Finsupp.single e 1))) = a := by
      change ((unorderedConfigEvenLocalSystemIso R HilbertInfty n hq).hom.app
        ((FundamentalGroupoid.map bTop.hom).obj x)).hom
        (((hE.associatedLocalSystemMapOver R hF fTop (orderedConfigStabilizeHilbert_smul d n)
          bTop hb ξ).app x).hom (((paritySignRep R n q).coinvariantsTensorMk
            ((hE.permutationRepFunctor R).obj x)) a (Finsupp.single e 1))) = a
      rw [hstep, hperm]
      exact (unorderedConfigEvenLocalSystemIso_apply_coinvariantsTensorMk R HilbertInfty n hq
        (x := (FundamentalGroupoid.map bTop.hom).obj x) _ a 1).trans (one_smul R a)
    have hrhs := (unorderedConfigEvenLocalSystemIso_apply_coinvariantsTensorMk R
      (EuclideanSpace ℝ (Fin d)) n hq e a 1).trans (one_smul R a)
    exact hlhs.trans hrhs.symm
  have hLS' : (unorderedConfigEvenLocalSystemIso R (EuclideanSpace ℝ (Fin d)) n hq).inv ≫ η =
      (pullbackConstantIso bTop.hom (ModuleCat.of R R)).inv ≫
        (LocalCoefficientSystem.pullback bTop.hom).map
          (unorderedConfigEvenLocalSystemIso R HilbertInfty n hq).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc]
    exact (Iso.eq_comp_inv ((LocalCoefficientSystem.pullback bTop.hom).mapIso
      (unorderedConfigEvenLocalSystemIso R HilbertInfty n hq))).2 hLS
  rw [unorderedConfigStabilizeTwistedPullback_def, unorderedConfigTwistedCohomologyEvenIso_def,
    unorderedConfigTwistedCohomologyEvenIso_def]
  simp only [Iso.trans_hom, twistedCohomologyCoefficientIso_hom, Iso.symm_hom, Category.assoc]
  rw [← twistedCohomologyCoefficientMap_comp_assoc, hLS',
    twistedCohomologyCoefficientMap_comp_assoc, ← Category.assoc, ← Category.assoc,
    ← twistedCohomologyMap_naturality R (ModuleCat.of R R) bTop
      (unorderedConfigEvenLocalSystemIso R HilbertInfty n hq).inv k, Category.assoc, Category.assoc,
    twistedCohomologyConstantIso_hom_space_naturality R (ModuleCat.of R R) bTop (ModuleCat.of R R)]

private lemma unorderedConfigUntwistedCupAction_even_eq_singularCup (R : Type) [CommRing R]
    (X : Type) [TopologicalSpace X] [T2Space X] (n : ℕ) {q : ℕ} (hq : Even q)
    (r s m : ℕ) (h : r + s = m)
    (α : (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) r)
    (β : unorderedConfigTwistedCohomology R X n q s) :
    (unorderedConfigTwistedCohomologyEvenIso R X n hq m).hom
      (unorderedConfigUntwistedCupAction R X n q r s m h α β) =
      (TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))).singularCup R
        (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom r s m h α
        ((unorderedConfigTwistedCohomologyEvenIso R X n hq s).hom β) := by
  let B := TopCat.of (Topology.UnorderedConfigurationSpace X (Fin n))
  let U : ModuleCat.{0} R := 𝟙_ (ModuleCat.{0} R)
  let Lconst := (constantFunctor B).obj U; let Lsign := unorderedConfigLocalSystem R X n q
  let eIso : Lsign ≅ Lconst := unorderedConfigEvenLocalSystemIso R X n hq
  let uIso : Lconst ⊗ Lsign ≅ Lsign :=
    NatIso.ofComponents (fun x ↦ λ_ (Lsign.obj x)) (fun f ↦ leftUnitor_naturality (Lsign.map f))
  let cTIso : Lconst ⊗ Lconst ≅ Lconst :=
    NatIso.ofComponents (fun _ ↦ λ_ U) (fun f ↦ leftUnitor_naturality (Lconst.map f))
  let cIso (k : ℕ) := twistedCohomologyConstantIso R U B U k
  have hNat : eIso.inv ≫ uIso.inv = cTIso.inv ≫ (𝟙 Lconst ⊗ₘ eIso.inv) :=
    NatTrans.ext (funext fun x ↦
      (leftUnitor_inv_naturality (eIso.inv.app x)).trans (by rw [id_tensorHom]; rfl))
  have hconst : ((B.singularCohomologyChainCoefficientIso R (ModuleCat.of R R)
        (Iso.refl (ModuleCat.of R R)) r) ≪≫ (cIso r).symm).hom α = (cIso r).inv α :=
    congrArg (cIso r).inv.hom (by
      rw [TopCat.singularCohomologyChainCoefficientIso_hom, Iso.refl_hom,
        TopCat.singularCohomologyChainCoefficientMap_id]; rfl)
  have hcompMap : twistedCohomologyCoefficientMap R U uIso.inv m ≫
        twistedCohomologyCoefficientMap R U eIso.inv m =
      twistedCohomologyCoefficientMap R U (𝟙 Lconst ⊗ₘ eIso.inv) m ≫
        twistedCohomologyCoefficientMap R U cTIso.inv m := by
    rw [← twistedCohomologyCoefficientMap_comp, ← twistedCohomologyCoefficientMap_comp, hNat]
  rw [unorderedConfigUntwistedCupAction_apply, unorderedConfigTwistedCohomologyEvenIso_def,
    unorderedConfigTwistedCohomologyEvenIso_def]
  simp only [Iso.trans_hom, twistedCohomologyCoefficientIso_hom, Iso.symm_hom]
  change (cIso m).hom ((twistedCohomologyCoefficientMap R U uIso.inv m ≫
      twistedCohomologyCoefficientMap R U eIso.inv m) (twistedCup Lconst Lsign (λ_ U).hom r s m h
        (((B.singularCohomologyChainCoefficientIso R (ModuleCat.of R R)
          (Iso.refl (ModuleCat.of R R)) r) ≪≫ (cIso r).symm).hom α) β)) = _
  rw [hconst, hcompMap]
  have hcupNat := (twistedCup_coefficient_naturality (R := R) (μ := (λ_ U).hom)
    (𝟙 Lconst) eIso.inv r s m h ((cIso r).inv α) β).symm
  rw [twistedCohomologyCoefficientMap_id] at hcupNat
  change (cIso m).hom (twistedCohomologyCoefficientMap R U cTIso.inv m
    (twistedCohomologyCoefficientMap R U (𝟙 Lconst ⊗ₘ eIso.inv) m
      (twistedCup Lconst Lsign (λ_ U).hom r s m h ((cIso r).inv α) β))) = _
  rw [hcupNat, ← Iso.hom_inv_id_apply (cIso s) (twistedCohomologyCoefficientMap R U eIso.inv s β)]
  exact twistedCup_constant_eq_singularCup R B r s m h α _

private def cohenFiberAlgEvenEquiv (R : Type*) [CommRing R] {d : ℕ} (hev : Even d) :
    cohenFiberAlg R d ≃ₐ[R] TrivSqZeroExt R R := by
  let fTo := (TrivSqZeroExt.inrHom R R).comp (cohenFiberModule R d).subtype
  let toHom : cohenFiberAlg R d →ₐ[R] TrivSqZeroExt R R :=
    ExteriorAlgebra.lift R ⟨fTo, fun _ ↦ TrivSqZeroExt.inr_mul_inr R _ _⟩
  let invHom : TrivSqZeroExt R R →ₐ[R] cohenFiberAlg R d := TrivSqZeroExt.liftEquivOfComm
    ⟨LinearMap.toSpanSingleton R (cohenFiberAlg R d) (cohenFiberGen R hev), fun x y ↦ by
      change (x • cohenFiberGen R hev) * (y • cohenFiberGen R hev) = 0
      rw [smul_mul_smul_comm, cohenFiberGen_def, ExteriorAlgebra.ι_sq_zero, smul_zero]⟩
  refine AlgEquiv.ofAlgHom toHom invHom (TrivSqZeroExt.algHom_ext fun x ↦ ?_)
    (ExteriorAlgebra.hom_ext (LinearMap.ext fun m ↦ ?_))
  · change toHom (invHom (TrivSqZeroExt.inr x)) = TrivSqZeroExt.inr x
    have hinv : invHom (TrivSqZeroExt.inr x) = x • cohenFiberGen R hev := by simp [invHom]
    have hto := ExteriorAlgebra.lift_ι_apply (R := R) fTo
      (fun _ ↦ TrivSqZeroExt.inr_mul_inr R _ _) ⟨1, by simp [cohenFiberModule, hev]⟩
    rw [hinv, map_smul, cohenFiberGen_def]
    change x • (ExteriorAlgebra.lift R ⟨fTo, _⟩ (ExteriorAlgebra.ι R _)) = TrivSqZeroExt.inr x
    rw [hto]; change x • TrivSqZeroExt.inr (1 : R) = _
    rw [← TrivSqZeroExt.inr_smul, smul_eq_mul, mul_one]
  · change invHom (toHom (ExteriorAlgebra.ι R m)) = ExteriorAlgebra.ι R m
    have hto := ExteriorAlgebra.lift_ι_apply (R := R) fTo
      (fun _ ↦ TrivSqZeroExt.inr_mul_inr R _ _) m
    have hinv : invHom (TrivSqZeroExt.inr m.1) = m.1 • cohenFiberGen R hev := by simp [invHom]
    change invHom (ExteriorAlgebra.lift R ⟨fTo, _⟩ (ExteriorAlgebra.ι R m)) = _
    rw [hto]; change invHom (TrivSqZeroExt.inr m.1) = _
    rw [hinv, cohenFiberGen_def, ← LinearMap.map_smul]; congr 1; ext; simp

private lemma cohenFiberAlgEvenEquiv_ι (R : Type) [CommRing R] {d : ℕ} (hev : Even d)
    (x : cohenFiberModule R d) :
    cohenFiberAlgEvenEquiv R hev (ExteriorAlgebra.ι R x) = TrivSqZeroExt.inr x.1 :=
  ExteriorAlgebra.lift_ι_apply (R := R) _ _ x

/-- **Standard-Lean-Axioms Base-Case Check**: for $d \ge 2$, every $n \in \mathbb{N}$, and even $q$,
the degree-$0$ stabilization pullback is injective. -/
private theorem cohen_twisted_baseCase_zero {d n q : ℕ} (hd : 2 ≤ d) (hq : Even q)
    (R : Type) [CommRing R] :
    Function.Injective ((unorderedConfigStabilizeTwistedPullback (R := R) (d := d) (n := n)
      (q := q) (k := 0)).hom) := by
  let Xd := TopCat.of (Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n))
  let Xinf := TopCat.of (Topology.UnorderedConfigurationSpace HilbertInfty (Fin n))
  let bTop : Xd ⟶ Xinf := TopCat.ofHom (unorderedConfigStabilizeHilbert d n)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hd
  have : PathConnectedSpace (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin n)) :=
    OrderedConfigurationSpace.pathConnectedSpace_of_one_lt_rank hrank (Fin n)
  have : PathConnectedSpace Xd := Topology.UnorderedConfigurationSpace.mk_surjective
    |>.pathConnectedSpace Topology.UnorderedConfigurationSpace.continuous_mk
  have : PathConnectedSpace Xinf := Topology.UnorderedConfigurationSpace.mk_surjective
    |>.pathConnectedSpace Topology.UnorderedConfigurationSpace.continuous_mk
  have hnat := unorderedConfigTwistedCohomologyEvenIso_naturality R d n hq 0
  let eI := unorderedConfigTwistedCohomologyEvenIso R HilbertInfty n hq 0
  intro x y hxy
  have h1 := congrArg (unorderedConfigTwistedCohomologyEvenIso R
    (EuclideanSpace ℝ (Fin d)) n hq 0).hom.hom hxy
  have h2 := congrArg (fun φ ↦ φ.hom x) hnat; have h3 := congrArg (fun φ ↦ φ.hom y) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2 h3; rw [h2, h3] at h1
  let x₀ : Xd := Topology.UnorderedConfigurationSpace.mk
    (euclideanStandardOrderedConfig (Nat.one_le_of_lt hd) n)
  have heval := congrArg (singularCohomologyZeroEval (X := Xd) x₀) h1
  rw [singularCohomologyZeroEval_naturality, singularCohomologyZeroEval_naturality] at heval
  refine eI.toLinearEquiv.injective ?_; change eI.hom x = eI.hom y
  rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (X := Xinf) (bTop x₀) (eI.hom x),
    eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne (X := Xinf) (bTop x₀) (eI.hom y),
    heval]

/-- **Standard-Lean-Axioms Hypothesis-Sharpness Check**: the dimension hypothesis `2 ≤ d` in
`cohen_primeUnorderedConfig_twisted_cohomology` cannot be omitted — at `d = 0, p = 3, q = 0`, the
degree-$0$ stabilization pullback fails to be injective. -/
private theorem cohen_twisted_sharpness_dim_zero :
    ¬ Function.Injective ((unorderedConfigStabilizeTwistedPullback (R := ZMod 3) (d := 0)
      (n := 3) (q := 0) (k := 0)).hom) := by
  intro hinj
  let X0 := TopCat.of (Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 0)) (Fin 3))
  let Xinf := TopCat.of (Topology.UnorderedConfigurationSpace HilbertInfty (Fin 3))
  have : IsEmpty X0 := ⟨fun x ↦ by
    obtain ⟨p, _⟩ := Topology.UnorderedConfigurationSpace.mk_surjective x
    exact (by decide : (0 : Fin 3) ≠ 1) (p.2 (Subsingleton.elim _ _))⟩
  have hSub0 : Subsingleton (X0.singularCohomology (ModuleCat.of (ZMod 3) (ZMod 3)) (ZMod 3)
      (ModuleCat.of (ZMod 3) (ZMod 3)) 0) :=
    ⟨fun _ _ ↦ DirectSum.of_injective 0
      ((TopCat.subsingleton_singularCohomologyRing_of_isEmpty (X := X0) (ZMod 3)).elim _ _)⟩
  have hSubTw : Subsingleton (unorderedConfigTwistedCohomology (ZMod 3)
      (EuclideanSpace ℝ (Fin 0)) 3 0 0) := (unorderedConfigTwistedCohomologyEvenIso (ZMod 3)
        (EuclideanSpace ℝ (Fin 0)) 3 Even.zero 0).toLinearEquiv.toEquiv.subsingleton
  have : Nonempty Xinf := ⟨Topology.UnorderedConfigurationSpace.mk (Classical.arbitrary _)⟩
  have hOneNe : Xinf.singularCohomologyOne (ZMod 3) ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h := congrArg (singularCohomologyZeroEval (X := Xinf) (Classical.arbitrary _)) h0
    rwa [singularCohomologyOne_eq_zeroOne, singularCohomologyZeroEval_singularCohomologyZeroOne,
      map_zero] at h
  let eInf := unorderedConfigTwistedCohomologyEvenIso (ZMod 3) HilbertInfty 3 Even.zero 0
  have h0 : eInf.inv (Xinf.singularCohomologyOne (ZMod 3)) = 0 := hinj (hSubTw.elim _ _)
  exact hOneNe ((Iso.inv_hom_id_apply eInf _).symm.trans (by rw [h0, map_zero]))

/-- **Cohen's Even-Twist Prime Configuration Cohomology Theorem (1973 Thm. 1; 1976 LNM 533, Part
III, Thm. 5.2)**: let $d \ge 2$ and let $p$ be an odd prime. Let
$\bar\iota_{d, p}^* \colon H^*(\mathrm{F}(\mathbb{R}^\infty, p)/\mathfrak{S}_p; \mathbb{F}_p) \to
H^*(\mathrm{F}(\mathbb{R}^d, p)/\mathfrak{S}_p; \mathbb{F}_p)$ be induced by
`unorderedConfigStabilizeHilbert d p` (for any even twist $q$, the twisted cohomology
$H^*(\mathrm{F}(\mathbb{R}^d, p)/\mathfrak{S}_p; \mathcal{F}_p(q))$ is canonically identified
with untwisted $\mathbb{F}_p$-cohomology via `unorderedConfigTwistedCohomologyEvenIso`). Then:
1. In each degree $k \le (d - 1)(p - 1)$, $\bar\iota_{d, p}^*$ is injective, and in each degree
   $k \ge (d - 1)(p - 1) + 1$, $\bar\iota_{d, p}^* = 0$;
2. Setting $\varepsilon_{\mathrm{im}}$ to be the restriction of the basepoint augmentation to
   $(\bar\iota_{d, p}^*).range$, there exists an $\mathbb{F}_p$-algebra isomorphism
   $$A_d \sqcap \mathrm{im}\,\bar\iota_{d, p}^* \xrightarrow{\;\simeq_{\mathrm{alg}}\;}
   H^*(\mathrm{F}(\mathbb{R}^d, p)/\mathfrak{S}_p; \mathbb{F}_p)$$
   extending the subalgebra inclusion on $\mathrm{im}\,\bar\iota_{d, p}^*$ and mapping the exterior
   generator (when `Even d`) to a nonzero class in $H^{d-1}(\mathrm{F}(\mathbb{R}^d, p) /
   \mathfrak{S}_p; \mathbb{F}_p)$. -/
@[megatheorem_corollary]
theorem cohen_primeUnorderedConfig_even_cohomology {d p : ℕ} (hd : 2 ≤ d)
    [Fact (Nat.Prime p)] (hp : Odd p) :
    let Xd := TopCat.of (Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin p))
    let Xinf := TopCat.of (Topology.UnorderedConfigurationSpace HilbertInfty (Fin p))
    let bTop : Xd ⟶ Xinf := TopCat.ofHom (unorderedConfigStabilizeHilbert d p)
    let iotaRing := TopCat.singularCohomologyRingMap (ZMod p) bTop
    let x₀ := Topology.UnorderedConfigurationSpace.mk
      (euclideanStandardOrderedConfig (Nat.one_le_of_lt hd) p)
    let augIm : iotaRing.range →ₐ[ZMod p] ZMod p :=
      (singularCohomologyAugmentation (ZMod p) x₀).comp iotaRing.range.val
    (∀ k : ℕ, k ≤ (d - 1) * (p - 1) →
      Function.Injective
        (TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p)
          (M := ModuleCat.of (ZMod p) (ZMod p)) bTop k)) ∧
    (∀ k : ℕ, (d - 1) * (p - 1) + 1 ≤ k →
      TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p)
        (M := ModuleCat.of (ZMod p) (ZMod p)) bTop k = 0) ∧
    ∃ Φ : ConnectedWedgeSubalgebra (cohenFiberAug (ZMod p) d) augIm ≃ₐ[ZMod p]
        Xd.SingularCohomologyRing (ZMod p),
      (∀ y : iotaRing.range, ∀ hy : augIm y = 0,
        Φ (connectedWedgeInr (cohenFiberAug (ZMod p) d) hy) = y.1) ∧
      (∀ hev : Even d,
        ∃ a : Xd.singularCohomology (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p)
            (ModuleCat.of (ZMod p) (ZMod p)) (d - 1),
          a ≠ 0 ∧
          Φ (connectedWedgeInl augIm (cohenFiberGenAug_eq_zero (ZMod p) hev)) =
            DirectSum.of _ (d - 1) a) := by
  intro Xd Xinf bTop iotaRing x₀ augIm
  obtain ⟨hinjTw, hzeroTw, hoddTw, hevenTw⟩ :=
    cohen_primeUnorderedConfig_twisted_cohomology (d := d) (p := p) (q := 0) hd hp
  let fSing (k : ℕ) := TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p))
    (k := ZMod p) (M := ModuleCat.of (ZMod p) (ZMod p)) bTop k
  let eD (k : ℕ) := unorderedConfigTwistedCohomologyEvenIso (ZMod p)
    (EuclideanSpace ℝ (Fin d)) p Even.zero k
  let eI (k : ℕ) := unorderedConfigTwistedCohomologyEvenIso (ZMod p) HilbertInfty p Even.zero k
  have hnat (k : ℕ) : fSing k =
      (eI k).inv ≫ unorderedConfigStabilizeTwistedPullback (ZMod p) d p 0 k ≫ (eD k).hom := by
    rw [unorderedConfigTwistedCohomologyEvenIso_naturality (ZMod p) d p Even.zero k,
      Iso.inv_hom_id_assoc]
  refine ⟨fun k hk x y hxy ↦ ?_, fun k hk ↦ by change fSing k = 0; rw [hnat k, hzeroTw k hk]; simp,
    ?_⟩
  · change fSing k x = fSing k y at hxy; rw [hnat k] at hxy
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hxy
    exact (eI k).toLinearEquiv.symm.injective (hinjTw k hk ((eD k).toLinearEquiv.injective hxy))
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hd
  have : PathConnectedSpace (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin p)) :=
    OrderedConfigurationSpace.pathConnectedSpace_of_one_lt_rank hrank (Fin p)
  have : PathConnectedSpace Xd := Topology.UnorderedConfigurationSpace.mk_surjective
    |>.pathConnectedSpace Topology.UnorderedConfigurationSpace.continuous_mk
  have hSurjOf (k : ℕ)
      (hs : Function.Surjective ((unorderedConfigStabilizeTwistedPullback (ZMod p) d p 0 k).hom)) :
      Function.Surjective (fSing k).hom := fun z ↦ by
    obtain ⟨w, hw⟩ := hs ((eD k).inv z); exact ⟨(eI k).hom w, by rw [hnat k]; simp [hw]⟩
  by_cases hev : Even d
  · have hif : (if Even 0 then d - 1 else (d - 1) * (p - 1) / 2) = d - 1 := by simp
    have hev0 := hevenTw (by simpa using hev); dsimp only at hev0; rw [hif] at hev0
    obtain ⟨hsurjNe, lam, hlamNe, hcomplTw, hcupTw⟩ := hev0
    let a := (eD (d - 1)).hom lam
    have haNe : a ≠ 0 :=
      fun h0 ↦ hlamNe ((eD (d - 1)).toLinearEquiv.injective (by simpa [a] using h0))
    have hcupSing (r : ℕ) (hr : 1 ≤ r)
        (α : Xd.singularCohomology (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p)
          (ModuleCat.of (ZMod p) (ZMod p)) r) :
        Xd.singularCup (ZMod p) (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom r (d - 1) (r + (d - 1)) rfl α a = 0 := by
      have h0 := congrArg (eD (r + (d - 1))).hom.hom (hcupTw r hr α)
      rwa [unorderedConfigUntwistedCupAction_even_eq_singularCup (ZMod p)
        (EuclideanSpace ℝ (Fin d)) p Even.zero r (d - 1) (r + (d - 1)) rfl α lam, map_zero] at h0
    have hcomplSing :
        IsCompl (Submodule.span (ZMod p) {a}) (LinearMap.range (fSing (d - 1)).hom) := by
      let eqv := (eD (d - 1)).toLinearEquiv
      have hspan : Submodule.span (ZMod p) {a} =
          Submodule.map eqv.toLinearMap (Submodule.span (ZMod p) {lam}) := by
        rw [Submodule.map_span, Set.image_singleton]; rfl
      have hrange : LinearMap.range (fSing (d - 1)).hom = Submodule.map eqv.toLinearMap
          (LinearMap.range
            (unorderedConfigStabilizeTwistedPullback (ZMod p) d p 0 (d - 1)).hom) := by
        ext z; simp only [LinearMap.mem_range, Submodule.mem_map]
        exact ⟨fun ⟨w, hw⟩ ↦ ⟨_, ⟨(eI (d - 1)).inv w, rfl⟩, by rw [← hw, hnat (d - 1)]; rfl⟩,
          fun ⟨_, ⟨w, rfl⟩, hz⟩ ↦ ⟨(eI (d - 1)).hom w, by rw [← hz, hnat (d - 1)]; simp [eqv]⟩⟩
      rw [hspan, hrange]; exact hcomplTw.map (Submodule.orderIsoMapComap eqv)
    let eFib := cohenFiberAlgEvenEquiv (ZMod p) hev
    have hfst (u : cohenFiberAlg (ZMod p) d) : (eFib u).fst = cohenFiberAug (ZMod p) d u :=
      AlgHom.congr_fun (ExteriorAlgebra.hom_ext
        (f := (TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)).comp eFib.toAlgHom)
        (g := cohenFiberAug (ZMod p) d) (LinearMap.ext fun m ↦ by
          change (eFib (ExteriorAlgebra.ι (ZMod p) m)).fst =
            cohenFiberAug (ZMod p) d (ExteriorAlgebra.ι (ZMod p) m)
          rw [cohenFiberAlgEvenEquiv_ι, TrivSqZeroExt.fst_inr, cohenFiberAug,
            ExteriorAlgebra.lift_ι_apply]; rfl)) u
    have hsmul (c : ZMod p) (hc : c • a = 0) : c = 0 := by
      by_contra hc0; apply haNe
      have hcval : c.val ≠ 0 := fun h ↦ hc0 (by rw [← ZMod.natCast_zmod_val c, h, Nat.cast_zero])
      have hu : IsUnit c := by
        rw [← ZMod.natCast_zmod_val c]
        have hndvd := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hcval) c.val_lt
        exact (ZMod.isUnit_iff_coprime c.val p).2
          (((Fact.out (p := Nat.Prime p)).coprime_iff_not_dvd.2 hndvd).symm)
      obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.1 hu
      rw [← one_smul (ZMod p) a, ← hd, mul_comm, mul_smul, hc, smul_zero]
    let aug := singularCohomologyAugmentation (ZMod p) x₀
    have haug := singularCohomologyAugmentation_def (ZMod p) x₀
    let Φ : ConnectedWedgeSubalgebra (cohenFiberAug (ZMod p) d) augIm ≃ₐ[ZMod p]
        Xd.SingularCohomologyRing (ZMod p) :=
      singularCohomologyRingTrivSqZeroWedge (R := ZMod p) bTop x₀ eFib hfst aug haug
        (d - 1) (by omega) a hsmul (fun k hk ↦ hSurjOf k (hsurjNe k hk)) hcomplSing hcupSing
    have hΦ (x) : Φ x = x.1.2.1 + (eFib x.1.1).snd • DirectSum.of _ (d - 1) a :=
      singularCohomologyRingTrivSqZeroWedge_apply (R := ZMod p) bTop x₀ eFib hfst aug haug
        (d - 1) (by omega) a hsmul (fun k hk ↦ hSurjOf k (hsurjNe k hk)) hcomplSing hcupSing x
    refine ⟨Φ, fun y hy ↦ ?_, fun hev' ↦ ⟨a, haNe, ?_⟩⟩
    · rw [hΦ]; change y.1 + (eFib 0).snd • DirectSum.of _ (d - 1) a = y.1
      rw [map_zero, TrivSqZeroExt.snd_zero, zero_smul, add_zero]
    · rw [hΦ]; change (0 : Xd.SingularCohomologyRing (ZMod p)) +
        (eFib (cohenFiberGen (ZMod p) hev')).snd • DirectSum.of _ (d - 1) a = _
      rw [cohenFiberGen_def, cohenFiberAlgEvenEquiv_ι, TrivSqZeroExt.snd_inr, one_smul, zero_add]
  · have hsurjAll := hoddTw (by simpa using (Nat.not_even_iff_odd.1 hev))
    have hrangeTop (z : Xd.SingularCohomologyRing (ZMod p)) : z ∈ iotaRing.range := by
      induction z using DirectSum.induction_on with
      | zero => exact zero_mem _
      | of k c =>
        obtain ⟨w, hw⟩ := hSurjOf k (hsurjAll k) c
        refine ⟨DirectSum.of _ k w, ?_⟩; change iotaRing (DirectSum.of _ k w) = _
        rw [TopCat.singularCohomologyRingMap_of, hw]
      | add u v hu hv => exact Subalgebra.add_mem _ hu hv
    let Φhom : ConnectedWedgeSubalgebra (cohenFiberAug (ZMod p) d) augIm →ₐ[ZMod p]
        Xd.SingularCohomologyRing (ZMod p) :=
      iotaRing.range.val.comp (connectedWedgeSnd (cohenFiberAug (ZMod p) d) augIm)
    have hbij : Function.Bijective Φhom :=
      ⟨fun x y hxy ↦ by
        have h2 : x.1.2 = y.1.2 := Subtype.ext hxy
        have h1 : x.1.1 = y.1.1 := (cohenFiberAlgOddEquiv (ZMod p) hev).injective <| by
          rw [cohenFiberAlgOddEquiv_apply, cohenFiberAlgOddEquiv_apply,
            mem_connectedWedgeSubalgebra_iff.1 x.2, mem_connectedWedgeSubalgebra_iff.1 y.2, h2]
        exact Subtype.ext (Prod.ext h1 h2),
       fun z ↦ ⟨⟨(algebraMap (ZMod p) _ (augIm ⟨z, hrangeTop z⟩), ⟨z, hrangeTop z⟩),
         by rw [mem_connectedWedgeSubalgebra_iff]; simp⟩, rfl⟩⟩
    exact ⟨AlgEquiv.ofBijective Φhom hbij, fun _ _ ↦ rfl, fun hev' ↦ absurd hev' hev⟩

/-- **Cohen's Odd-Twist Prime Configuration Cohomology Theorem (1973 Thm. 2; 1976 LNM 533, Part
III, Thm. 5.3)**: let $d \ge 2$, let $p$ be an odd prime, and let $q \in \mathbb{N}$ be odd. Let
$\iota_{d, p}^* := \mathrm{unorderedConfigStabilizeTwistedPullback}\;(\mathrm{ZMod}\;p)\;d\;p\;q$.
Then:
1. For $k \le (d - 1)(p - 1)$, $\iota_{d, p}^* k$ is injective, and for $k \ge (d - 1)(p - 1) + 1$,
   $\iota_{d, p}^* k = 0$;
2. When `Even d`, $\iota_{d, p}^* k$ is surjective in every degree $k \in \mathbb{N}$ ($M_d = 0$);
3. When `Odd d`, $\iota_{d, p}^* k$ is surjective in every degree
   $k \neq \frac{1}{2}(d - 1)(p - 1)$,
   and in degree $m_0 := \frac{1}{2}(d - 1)(p - 1)$ there exists a nonzero class $\lambda$
   cup-annihilated by all positive-degree untwisted classes in $H^{r \ge 1}(\mathrm{F}(\mathbb{R}^d,
   p)/\mathfrak{S}_p; \mathbb{F}_p)$ whose $\mathbb{F}_p$-span is complementary to
   $\mathrm{im}(\iota_{d, p}^* m_0)$. -/
@[megatheorem_corollary]
theorem cohen_primeUnorderedConfig_odd_cohomology {d p q : ℕ} (hd : 2 ≤ d)
    [Fact (Nat.Prime p)] (hp : Odd p) (hq : Odd q) :
    (∀ k : ℕ, k ≤ (d - 1) * (p - 1) →
      Function.Injective
        ((unorderedConfigStabilizeTwistedPullback (R := ZMod p) (d := d) (n := p) (q := q)
          (k := k)).hom)) ∧
    (∀ k : ℕ, (d - 1) * (p - 1) + 1 ≤ k →
      unorderedConfigStabilizeTwistedPullback (R := ZMod p) (d := d) (n := p) (q := q)
        (k := k) = 0) ∧
    (Even d → ∀ k : ℕ,
      Function.Surjective
        ((unorderedConfigStabilizeTwistedPullback (R := ZMod p) (d := d) (n := p) (q := q)
          (k := k)).hom)) ∧
    (Odd d →
      let m₀ := (d - 1) * (p - 1) / 2
      (∀ k : ℕ, k ≠ m₀ →
        Function.Surjective
          ((unorderedConfigStabilizeTwistedPullback (R := ZMod p) (d := d) (n := p) (q := q)
            (k := k)).hom)) ∧
      ∃ lam : (unorderedConfigTwistedCohomology (ZMod p) (EuclideanSpace ℝ (Fin d)) p q m₀ : Type),
        lam ≠ 0 ∧
        IsCompl (Submodule.span (ZMod p) {lam})
          (LinearMap.range
            (unorderedConfigStabilizeTwistedPullback (R := ZMod p) (d := d) (n := p) (q := q)
              (k := m₀)).hom) ∧
        ∀ (r : ℕ), 1 ≤ r →
          ∀ α : (TopCat.of
              (Topology.UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d))
                (Fin p))).singularCohomology
              (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) r,
            unorderedConfigUntwistedCupAction (R := ZMod p)
              (X := EuclideanSpace ℝ (Fin d)) (n := p) (q := q)
              (r := r) (s := m₀) (m := r + m₀) rfl α lam = 0) := by
  obtain ⟨hinj, hzero, hodd, heven⟩ :=
    cohen_primeUnorderedConfig_twisted_cohomology (d := d) (p := p) (q := q) hd hp
  refine ⟨hinj, hzero, fun hdEv ↦ hodd (hdEv.add_odd hq), fun hdOdd ↦ ?_⟩
  have hif : (if Even q then d - 1 else (d - 1) * (p - 1) / 2) = (d - 1) * (p - 1) / 2 := by
    simp [Nat.not_even_iff_odd.2 hq]
  have hev' := heven (hdOdd.add_odd hq); dsimp only at hev'; rw [hif] at hev'; exact hev'

end PaperLib.AlgebraicTopology

end
