module

public import PaperLib.Order.Extension.PreferenceContour
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-!
# Interpersonal Comparability and Characterization of Social Cost Functions

Axiomatic theory of interpersonal comparability of individual cost profiles $u : N \to \mathbb{R}$
and characterization and impossibility theorems for social cost functions (SCFs)
$C : (N \to \mathbb{R}) \to \mathbb{R}$:

1. **Interpersonal comparability invariance predicates**:
   `PaperLib.SocialChoice.IsOLCInvariant`, `PaperLib.SocialChoice.IsCNCInvariant`,
   `PaperLib.SocialChoice.IsCUCInvariant`, and `PaperLib.SocialChoice.IsCFCInvariant`, together
   with the invariance hierarchy (`IsCNCInvariant.isCUCInvariant`, `IsCUCInvariant.isCFCInvariant`,
   `IsOLCInvariant.isCFCInvariant`), bridge to `Order.RepresentsPreference`, and
   `PaperLib.SocialChoice.isCFCTransform_iff_isOLC_and_isCUC`.
2. **Canonical social cost functions**:
   - `PaperLib.SocialChoice.rawlsianSCF`: worst-off cost $\max_{i \in N} u_i$ (continuity,
     convexity, and OLC invariance).
   - `PaperLib.SocialChoice.utilitarianSCF`: weighted sum $\sum_{i \in N} c_i u_i$ (continuity and
     CUC invariance).
   - `PaperLib.SocialChoice.nashSCF` and `PaperLib.SocialChoice.nashWeightedSCF`: Nash and weighted
     Nash cost functionals $-\prod_{i \in N} (x_{0,i} - u_i)^{c_i}$ (covariant CNC invariance).
   - `PaperLib.SocialChoice.cfcSCF` and `PaperLib.SocialChoice.bossertKamagaSCF`:
     mean-plus-dispersion CFC functionals and the Bossert–Kamaga $\gamma$-compromise family (CFC
     invariance, convexity, and Weak/Strong Pareto monotonicity).
3. **Characterization and impossibility theorems**:
   - `PaperLib.SocialChoice.normalizeSCF`: diagonal certainty-equivalent normalization
     $\sup \{ t \in \mathbb{R} \mid C(t \mathbf{1}) \le C(u) \}$ for continuous Weak-Pareto SCFs,
     preserving continuity, order equivalence, and all comparability and permutation invariances.
   - `PaperLib.SocialChoice.exists_weights_utilitarian_of_isCUCInvariant`,
     `PaperLib.SocialChoice.pos_weights_of_strongPareto`, and
     `PaperLib.SocialChoice.uniform_weights_of_permInvariant`: characterization of continuous
     Weak-Pareto CUC-invariant SCFs as nonnegative-weight utilitarian rules, with strictly positive
     weights under Strong Pareto and uniform weights $1/|N|$ under permutation invariance.
   - `PaperLib.SocialChoice.exists_posHom_cfc_of_isCFCInvariant`: characterization of continuous
     Weak-Pareto CFC-invariant SCFs via positively homogeneous dispersion functionals.
   - `PaperLib.SocialChoice.SatisfiesHammondEquity`,
     `PaperLib.SocialChoice.eq_rawlsian_of_weakPareto_continuous_hammondEquity`, and
     `PaperLib.SocialChoice.exists_minimin_olcInvariant_not_rawlsian`: characterization of the
     Rawlsian SCF by continuity, Weak Pareto, and Hammond equity, plus minimin separation on
     `Fin 2`.
   - `PaperLib.SocialChoice.not_exists_permInvariant_cnc_of_two_agents`: Sen's impossibility
     theorem for Weak-Pareto, CNC-invariant, permutation-invariant SCFs on $|N| \ge 2$ agents.

## Main declarations

- `PaperLib.SocialChoice.IsOLCInvariant`, `PaperLib.SocialChoice.IsCNCInvariant`,
  `PaperLib.SocialChoice.IsCUCInvariant`, `PaperLib.SocialChoice.IsCFCInvariant`,
  `PaperLib.SocialChoice.IsCNCInvariant.isCUCInvariant`,
  `PaperLib.SocialChoice.IsCUCInvariant.isCFCInvariant`,
  `PaperLib.SocialChoice.IsOLCInvariant.isCFCInvariant`,
  `PaperLib.SocialChoice.isCFCTransform_iff_isOLC_and_isCUC`.
- `PaperLib.SocialChoice.rawlsianSCF`, `PaperLib.SocialChoice.continuous_rawlsianSCF`,
  `PaperLib.SocialChoice.isOLCInvariant_rawlsianSCF`,
  `PaperLib.SocialChoice.convexOn_rawlsianSCF`.
- `PaperLib.SocialChoice.utilitarianSCF`, `PaperLib.SocialChoice.continuous_utilitarianSCF`,
  `PaperLib.SocialChoice.isCUCInvariant_utilitarianSCF`.
- `PaperLib.SocialChoice.nashSCF`, `PaperLib.SocialChoice.nashWeightedSCF`,
  `PaperLib.SocialChoice.isCNCInvariant_nashSCF`,
  `PaperLib.SocialChoice.isCNCInvariant_nashWeightedSCF`.
- `PaperLib.SocialChoice.cfcSCF`, `PaperLib.SocialChoice.isCFCInvariant_cfcSCF_of_posHom`,
  `PaperLib.SocialChoice.bossertKamagaSCF`,
  `PaperLib.SocialChoice.isCFCInvariant_bossertKamagaSCF`,
  `PaperLib.SocialChoice.strictMono_bossertKamagaSCF`,
  `PaperLib.SocialChoice.strongPareto_bossertKamagaSCF`.
- `PaperLib.SocialChoice.normalizeSCF`, `PaperLib.SocialChoice.continuous_normalizeSCF`,
  `PaperLib.SocialChoice.normalizeSCF_le_iff`.
- `PaperLib.SocialChoice.exists_weights_utilitarian_of_isCUCInvariant`,
  `PaperLib.SocialChoice.pos_weights_of_strongPareto`,
  `PaperLib.SocialChoice.uniform_weights_of_permInvariant`.
- `PaperLib.SocialChoice.exists_posHom_cfc_of_isCFCInvariant`.
- `PaperLib.SocialChoice.SatisfiesHammondEquity`,
  `PaperLib.SocialChoice.satisfiesHammondEquity_rawlsianSCF`,
  `PaperLib.SocialChoice.eq_rawlsian_of_weakPareto_continuous_hammondEquity`,
  `PaperLib.SocialChoice.exists_minimin_olcInvariant_not_rawlsian`.
- `PaperLib.SocialChoice.not_exists_permInvariant_cnc_of_two_agents`.

## References

- C. d'Aspremont and L. Gevers, *Equity and the Informational Basis of Collective Choice*,
  Rev. Econ. Stud. 44 (1977), 199–209.
- W. Bossert and K. Kamaga, *An Axiomatization of the Compromise Social Welfare Ordering*,
  Soc. Choice Welf. 55 (2020), 689–707.
- W. Bossert and J. A. Weymark, *Utility in Social Choice*, in Handbook of Utility Theory,
  Vol. 2, Springer, 2004, pp. 1099–1177.
- L. Gevers, *On Interpersonal Comparability and Social Welfare Orderings*, Econometrica 47
  (1979), 75–89, doi:10.2307/1912347.
- P. J. Hammond, *Equity, Arrow's Conditions, and Rawls' Difference Principle*, Econometrica 44
  (1976), 793–804, doi:10.2307/1913445.
- M. Kaneko and K. Nakamura, *The Nash Social Welfare Function*, Econometrica 47 (1979), 423–435,
  doi:10.2307/1914191.
- K. W. S. Roberts, *Interpersonal Comparability and Social Choice Theory*, Rev. Econ. Stud. 47
  (1980), 421–439.
- A. K. Sen, *Collective Choice and Social Welfare*, Holden-Day, 1970.
- A. K. Sen, *On Weights and Measures: Informational Constraints in Social Welfare Analysis*,
  Econometrica 45 (1977), 1539–1572, doi:10.2307/1913949.
-/

public section

namespace PaperLib.SocialChoice

section ComparabilityInvariance

variable {N : Type*}

/-- Common ordinal level transformation (OLC) invariance: applying any strictly increasing map
$\varphi : \mathbb{R} \to \mathbb{R}$ across all agents preserves the weak social ordering. -/
def IsOLCInvariant (C : (N → ℝ) → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ), StrictMono φ →
    ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ φ (u i)) ≤ C (fun i ↦ φ (v i))

/-- Definitional equality expanding `PaperLib.SocialChoice.IsOLCInvariant`. -/
lemma isOLCInvariant_def (C : (N → ℝ) → ℝ) :
    IsOLCInvariant C = (∀ (φ : ℝ → ℝ), StrictMono φ →
      ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ φ (u i)) ≤ C (fun i ↦ φ (v i))) := by rfl

/-- Characterization of `PaperLib.SocialChoice.IsOLCInvariant`. -/
@[grind =] lemma isOLCInvariant_iff {C : (N → ℝ) → ℝ} :
    IsOLCInvariant C ↔ ∀ (φ : ℝ → ℝ), StrictMono φ →
      ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ φ (u i)) ≤ C (fun i ↦ φ (v i)) := Iff.rfl

/-- Strict-order preservation under `PaperLib.SocialChoice.IsOLCInvariant`. -/
lemma IsOLCInvariant.lt_iff {C : (N → ℝ) → ℝ} (hC : IsOLCInvariant C) {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (u v : N → ℝ) :
    C u < C v ↔ C (fun i ↦ φ (u i)) < C (fun i ↦ φ (v i)) := by
  rw [← not_le, ← not_le, hC φ hφ v u]

/-- Indifference preservation under `PaperLib.SocialChoice.IsOLCInvariant`. -/
lemma IsOLCInvariant.eq_iff {C : (N → ℝ) → ℝ} (hC : IsOLCInvariant C) {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (u v : N → ℝ) :
    C u = C v ↔ C (fun i ↦ φ (u i)) = C (fun i ↦ φ (v i)) := by
  simp only [le_antisymm_iff, hC φ hφ u v, hC φ hφ v u]

/-- Bridge between OLC invariance of $C$ and `Order.RepresentsPreference` for $-C$. -/
lemma isOLCInvariant_iff_representsPreference (C : (N → ℝ) → ℝ) :
    IsOLCInvariant C ↔ ∀ (φ : ℝ → ℝ), StrictMono φ →
      Order.RepresentsPreference (fun u v ↦ C u ≤ C v) (fun u ↦ -C (fun i ↦ φ (u i))) := by
  simp only [isOLCInvariant_iff, Order.representsPreference_iff, neg_le_neg_iff]

/-- Cardinal non-comparable transformation (CNC) invariance: independent positive affine maps
$t \mapsto a_i t + b_i$ ($a_i > 0$) preserve the weak social ordering. -/
def IsCNCInvariant (C : (N → ℝ) → ℝ) : Prop :=
  ∀ (a b : N → ℝ), (∀ i, 0 < a i) →
    ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ a i * u i + b i) ≤ C (fun i ↦ a i * v i + b i)

/-- Definitional equality expanding `PaperLib.SocialChoice.IsCNCInvariant`. -/
lemma isCNCInvariant_def (C : (N → ℝ) → ℝ) :
    IsCNCInvariant C = (∀ (a b : N → ℝ), (∀ i, 0 < a i) →
      ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ a i * u i + b i) ≤ C (fun i ↦ a i * v i + b i)) := by
  rfl

/-- Characterization of `PaperLib.SocialChoice.IsCNCInvariant`. -/
@[grind =] lemma isCNCInvariant_iff {C : (N → ℝ) → ℝ} :
    IsCNCInvariant C ↔ ∀ (a b : N → ℝ), (∀ i, 0 < a i) →
      ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ a i * u i + b i) ≤ C (fun i ↦ a i * v i + b i) :=
  Iff.rfl

/-- Strict-order preservation under `PaperLib.SocialChoice.IsCNCInvariant`. -/
lemma IsCNCInvariant.lt_iff {C : (N → ℝ) → ℝ} (hC : IsCNCInvariant C) {a b : N → ℝ}
    (ha : ∀ i, 0 < a i) (u v : N → ℝ) :
    C u < C v ↔ C (fun i ↦ a i * u i + b i) < C (fun i ↦ a i * v i + b i) := by
  rw [← not_le, ← not_le, hC a b ha v u]

/-- Indifference preservation under `PaperLib.SocialChoice.IsCNCInvariant`. -/
lemma IsCNCInvariant.eq_iff {C : (N → ℝ) → ℝ} (hC : IsCNCInvariant C) {a b : N → ℝ}
    (ha : ∀ i, 0 < a i) (u v : N → ℝ) :
    C u = C v ↔ C (fun i ↦ a i * u i + b i) = C (fun i ↦ a i * v i + b i) := by
  simp only [le_antisymm_iff, hC a b ha u v, hC a b ha v u]

/-- Cardinal unit-comparable transformation (CUC) invariance: common positive scale $a > 0$ and
agent-specific shifts $b_i \in \mathbb{R}$ preserve the weak social ordering. -/
def IsCUCInvariant (C : (N → ℝ) → ℝ) : Prop :=
  ∀ (a : ℝ) (b : N → ℝ), 0 < a →
    ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ a * u i + b i) ≤ C (fun i ↦ a * v i + b i)

/-- Definitional equality expanding `PaperLib.SocialChoice.IsCUCInvariant`. -/
lemma isCUCInvariant_def (C : (N → ℝ) → ℝ) :
    IsCUCInvariant C = (∀ (a : ℝ) (b : N → ℝ), 0 < a →
      ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ a * u i + b i) ≤ C (fun i ↦ a * v i + b i)) := by rfl

/-- Characterization of `PaperLib.SocialChoice.IsCUCInvariant`. -/
@[grind =] lemma isCUCInvariant_iff {C : (N → ℝ) → ℝ} :
    IsCUCInvariant C ↔ ∀ (a : ℝ) (b : N → ℝ), 0 < a →
      ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ a * u i + b i) ≤ C (fun i ↦ a * v i + b i) :=
  Iff.rfl

/-- Strict-order preservation under `PaperLib.SocialChoice.IsCUCInvariant`. -/
lemma IsCUCInvariant.lt_iff {C : (N → ℝ) → ℝ} (hC : IsCUCInvariant C) {a : ℝ} (b : N → ℝ)
    (ha : 0 < a) (u v : N → ℝ) :
    C u < C v ↔ C (fun i ↦ a * u i + b i) < C (fun i ↦ a * v i + b i) := by
  rw [← not_le, ← not_le, hC a b ha v u]

/-- Indifference preservation under `PaperLib.SocialChoice.IsCUCInvariant`. -/
lemma IsCUCInvariant.eq_iff {C : (N → ℝ) → ℝ} (hC : IsCUCInvariant C) {a : ℝ} (b : N → ℝ)
    (ha : 0 < a) (u v : N → ℝ) :
    C u = C v ↔ C (fun i ↦ a * u i + b i) = C (fun i ↦ a * v i + b i) := by
  simp only [le_antisymm_iff, hC a b ha u v, hC a b ha v u]

/-- Cardinal full-comparable transformation (CFC) invariance: common positive affine maps
$t \mapsto a t + b$ ($a > 0$, $b \in \mathbb{R}$) preserve the weak social ordering. -/
def IsCFCInvariant (C : (N → ℝ) → ℝ) : Prop :=
  ∀ (a b : ℝ), 0 < a →
    ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ a * u i + b) ≤ C (fun i ↦ a * v i + b)

/-- Definitional equality expanding `PaperLib.SocialChoice.IsCFCInvariant`. -/
lemma isCFCInvariant_def (C : (N → ℝ) → ℝ) :
    IsCFCInvariant C = (∀ (a b : ℝ), 0 < a →
      ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ a * u i + b) ≤ C (fun i ↦ a * v i + b)) := by rfl

/-- Characterization of `PaperLib.SocialChoice.IsCFCInvariant`. -/
@[grind =] lemma isCFCInvariant_iff {C : (N → ℝ) → ℝ} :
    IsCFCInvariant C ↔ ∀ (a b : ℝ), 0 < a →
      ∀ u v : N → ℝ, C u ≤ C v ↔ C (fun i ↦ a * u i + b) ≤ C (fun i ↦ a * v i + b) := Iff.rfl

/-- Strict-order preservation under `PaperLib.SocialChoice.IsCFCInvariant`. -/
lemma IsCFCInvariant.lt_iff {C : (N → ℝ) → ℝ} (hC : IsCFCInvariant C) {a : ℝ} (b : ℝ)
    (ha : 0 < a) (u v : N → ℝ) :
    C u < C v ↔ C (fun i ↦ a * u i + b) < C (fun i ↦ a * v i + b) := by
  rw [← not_le, ← not_le, hC a b ha v u]

/-- Indifference preservation under `PaperLib.SocialChoice.IsCFCInvariant`. -/
lemma IsCFCInvariant.eq_iff {C : (N → ℝ) → ℝ} (hC : IsCFCInvariant C) {a : ℝ} (b : ℝ)
    (ha : 0 < a) (u v : N → ℝ) :
    C u = C v ↔ C (fun i ↦ a * u i + b) = C (fun i ↦ a * v i + b) := by
  simp only [le_antisymm_iff, hC a b ha u v, hC a b ha v u]

/-- CNC invariance implies CUC invariance. -/
theorem IsCNCInvariant.isCUCInvariant {C : (N → ℝ) → ℝ} (hC : IsCNCInvariant C) :
    IsCUCInvariant C :=
  fun a b ha u v ↦ hC (fun _ ↦ a) b (fun _ ↦ ha) u v

/-- CUC invariance implies CFC invariance. -/
theorem IsCUCInvariant.isCFCInvariant {C : (N → ℝ) → ℝ} (hC : IsCUCInvariant C) :
    IsCFCInvariant C :=
  fun a b ha u v ↦ hC a (fun _ ↦ b) ha u v

/-- OLC invariance implies CFC invariance. -/
theorem IsOLCInvariant.isCFCInvariant {C : (N → ℝ) → ℝ} (hC : IsOLCInvariant C) :
    IsCFCInvariant C := by
  intro a b ha u v
  exact hC (fun t ↦ a * t + b)
    (fun _ _ hxy ↦ add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b) u v

/-- CNC invariance implies CFC invariance. -/
theorem IsCNCInvariant.isCFCInvariant {C : (N → ℝ) → ℝ} (hC : IsCNCInvariant C) :
    IsCFCInvariant C :=
  hC.isCUCInvariant.isCFCInvariant

/-- Transformation-group intersection theorem: $\varphi : N \to \mathbb{R} \to \mathbb{R}$ is a
common positive affine transformation $t \mapsto a t + b$ ($a > 0$) iff it is both common strictly
increasing and common-scale positive affine. -/
theorem isCFCTransform_iff_isOLC_and_isCUC (φ : N → ℝ → ℝ) :
    (∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∀ i t, φ i t = a * t + b) ↔
      ((∀ i j, φ i = φ j) ∧ ∀ i, StrictMono (φ i)) ∧
        (∃ a : ℝ, 0 < a ∧ ∃ b : N → ℝ, ∀ i t, φ i t = a * t + b i) := by
  constructor
  · rintro ⟨a, ha, b, hφ⟩
    refine ⟨⟨fun i j ↦ ?_, fun i x y hxy ↦ ?_⟩, ⟨a, ha, fun _ ↦ b, hφ⟩⟩
    · ext t; rw [hφ i t, hφ j t]
    · rw [hφ i x, hφ i y]; exact add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b
  · rintro ⟨⟨heq, _⟩, ⟨a, ha, b, hφ⟩⟩
    rcases isEmpty_or_nonempty N with _ | ⟨⟨i₀⟩⟩
    · exact ⟨1, zero_lt_one, 0, fun i ↦ (IsEmpty.false i).elim⟩
    · exact ⟨a, ha, b i₀, fun i t ↦ by rw [heq i i₀, hφ i₀ t]⟩

/-- Nonempty-agent form of `PaperLib.SocialChoice.isCFCTransform_iff_isOLC_and_isCUC` using a single
representative agent $i_0 \in N$ for strict monotonicity. -/
theorem isCFCTransform_iff_isOLC_and_isCUC_of_nonempty (φ : N → ℝ → ℝ) (i₀ : N) :
    (∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∀ i t, φ i t = a * t + b) ↔
      ((∀ i j, φ i = φ j) ∧ StrictMono (φ i₀)) ∧
        (∃ a : ℝ, 0 < a ∧ ∃ b : N → ℝ, ∀ i t, φ i t = a * t + b i) := by
  rw [isCFCTransform_iff_isOLC_and_isCUC]
  exact and_congr_left' (and_congr_right fun heq ↦
    ⟨fun h ↦ h i₀, fun h i ↦ (heq i i₀).symm ▸ h⟩)

end ComparabilityInvariance

section CanonicalSCFs

variable {N : Type*}

private lemma continuous_finset_sum' {X : Type*} [TopologicalSpace X] (s : Finset N)
    (f : N → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The Rawlsian (minimax / worst-off) social cost function $\max_{i \in N} u_i$. -/
def rawlsianSCF [Fintype N] [Nonempty N] (u : N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty u

/-- Definitional equality expanding `PaperLib.SocialChoice.rawlsianSCF`. -/
lemma rawlsianSCF_def [Fintype N] [Nonempty N] (u : N → ℝ) :
    rawlsianSCF u = Finset.univ.sup' Finset.univ_nonempty u := by rfl

/-- Evaluation of `PaperLib.SocialChoice.rawlsianSCF` on a constant profile. -/
@[simp] lemma rawlsianSCF_const [Fintype N] [Nonempty N] (t : ℝ) :
    rawlsianSCF (fun _ : N ↦ t) = t :=
  Finset.sup'_const Finset.univ_nonempty t

/-- Every agent's cost is bounded above by `PaperLib.SocialChoice.rawlsianSCF`. -/
lemma le_rawlsianSCF [Fintype N] [Nonempty N] (u : N → ℝ) (i : N) :
    u i ≤ rawlsianSCF u :=
  Finset.le_sup' u (Finset.mem_univ i)

/-- Upper-bound characterization of `PaperLib.SocialChoice.rawlsianSCF`. -/
@[grind =] lemma rawlsianSCF_le_iff [Fintype N] [Nonempty N] {u : N → ℝ} {t : ℝ} :
    rawlsianSCF u ≤ t ↔ ∀ i, u i ≤ t := by
  simp only [rawlsianSCF, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

/-- Attainment of `PaperLib.SocialChoice.rawlsianSCF` at some agent $i \in N$. -/
lemma exists_eq_rawlsianSCF [Fintype N] [Nonempty N] (u : N → ℝ) :
    ∃ i, rawlsianSCF u = u i :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  ⟨i, hi⟩

/-- Weak monotonicity of `PaperLib.SocialChoice.rawlsianSCF`. -/
lemma rawlsianSCF_mono [Fintype N] [Nonempty N] {u v : N → ℝ} (h : ∀ i, u i ≤ v i) :
    rawlsianSCF u ≤ rawlsianSCF v :=
  rawlsianSCF_le_iff.mpr fun i ↦ (h i).trans (le_rawlsianSCF v i)

/-- Strict Pareto monotonicity of `PaperLib.SocialChoice.rawlsianSCF`. -/
lemma rawlsianSCF_strictMono [Fintype N] [Nonempty N] {u v : N → ℝ} (h : ∀ i, u i < v i) :
    rawlsianSCF u < rawlsianSCF v := by
  obtain ⟨i, hi⟩ := exists_eq_rawlsianSCF u
  rw [hi]; exact (h i).trans_le (le_rawlsianSCF v i)

/-- Commutation of `PaperLib.SocialChoice.rawlsianSCF` with a strictly increasing transformation. -/
lemma rawlsianSCF_comp_strictMono [Fintype N] [Nonempty N] {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (u : N → ℝ) :
    rawlsianSCF (fun i ↦ φ (u i)) = φ (rawlsianSCF u) := by
  apply le_antisymm
  · exact rawlsianSCF_le_iff.mpr fun i ↦ hφ.monotone (le_rawlsianSCF u i)
  · obtain ⟨i, hi⟩ := exists_eq_rawlsianSCF u
    rw [hi]; exact le_rawlsianSCF (fun j ↦ φ (u j)) i

/-- Positive homogeneity of `PaperLib.SocialChoice.rawlsianSCF` for nonnegative scalars. -/
lemma rawlsianSCF_smul_of_nonneg [Fintype N] [Nonempty N] {a : ℝ} (ha : 0 ≤ a) (u : N → ℝ) :
    rawlsianSCF (fun i ↦ a * u i) = a * rawlsianSCF u := by
  apply le_antisymm
  · exact rawlsianSCF_le_iff.mpr fun i ↦ mul_le_mul_of_nonneg_left (le_rawlsianSCF u i) ha
  · obtain ⟨i, hi⟩ := exists_eq_rawlsianSCF u
    rw [hi]; exact le_rawlsianSCF (fun j ↦ a * u j) i

/-- Constant-shift equivariance of `PaperLib.SocialChoice.rawlsianSCF`. -/
lemma rawlsianSCF_add_const [Fintype N] [Nonempty N] (u : N → ℝ) (b : ℝ) :
    rawlsianSCF (fun i ↦ u i + b) = rawlsianSCF u + b := by
  apply le_antisymm
  · exact rawlsianSCF_le_iff.mpr fun i ↦ add_le_add_left (le_rawlsianSCF u i) b
  · obtain ⟨i, hi⟩ := exists_eq_rawlsianSCF u
    rw [hi]; exact le_rawlsianSCF (fun j ↦ u j + b) i

private lemma continuous_finset_sup' (s : Finset N) :
    ∀ hs : s.Nonempty, Continuous (fun u : N → ℝ ↦ s.sup' hs u) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
  | @insert a s _ ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have hsing : (fun u : N → ℝ ↦ (insert a (∅ : Finset N)).sup'
          (Finset.insert_nonempty a ∅) u) = fun u ↦ u a := rfl
      rw [hsing]; exact continuous_apply a
    · refine ((continuous_apply a).max (ih hs)).congr fun u ↦ ?_
      rw [Finset.sup'_insert hs]

/-- Continuity of `PaperLib.SocialChoice.rawlsianSCF`. -/
theorem continuous_rawlsianSCF [Fintype N] [Nonempty N] :
    Continuous (rawlsianSCF : (N → ℝ) → ℝ) :=
  continuous_finset_sup' Finset.univ Finset.univ_nonempty

/-- `PaperLib.SocialChoice.rawlsianSCF` is OLC-invariant. -/
theorem isOLCInvariant_rawlsianSCF [Fintype N] [Nonempty N] :
    IsOLCInvariant (rawlsianSCF : (N → ℝ) → ℝ) := by
  intro φ hφ u v
  rw [rawlsianSCF_comp_strictMono hφ u, rawlsianSCF_comp_strictMono hφ v]
  exact hφ.le_iff_le.symm

/-- Convexity of `PaperLib.SocialChoice.rawlsianSCF` on `Set.univ`. -/
theorem convexOn_rawlsianSCF [Fintype N] [Nonempty N] :
    ConvexOn ℝ Set.univ (rawlsianSCF : (N → ℝ) → ℝ) :=
  ⟨convex_univ, fun u _ v _ _ _ ha hb _ ↦ rawlsianSCF_le_iff.mpr fun i ↦
    add_le_add (mul_le_mul_of_nonneg_left (le_rawlsianSCF u i) ha)
      (mul_le_mul_of_nonneg_left (le_rawlsianSCF v i) hb)⟩

/-- The weighted utilitarian social cost function $\sum_{i \in N} c_i u_i$. -/
def utilitarianSCF [Fintype N] (c u : N → ℝ) : ℝ :=
  ∑ i, c i * u i

/-- Definitional equality expanding `PaperLib.SocialChoice.utilitarianSCF`. -/
lemma utilitarianSCF_def [Fintype N] (c u : N → ℝ) :
    utilitarianSCF c u = ∑ i, c i * u i := by rfl

/-- Evaluation of `PaperLib.SocialChoice.utilitarianSCF` on a constant profile. -/
@[simp] lemma utilitarianSCF_const [Fintype N] (c : N → ℝ) (t : ℝ) :
    utilitarianSCF c (fun _ ↦ t) = (∑ i, c i) * t := by
  simp only [utilitarianSCF, Finset.sum_mul]

/-- Evaluation of `PaperLib.SocialChoice.utilitarianSCF` on a basis vector `Pi.single i t`. -/
lemma utilitarianSCF_single [Fintype N] [DecidableEq N] (c : N → ℝ) (i : N) (t : ℝ) :
    utilitarianSCF c (Pi.single i t) = c i * t := by
  simp only [utilitarianSCF]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
  · intro j _ hj; simp only [Pi.single_eq_of_ne hj, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Affine equivariance of `PaperLib.SocialChoice.utilitarianSCF`. -/
lemma utilitarianSCF_affine [Fintype N] (c : N → ℝ) (a : ℝ) (b u : N → ℝ) :
    utilitarianSCF c (fun i ↦ a * u i + b i) = a * utilitarianSCF c u + utilitarianSCF c b := by
  simp only [utilitarianSCF, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Continuity of `PaperLib.SocialChoice.utilitarianSCF`. -/
theorem continuous_utilitarianSCF [Fintype N] (c : N → ℝ) :
    Continuous (utilitarianSCF c) :=
  continuous_finset_sum' Finset.univ (fun i (u : N → ℝ) ↦ c i * u i) fun i _ ↦
    continuous_const.mul (continuous_apply i)

/-- `PaperLib.SocialChoice.utilitarianSCF` is CUC-invariant for any weight vector
$c : N \to \mathbb{R}$. -/
theorem isCUCInvariant_utilitarianSCF [Fintype N] (c : N → ℝ) :
    IsCUCInvariant (utilitarianSCF c) := by
  intro a b ha u v
  rw [utilitarianSCF_affine, utilitarianSCF_affine, add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- The Nash social cost function $-\prod_{i \in N} (x_{0,i} - u_i)$ relative to $x_0$. -/
def nashSCF [Fintype N] (x₀ u : N → ℝ) : ℝ :=
  - ∏ i, (x₀ i - u i)

/-- Definitional equality expanding `PaperLib.SocialChoice.nashSCF`. -/
lemma nashSCF_def [Fintype N] (x₀ u : N → ℝ) :
    nashSCF x₀ u = - ∏ i, (x₀ i - u i) := by rfl

/-- Evaluation of `PaperLib.SocialChoice.nashSCF` at the reference point $x_0$ for nonempty $N$. -/
@[simp, grind =] lemma nashSCF_self [Fintype N] [Nonempty N] (x₀ : N → ℝ) :
    nashSCF x₀ x₀ = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  rw [nashSCF, Finset.prod_eq_zero (Finset.mem_univ i₀) (sub_self (x₀ i₀)), neg_zero]

/-- Covariant scaling identity for `PaperLib.SocialChoice.nashSCF` under independent positive affine
transformations. -/
lemma nashSCF_affine [Fintype N] (x₀ a b u : N → ℝ) :
    nashSCF (fun i ↦ a i * x₀ i + b i) (fun i ↦ a i * u i + b i) =
      (∏ i, a i) * nashSCF x₀ u := by
  simp only [nashSCF]
  have hsub : ∀ i, (a i * x₀ i + b i) - (a i * u i + b i) = a i * (x₀ i - u i) := fun i ↦ by ring
  simp_rw [hsub, Finset.prod_mul_distrib, mul_neg]

/-- Covariant CNC invariance of `PaperLib.SocialChoice.nashSCF`. -/
theorem isCNCInvariant_nashSCF [Fintype N] (x₀ a b : N → ℝ) (ha : ∀ i, 0 < a i)
    (u v : N → ℝ) :
    nashSCF x₀ u ≤ nashSCF x₀ v ↔
      nashSCF (fun i ↦ a i * x₀ i + b i) (fun i ↦ a i * u i + b i) ≤
        nashSCF (fun i ↦ a i * x₀ i + b i) (fun i ↦ a i * v i + b i) := by
  rw [nashSCF_affine, nashSCF_affine]
  exact (mul_le_mul_iff_right₀ (Finset.prod_pos fun i _ ↦ ha i)).symm

/-- The weighted Nash social cost function $-\prod_{i \in N} (x_{0,i} - u_i)^{c_i}$. -/
noncomputable def nashWeightedSCF [Fintype N] (c x₀ u : N → ℝ) : ℝ :=
  - ∏ i, (x₀ i - u i) ^ c i

/-- Definitional equality expanding `PaperLib.SocialChoice.nashWeightedSCF`. -/
lemma nashWeightedSCF_def [Fintype N] (c x₀ u : N → ℝ) :
    nashWeightedSCF c x₀ u = - ∏ i, (x₀ i - u i) ^ c i := by rfl

private lemma pos_mul_rpow {a : ℝ} (ha : 0 < a) (y c : ℝ) :
    (a * y) ^ c = a ^ c * y ^ c := by
  rcases le_or_gt 0 y with hy | hy
  · exact Real.mul_rpow ha.le hy
  · have hay : a * y < 0 := mul_neg_of_pos_of_neg ha hy
    rw [Real.rpow_def_of_neg hay, Real.rpow_def_of_pos ha, Real.rpow_def_of_neg hy,
      Real.log_mul ha.ne' hy.ne, add_mul, Real.exp_add, mul_assoc]

/-- Covariant scaling identity for `PaperLib.SocialChoice.nashWeightedSCF` when $u \le x_0$ via
`Real.mul_rpow`. -/
lemma nashWeightedSCF_affine_of_le [Fintype N] (c x₀ a b u : N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hu : u ≤ x₀) :
    nashWeightedSCF c (fun i ↦ a i * x₀ i + b i) (fun i ↦ a i * u i + b i) =
      (∏ i, a i ^ c i) * nashWeightedSCF c x₀ u := by
  simp only [nashWeightedSCF]
  have hsub : ∀ i, ((a i * x₀ i + b i) - (a i * u i + b i)) ^ c i =
      a i ^ c i * (x₀ i - u i) ^ c i := fun i ↦ by
    have heq : (a i * x₀ i + b i) - (a i * u i + b i) = a i * (x₀ i - u i) := by ring
    rw [heq]; exact Real.mul_rpow (ha i) (sub_nonneg.mpr (hu i))
  simp_rw [hsub, Finset.prod_mul_distrib, mul_neg]

/-- Covariant scaling identity for `PaperLib.SocialChoice.nashWeightedSCF` for general
`Real.rpow`. -/
lemma nashWeightedSCF_affine [Fintype N] (c x₀ a b u : N → ℝ) (ha : ∀ i, 0 < a i) :
    nashWeightedSCF c (fun i ↦ a i * x₀ i + b i) (fun i ↦ a i * u i + b i) =
      (∏ i, a i ^ c i) * nashWeightedSCF c x₀ u := by
  simp only [nashWeightedSCF]
  have hsub : ∀ i, ((a i * x₀ i + b i) - (a i * u i + b i)) ^ c i =
      a i ^ c i * (x₀ i - u i) ^ c i := fun i ↦ by
    have heq : (a i * x₀ i + b i) - (a i * u i + b i) = a i * (x₀ i - u i) := by ring
    rw [heq]; exact pos_mul_rpow (ha i) (x₀ i - u i) (c i)
  simp_rw [hsub, Finset.prod_mul_distrib, mul_neg]

/-- Covariant CNC invariance of `PaperLib.SocialChoice.nashWeightedSCF` on $u, v \le x_0$ via
`Real.mul_rpow`. -/
theorem isCNCInvariant_nashWeightedSCF_of_le [Fintype N] (c x₀ a b : N → ℝ)
    (ha : ∀ i, 0 < a i) {u v : N → ℝ} (hu : u ≤ x₀) (hv : v ≤ x₀) :
    nashWeightedSCF c x₀ u ≤ nashWeightedSCF c x₀ v ↔
      nashWeightedSCF c (fun i ↦ a i * x₀ i + b i) (fun i ↦ a i * u i + b i) ≤
        nashWeightedSCF c (fun i ↦ a i * x₀ i + b i) (fun i ↦ a i * v i + b i) := by
  rw [nashWeightedSCF_affine_of_le c x₀ a b u (fun i ↦ (ha i).le) hu,
    nashWeightedSCF_affine_of_le c x₀ a b v (fun i ↦ (ha i).le) hv]
  exact (mul_le_mul_iff_right₀
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ha i) (c i))).symm

/-- Covariant CNC invariance of `PaperLib.SocialChoice.nashWeightedSCF` for general `Real.rpow`. -/
theorem isCNCInvariant_nashWeightedSCF [Fintype N] (c x₀ a b : N → ℝ) (ha : ∀ i, 0 < a i)
    (u v : N → ℝ) :
    nashWeightedSCF c x₀ u ≤ nashWeightedSCF c x₀ v ↔
      nashWeightedSCF c (fun i ↦ a i * x₀ i + b i) (fun i ↦ a i * u i + b i) ≤
        nashWeightedSCF c (fun i ↦ a i * x₀ i + b i) (fun i ↦ a i * v i + b i) := by
  rw [nashWeightedSCF_affine c x₀ a b u ha, nashWeightedSCF_affine c x₀ a b v ha]
  exact (mul_le_mul_iff_right₀
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ha i) (c i))).symm

/-- Canonical mean-plus-dispersion form of a CFC-invariant social cost function:
$\mathrm{cfcSCF}(g, u) = \bar{u} + g(u - \bar{u}\mathbf{1})$. -/
noncomputable def cfcSCF [Fintype N] (g : (N → ℝ) → ℝ) (u : N → ℝ) : ℝ :=
  (∑ i, u i) / Fintype.card N + g (fun i ↦ u i - (∑ j, u j) / Fintype.card N)

/-- Definitional equality expanding `PaperLib.SocialChoice.cfcSCF`. -/
lemma cfcSCF_def [Fintype N] (g : (N → ℝ) → ℝ) (u : N → ℝ) :
    cfcSCF g u =
      (∑ i, u i) / Fintype.card N + g (fun i ↦ u i - (∑ j, u j) / Fintype.card N) := by rfl

/-- Evaluation of `PaperLib.SocialChoice.cfcSCF` on a constant profile for nonempty $N$. -/
@[simp] lemma cfcSCF_const [Fintype N] [Nonempty N] (g : (N → ℝ) → ℝ) (t : ℝ) :
    cfcSCF g (fun _ : N ↦ t) = t + g 0 := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [cfcSCF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ t hcard, sub_self]
  rfl

/-- Evaluation of `PaperLib.SocialChoice.cfcSCF` on a constant profile when $g(0) = 0$. -/
lemma cfcSCF_const_of_map_zero [Fintype N] [Nonempty N] {g : (N → ℝ) → ℝ} (hg0 : g 0 = 0)
    (t : ℝ) :
    cfcSCF g (fun _ : N ↦ t) = t := by
  rw [cfcSCF_const, hg0, add_zero]

/-- Positive affine equivariance of `PaperLib.SocialChoice.cfcSCF` for positively homogeneous
$g$. -/
lemma cfcSCF_affine [Fintype N] [Nonempty N] {g : (N → ℝ) → ℝ}
    (hg : ∀ r : ℝ, 0 < r → ∀ z, g (fun i ↦ r * z i) = r * g z) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (u : N → ℝ) :
    cfcSCF g (fun i ↦ a * u i + b) = a * cfcSCF g u + b := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : (∑ i : N, (a * u i + b)) / Fintype.card N =
      a * ((∑ i : N, u i) / Fintype.card N) + b := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, add_div, mul_div_assoc, mul_div_cancel_left₀ b hcard]
  have hdev : (fun i : N ↦ (a * u i + b) - (∑ j : N, (a * u j + b)) / Fintype.card N) =
      fun i ↦ a * (u i - (∑ j : N, u j) / Fintype.card N) := by
    ext i; rw [hmean]; ring
  rw [cfcSCF, hdev, hmean, hg a ha, cfcSCF]; ring

/-- Continuity of `PaperLib.SocialChoice.cfcSCF` when $g$ is continuous. -/
theorem continuous_cfcSCF [Fintype N] {g : (N → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (cfcSCF g) := by
  have hmean : Continuous (fun u : N → ℝ ↦ (∑ i, u i) / Fintype.card N) :=
    (continuous_finset_sum' Finset.univ (fun i (u : N → ℝ) ↦ u i) fun i _ ↦
      continuous_apply i).div_const _
  exact hmean.add (hg.comp (continuous_pi fun i ↦ (continuous_apply i).sub hmean))

/-- `PaperLib.SocialChoice.cfcSCF g` is CFC-invariant when $g$ is positively homogeneous of
degree $1$. -/
theorem isCFCInvariant_cfcSCF_of_posHom [Fintype N] {g : (N → ℝ) → ℝ}
    (hg : ∀ r : ℝ, 0 < r → ∀ z, g (fun i ↦ r * z i) = r * g z) :
    IsCFCInvariant (cfcSCF g) := by
  intro a b ha u v
  rcases isEmpty_or_nonempty N with _ | _
  · obtain rfl : u = v := Subsingleton.elim u v; simp only [le_refl]
  · rw [cfcSCF_affine hg ha b u, cfcSCF_affine hg ha b v, add_le_add_iff_right,
      mul_le_mul_iff_right₀ ha]

/-- The Bossert–Kamaga $\gamma$-compromise social cost function
$\mathrm{cfcSCF}(\gamma \cdot \mathrm{rawlsianSCF}, u)$. -/
noncomputable def bossertKamagaSCF [Fintype N] [Nonempty N] (γ : ℝ) (u : N → ℝ) : ℝ :=
  cfcSCF (fun z ↦ γ * rawlsianSCF z) u

/-- Definitional equality expanding `PaperLib.SocialChoice.bossertKamagaSCF`. -/
lemma bossertKamagaSCF_def [Fintype N] [Nonempty N] (γ : ℝ) (u : N → ℝ) :
    bossertKamagaSCF γ u = cfcSCF (fun z ↦ γ * rawlsianSCF z) u := by rfl

/-- Convex-combination identity for `PaperLib.SocialChoice.bossertKamagaSCF`:
$\mathrm{bossertKamagaSCF}(\gamma, u) = (1 - \gamma)\bar{u} + \gamma \max_i u_i$. -/
lemma bossertKamagaSCF_eq [Fintype N] [Nonempty N] (γ : ℝ) (u : N → ℝ) :
    bossertKamagaSCF γ u =
      (1 - γ) * ((∑ i, u i) / Fintype.card N) + γ * rawlsianSCF u := by
  rw [bossertKamagaSCF, cfcSCF]
  have hshift : rawlsianSCF (fun i ↦ u i - (∑ j, u j) / Fintype.card N) =
      rawlsianSCF u - (∑ j, u j) / Fintype.card N := by
    simpa only [sub_eq_add_neg] using
      rawlsianSCF_add_const u (-((∑ j, u j) / Fintype.card N))
  rw [hshift]; ring

/-- Evaluation of `PaperLib.SocialChoice.bossertKamagaSCF` on a constant profile. -/
@[simp] lemma bossertKamagaSCF_const [Fintype N] [Nonempty N] (γ t : ℝ) :
    bossertKamagaSCF γ (fun _ : N ↦ t) = t := by
  refine cfcSCF_const_of_map_zero (g := fun z : N → ℝ ↦ γ * rawlsianSCF z) ?_ t
  have hzero : (0 : N → ℝ) = fun _ : N ↦ 0 := rfl
  rw [hzero, rawlsianSCF_const, mul_zero]

/-- Continuity of `PaperLib.SocialChoice.bossertKamagaSCF`. -/
theorem continuous_bossertKamagaSCF [Fintype N] [Nonempty N] (γ : ℝ) :
    Continuous (bossertKamagaSCF (N := N) γ) :=
  continuous_cfcSCF (continuous_const.mul continuous_rawlsianSCF)

/-- `PaperLib.SocialChoice.bossertKamagaSCF γ` is CFC-invariant for every
$\gamma \in \mathbb{R}$. -/
theorem isCFCInvariant_bossertKamagaSCF [Fintype N] [Nonempty N] (γ : ℝ) :
    IsCFCInvariant (bossertKamagaSCF (N := N) γ) := by
  refine isCFCInvariant_cfcSCF_of_posHom fun r hr z ↦ ?_
  rw [rawlsianSCF_smul_of_nonneg hr.le z]; ring

/-- Weak Pareto strict monotonicity of `PaperLib.SocialChoice.bossertKamagaSCF γ` for
$\gamma \in [0, 1]$. -/
theorem strictMono_bossertKamagaSCF [Fintype N] [Nonempty N] {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {u v : N → ℝ} (huv : ∀ i, u i < v i) :
    bossertKamagaSCF γ u < bossertKamagaSCF γ v := by
  rw [bossertKamagaSCF_eq, bossertKamagaSCF_eq]
  have hpos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have hmean : (∑ i : N, u i) / Fintype.card N < (∑ i : N, v i) / Fintype.card N :=
    div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ huv i)
      hpos
  have hrawls : rawlsianSCF u < rawlsianSCF v := rawlsianSCF_strictMono huv
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · simp only [sub_zero, one_mul, zero_mul, add_zero, hmean]
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hmean.le (sub_nonneg.mpr hγ.2))
      (mul_lt_mul_of_pos_left hrawls hγ_pos)

/-- Strong Pareto strict monotonicity of `PaperLib.SocialChoice.bossertKamagaSCF γ` for
$\gamma \in [0, 1)$. -/
theorem strongPareto_bossertKamagaSCF [Fintype N] [Nonempty N] {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {u v : N → ℝ} (hle : ∀ i, u i ≤ v i) (hlt : ∃ i, u i < v i) :
    bossertKamagaSCF γ u < bossertKamagaSCF γ v := by
  rw [bossertKamagaSCF_eq, bossertKamagaSCF_eq]
  have hpos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨i₀, hi₀⟩ := hlt
  have hmean : (∑ i : N, u i) / Fintype.card N < (∑ i : N, v i) / Fintype.card N :=
    div_lt_div_of_pos_right
      (Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩) hpos
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hmean (sub_pos.mpr hγ.2))
    (mul_le_mul_of_nonneg_left (rawlsianSCF_mono hle) hγ.1)

/-- Convexity of `PaperLib.SocialChoice.bossertKamagaSCF γ` on `Set.univ` for
$\gamma \in [0, 1]$. -/
theorem convexOn_bossertKamagaSCF [Fintype N] [Nonempty N] {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (bossertKamagaSCF (N := N) γ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rw [bossertKamagaSCF_eq, bossertKamagaSCF_eq, bossertKamagaSCF_eq]
  have hmean : (∑ i : N, (a • u + b • v) i) / Fintype.card N =
      a * ((∑ i : N, u i) / Fintype.card N) + b * ((∑ i : N, v i) / Fintype.card N) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, add_div, mul_div_assoc]
  have hrawls : rawlsianSCF (a • u + b • v) ≤ a * rawlsianSCF u + b * rawlsianSCF v :=
    convexOn_rawlsianSCF.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  calc
    (1 - γ) * ((∑ i, (a • u + b • v) i) / Fintype.card N) + γ * rawlsianSCF (a • u + b • v)
      ≤ (1 - γ) * (a * ((∑ i, u i) / Fintype.card N) + b * ((∑ i, v i) / Fintype.card N)) +
          γ * (a * rawlsianSCF u + b * rawlsianSCF v) := by
        rw [hmean]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrawls hγ.1)
    _ = a * ((1 - γ) * ((∑ i, u i) / Fintype.card N) + γ * rawlsianSCF u) +
          b * ((1 - γ) * ((∑ i, v i) / Fintype.card N) + γ * rawlsianSCF v) := by ring

end CanonicalSCFs

section Characterizations

variable {N : Type*}

/-- Diagonal certainty-equivalent normalization of a social cost function $C$:
$\mathrm{normalizeSCF}(C, u) = \sup \{ t \in \mathbb{R} \mid C(t \mathbf{1}) \le C(u) \}$. -/
noncomputable def normalizeSCF (C : (N → ℝ) → ℝ) (u : N → ℝ) : ℝ :=
  sSup { t : ℝ | C (fun _ ↦ t) ≤ C u }

/-- Definitional equality expanding `PaperLib.SocialChoice.normalizeSCF`. -/
lemma normalizeSCF_def (C : (N → ℝ) → ℝ) (u : N → ℝ) :
    normalizeSCF C u = sSup { t : ℝ | C (fun _ ↦ t) ≤ C u } := by rfl

private lemma strictMono_diag {C : (N → ℝ) → ℝ}
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) :
    StrictMono (fun t : ℝ ↦ C (fun _ : N ↦ t)) :=
  fun _ _ hst ↦ hC_wp _ _ fun _ ↦ hst

/-- Idempotence of `PaperLib.SocialChoice.normalizeSCF` on constant profiles for Weak-Pareto
SCFs. -/
@[simp] lemma normalizeSCF_const {C : (N → ℝ) → ℝ}
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) (t : ℝ) :
    normalizeSCF C (fun _ : N ↦ t) = t := by
  have hdiag : StrictMono (fun s : ℝ ↦ C (fun _ : N ↦ s)) := strictMono_diag hC_wp
  have hset : { s : ℝ | C (fun _ : N ↦ s) ≤ C (fun _ : N ↦ t) } = Set.Iic t := by
    ext s; exact hdiag.le_iff_le
  rw [normalizeSCF, hset, csSup_Iic]

private lemma exists_diag_eq [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC_cont : Continuous C) (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v)
    (u : N → ℝ) :
    ∃ t : ℝ, C (fun _ ↦ t) = C u := by
  have hfin : Fintype N := Fintype.ofFinite N
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have hmM : m - 1 ≤ M + 1 := by
    linarith [Finset.inf'_le u (Finset.mem_univ i₀), Finset.le_sup' u (Finset.mem_univ i₀)]
  have hlow : C (fun _ ↦ m - 1) ≤ C u :=
    (hC_wp (fun _ ↦ m - 1) u fun i ↦ by linarith [Finset.inf'_le u (Finset.mem_univ i)]).le
  have hhigh : C u ≤ C (fun _ ↦ M + 1) :=
    (hC_wp u (fun _ ↦ M + 1) fun i ↦ by linarith [Finset.le_sup' u (Finset.mem_univ i)]).le
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hmM
    (hC_cont.comp (continuous_pi fun _ ↦ continuous_id)).continuousOn ⟨hlow, hhigh⟩
  exact ⟨t, ht⟩

/-- Certainty-equivalent identity $C(\mathrm{normalizeSCF}(C, u)\mathbf{1}) = C(u)$ for
continuous Weak-Pareto SCFs. -/
lemma diag_normalizeSCF_eq [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC_cont : Continuous C) (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v)
    (u : N → ℝ) :
    C (fun _ ↦ normalizeSCF C u) = C u := by
  obtain ⟨t₀, ht₀⟩ := exists_diag_eq hC_cont hC_wp u
  have hdiag : StrictMono (fun s : ℝ ↦ C (fun _ : N ↦ s)) := strictMono_diag hC_wp
  have hset : { s : ℝ | C (fun _ : N ↦ s) ≤ C u } = Set.Iic t₀ := by
    ext s; rw [Set.mem_ofPred_eq, ← ht₀, hdiag.le_iff_le, Set.mem_Iic]
  have hnorm : normalizeSCF C u = t₀ := by rw [normalizeSCF, hset, csSup_Iic]
  rw [hnorm, ht₀]

/-- `PaperLib.SocialChoice.normalizeSCF C` represents the exact same social ordering as $C$. -/
lemma normalizeSCF_le_iff [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC_cont : Continuous C) (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v)
    (u v : N → ℝ) :
    normalizeSCF C u ≤ normalizeSCF C v ↔ C u ≤ C v := by
  have hdiag : StrictMono (fun s : ℝ ↦ C (fun _ : N ↦ s)) := strictMono_diag hC_wp
  conv_rhs => rw [← diag_normalizeSCF_eq hC_cont hC_wp u, ← diag_normalizeSCF_eq hC_cont hC_wp v]
  exact hdiag.le_iff_le.symm

/-- Strict-order equivalence between `PaperLib.SocialChoice.normalizeSCF C` and $C$. -/
lemma normalizeSCF_lt_iff [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC_cont : Continuous C) (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v)
    (u v : N → ℝ) :
    normalizeSCF C u < normalizeSCF C v ↔ C u < C v := by
  rw [← not_le, ← not_le, normalizeSCF_le_iff hC_cont hC_wp v u]

/-- Indifference equivalence between `PaperLib.SocialChoice.normalizeSCF C` and $C$. -/
lemma normalizeSCF_eq_iff [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC_cont : Continuous C) (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v)
    (u v : N → ℝ) :
    normalizeSCF C u = normalizeSCF C v ↔ C u = C v := by
  simp only [le_antisymm_iff, normalizeSCF_le_iff hC_cont hC_wp u v,
    normalizeSCF_le_iff hC_cont hC_wp v u]

/-- Continuity of `PaperLib.SocialChoice.normalizeSCF C` for continuous Weak-Pareto SCFs. -/
theorem continuous_normalizeSCF [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC_cont : Continuous C) (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) :
    Continuous (normalizeSCF C) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_order]
  have hdiag : StrictMono (fun s : ℝ ↦ C (fun _ : N ↦ s)) := strictMono_diag hC_wp
  constructor
  · intro a ha
    have hlt : C (fun _ ↦ a) < C u₀ :=
      (diag_normalizeSCF_eq hC_cont hC_wp u₀).symm ▸ hdiag ha
    filter_upwards [(tendsto_order.mp hC_cont.continuousAt).1 (C (fun _ ↦ a)) hlt] with u hu
    rw [← diag_normalizeSCF_eq hC_cont hC_wp u] at hu
    exact hdiag.lt_iff_lt.mp hu
  · intro b hb
    have hlt : C u₀ < C (fun _ ↦ b) :=
      (diag_normalizeSCF_eq hC_cont hC_wp u₀).symm ▸ hdiag hb
    filter_upwards [(tendsto_order.mp hC_cont.continuousAt).2 (C (fun _ ↦ b)) hlt] with u hu
    rw [← diag_normalizeSCF_eq hC_cont hC_wp u] at hu
    exact hdiag.lt_iff_lt.mp hu

/-- Strict Pareto monotonicity of `PaperLib.SocialChoice.normalizeSCF C`. -/
lemma normalizeSCF_strictMono [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC_cont : Continuous C) (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v)
    {u v : N → ℝ} (huv : ∀ i, u i < v i) :
    normalizeSCF C u < normalizeSCF C v :=
  (normalizeSCF_lt_iff hC_cont hC_wp u v).mpr (hC_wp u v huv)

/-- Weak monotonicity of `PaperLib.SocialChoice.normalizeSCF C` for continuous Weak-Pareto SCFs. -/
lemma normalizeSCF_mono [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC_cont : Continuous C) (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v)
    {u v : N → ℝ} (huv : ∀ i, u i ≤ v i) :
    normalizeSCF C u ≤ normalizeSCF C v := by
  let w : ℕ → N → ℝ := fun n i ↦ v i + 1 / ((n : ℝ) + 1)
  have hw_tendsto : Filter.Tendsto w Filter.atTop (nhds v) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa only [add_zero] using
      (tendsto_const_nhds (x := v i)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hW_tendsto : Filter.Tendsto (fun n ↦ normalizeSCF C (w n)) Filter.atTop
      (nhds (normalizeSCF C v)) :=
    (continuous_normalizeSCF hC_cont hC_wp).continuousAt.tendsto.comp hw_tendsto
  refine ge_of_tendsto hW_tendsto (Filter.Eventually.of_forall fun n ↦ ?_)
  exact (normalizeSCF_strictMono hC_cont hC_wp fun i ↦
    lt_add_of_le_of_pos (huv i) (by positivity)).le

/-- `PaperLib.SocialChoice.normalizeSCF` preserves OLC invariance. -/
lemma IsOLCInvariant.normalizeSCF [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC : IsOLCInvariant C) (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) :
    IsOLCInvariant (normalizeSCF C) := by
  intro φ hφ u v
  rw [normalizeSCF_le_iff hC_cont hC_wp, normalizeSCF_le_iff hC_cont hC_wp]
  exact hC φ hφ u v

/-- `PaperLib.SocialChoice.normalizeSCF` preserves CNC invariance. -/
lemma IsCNCInvariant.normalizeSCF [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC : IsCNCInvariant C) (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) :
    IsCNCInvariant (normalizeSCF C) := by
  intro a b ha u v
  rw [normalizeSCF_le_iff hC_cont hC_wp, normalizeSCF_le_iff hC_cont hC_wp]
  exact hC a b ha u v

/-- `PaperLib.SocialChoice.normalizeSCF` preserves CUC invariance. -/
lemma IsCUCInvariant.normalizeSCF [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC : IsCUCInvariant C) (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) :
    IsCUCInvariant (normalizeSCF C) := by
  intro a b ha u v
  rw [normalizeSCF_le_iff hC_cont hC_wp, normalizeSCF_le_iff hC_cont hC_wp]
  exact hC a b ha u v

/-- `PaperLib.SocialChoice.normalizeSCF` preserves CFC invariance. -/
lemma IsCFCInvariant.normalizeSCF [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC : IsCFCInvariant C) (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) :
    IsCFCInvariant (normalizeSCF C) := by
  intro a b ha u v
  rw [normalizeSCF_le_iff hC_cont hC_wp, normalizeSCF_le_iff hC_cont hC_wp]
  exact hC a b ha u v

/-- `PaperLib.SocialChoice.normalizeSCF` preserves permutation invariance. -/
lemma permInvariant_normalizeSCF [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC_cont : Continuous C) (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v)
    (hperm : ∀ (π : Equiv.Perm N) (u : N → ℝ), C (u ∘ π) = C u)
    (π : Equiv.Perm N) (u : N → ℝ) :
    normalizeSCF C (u ∘ π) = normalizeSCF C u := by
  rw [normalizeSCF_eq_iff hC_cont hC_wp]; exact hperm π u

/-- Exact utilitarian representation of `PaperLib.SocialChoice.normalizeSCF C` for continuous
Weak-Pareto CUC-invariant SCFs. -/
theorem normalizeSCF_eq_utilitarian_of_isCUCInvariant [Fintype N] [Nonempty N]
    {C : (N → ℝ) → ℝ} (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) (hC_cuc : IsCUCInvariant C) :
    ∃ c : N → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ normalizeSCF C = utilitarianSCF c := by
  classical
  let W := normalizeSCF C
  have hW_const : ∀ t : ℝ, W (fun _ ↦ t) = t := normalizeSCF_const hC_wp
  have hW_cuc : IsCUCInvariant W := hC_cuc.normalizeSCF hC_cont hC_wp
  have hW_mono : ∀ u v : N → ℝ, (∀ i, u i ≤ v i) → W u ≤ W v :=
    fun u v ↦ normalizeSCF_mono hC_cont hC_wp
  have hW_add : ∀ u b : N → ℝ, W (fun i ↦ u i + b i) = W u + W b := by
    intro u b
    have h2 : W (fun i ↦ u i + b i) = W (fun i ↦ W u + b i) := by
      simpa only [one_mul] using
        (hW_cuc.eq_iff b zero_lt_one u (fun _ ↦ W u)).mp (hW_const (W u)).symm
    have h4 : W (fun i ↦ b i + W u) = W (fun _ ↦ W b + W u) := by
      simpa only [one_mul] using
        (hW_cuc.eq_iff (fun _ ↦ W u) zero_lt_one b (fun _ ↦ W b)).mp (hW_const (W b)).symm
    have hcomm : (fun i ↦ W u + b i) = fun i ↦ b i + W u := funext fun i ↦ add_comm _ _
    rw [h2, hcomm, h4, hW_const, add_comm]
  have hW_pos_smul : ∀ {a : ℝ}, 0 < a → ∀ u : N → ℝ, W (fun i ↦ a * u i) = a * W u := by
    intro a ha u
    have h2 : W (fun i ↦ a * u i) = W (fun _ ↦ a * W u) := by
      simpa only [add_zero] using
        (hW_cuc.eq_iff (fun _ ↦ 0) ha u (fun _ ↦ W u)).mp (hW_const (W u)).symm
    rw [h2, hW_const]
  have hW_smul : ∀ (a : ℝ) (u : N → ℝ), W (fun i ↦ a * u i) = a * W u := by
    intro a u
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have hneg : W u + W (fun i ↦ -u i) = 0 := by
        rw [← hW_add]; simp only [add_neg_cancel]; exact hW_const 0
      have heq : (fun i ↦ a * u i) = fun i ↦ (-a) * (-u i) := funext fun i ↦ by ring
      rw [heq, hW_pos_smul (neg_pos.mpr ha), eq_neg_of_add_eq_zero_right hneg, neg_mul_neg]
    · simp only [zero_mul]; exact hW_const 0
    · exact hW_pos_smul ha u
  have hW_sum : ∀ (s : Finset N) (f : N → N → ℝ),
      W (fun j ↦ ∑ i ∈ s, f i j) = ∑ i ∈ s, W (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact hW_const 0
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [hW_add (f i) (fun j ↦ ∑ k ∈ s, f k j), ih]
  let c : N → ℝ := fun i ↦ W (Pi.single i 1 : N → ℝ)
  have hW_eq : W = utilitarianSCF c := by
    ext u
    have hu_decomp : u = fun j ↦ ∑ i : N, u i * (Pi.single i 1 : N → ℝ) j := by
      ext j
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hu_decomp]
    rw [hW_sum Finset.univ (fun i j ↦ u i * (Pi.single i 1 : N → ℝ) j)]
    simp only [utilitarianSCF]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hW_smul (u i) (Pi.single i 1 : N → ℝ), mul_comm]
  have hc_nonneg : ∀ i, 0 ≤ c i := by
    intro i
    rw [← hW_const 0]
    refine hW_mono 0 (Pi.single i 1 : N → ℝ) fun j ↦ ?_
    rw [Pi.zero_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have hc_sum : ∑ i, c i = 1 := by
    have h1 : W (fun _ ↦ 1) = 1 := hW_const 1
    rwa [hW_eq, utilitarianSCF_const, mul_one] at h1
  exact ⟨c, hc_nonneg, hc_sum, hW_eq⟩

/-- CUC characterization theorem: every continuous, Weak-Pareto, CUC-invariant SCF
$C : (N \to \mathbb{R}) \to \mathbb{R}$ represents the same social ordering as a
nonnegative-weight utilitarian rule $\sum_{i \in N} c_i u_i$ with $\sum_{i \in N} c_i = 1$. -/
theorem exists_weights_utilitarian_of_isCUCInvariant [Fintype N] [Nonempty N]
    {C : (N → ℝ) → ℝ} (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) (hC_cuc : IsCUCInvariant C) :
    ∃ c : N → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧
      ∀ u v : N → ℝ, C u ≤ C v ↔ utilitarianSCF c u ≤ utilitarianSCF c v := by
  obtain ⟨c, hc_nonneg, hc_sum, hW_eq⟩ :=
    normalizeSCF_eq_utilitarian_of_isCUCInvariant hC_cont hC_wp hC_cuc
  exact ⟨c, hc_nonneg, hc_sum, fun u v ↦ by
    rw [← normalizeSCF_le_iff hC_cont hC_wp u v, hW_eq]⟩

/-- Under Strong Pareto, every utilitarian weight $c_i$ is strictly positive. -/
theorem pos_weights_of_strongPareto [Fintype N] {C : (N → ℝ) → ℝ} {c : N → ℝ}
    (hrep : ∀ u v : N → ℝ, C u ≤ C v ↔ utilitarianSCF c u ≤ utilitarianSCF c v)
    (hC_sp : ∀ u v : N → ℝ, (∀ i, u i ≤ v i) → (∃ i, u i < v i) → C u < C v) :
    ∀ i, 0 < c i := by
  classical
  intro i
  have hle : ∀ j, (0 : N → ℝ) j ≤ (Pi.single i 1 : N → ℝ) j := fun j ↦ by
    rw [Pi.zero_apply, Pi.single_apply]; split_ifs <;> norm_num
  have hC_lt : C 0 < C (Pi.single i 1 : N → ℝ) :=
    hC_sp 0 (Pi.single i 1 : N → ℝ) hle ⟨i, by simp⟩
  have hU_lt : utilitarianSCF c 0 < utilitarianSCF c (Pi.single i 1 : N → ℝ) := by
    rw [← not_le, ← hrep]; exact not_le_of_gt hC_lt
  have h0 : utilitarianSCF c 0 = 0 := (utilitarianSCF_const c 0).trans (mul_zero _)
  rwa [h0, utilitarianSCF_single, mul_one] at hU_lt

/-- Under permutation invariance (anonymity), normalized utilitarian weights are uniform:
$c_i = 1 / |N|$ for every $i \in N$. -/
theorem uniform_weights_of_permInvariant [Fintype N] {C : (N → ℝ) → ℝ} {c : N → ℝ}
    (hrep : ∀ u v : N → ℝ, C u ≤ C v ↔ utilitarianSCF c u ≤ utilitarianSCF c v)
    (hsum : ∑ i, c i = 1)
    (hperm : ∀ (π : Equiv.Perm N) (u : N → ℝ), C (u ∘ π) = C u) :
    ∀ i, c i = 1 / Fintype.card N := by
  classical
  have hconst : ∀ i j : N, c i = c j := by
    intro i j
    have hcomp : (Pi.single j 1 : N → ℝ) ∘ Equiv.swap i j = (Pi.single i 1 : N → ℝ) := by
      ext k; simp only [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_right]
    have hC_eq : C (Pi.single i 1 : N → ℝ) = C (Pi.single j 1 : N → ℝ) := by
      rw [← hcomp]; exact hperm (Equiv.swap i j) (Pi.single j 1 : N → ℝ)
    have hU_eq : utilitarianSCF c (Pi.single i 1 : N → ℝ) =
        utilitarianSCF c (Pi.single j 1 : N → ℝ) := by
      simp only [le_antisymm_iff, ← hrep]; exact ⟨hC_eq.le, hC_eq.ge⟩
    simpa only [utilitarianSCF_single, mul_one] using hU_eq
  intro i
  refine eq_one_div_of_mul_eq_one_right ?_
  calc
    (Fintype.card N : ℝ) * c i = ∑ _ : N, c i := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ j : N, c j := Finset.sum_congr rfl fun j _ ↦ hconst i j
    _ = 1 := hsum

/-- Exact CFC representation of `PaperLib.SocialChoice.normalizeSCF C` for continuous Weak-Pareto
CFC-invariant SCFs. -/
theorem normalizeSCF_eq_cfc_of_isCFCInvariant [Fintype N] [Nonempty N]
    {C : (N → ℝ) → ℝ} (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) (hC_cfc : IsCFCInvariant C) :
    Continuous (normalizeSCF C) ∧
      (∀ r : ℝ, 0 < r → ∀ z : N → ℝ,
        normalizeSCF C (fun i ↦ r * z i) = r * normalizeSCF C z) ∧
      normalizeSCF C = cfcSCF (normalizeSCF C) := by
  let g := normalizeSCF C
  have hg_cont : Continuous g := continuous_normalizeSCF hC_cont hC_wp
  have hg_const : ∀ t : ℝ, g (fun _ ↦ t) = t := normalizeSCF_const hC_wp
  have hg_cfc : IsCFCInvariant g := hC_cfc.normalizeSCF hC_cont hC_wp
  have hg_hom : ∀ r : ℝ, 0 < r → ∀ z : N → ℝ, g (fun i ↦ r * z i) = r * g z := by
    intro r hr z
    have h2 : g (fun i ↦ r * z i) = g (fun _ ↦ r * g z) := by
      simpa only [add_zero] using (hg_cfc.eq_iff 0 hr z (fun _ ↦ g z)).mp (hg_const (g z)).symm
    rw [h2, hg_const]
  have hg_shift : ∀ (u : N → ℝ) (b : ℝ), g (fun i ↦ u i + b) = g u + b := by
    intro u b
    have h2 : g (fun i ↦ u i + b) = g (fun _ ↦ g u + b) := by
      simpa only [one_mul] using
        (hg_cfc.eq_iff b zero_lt_one u (fun _ ↦ g u)).mp (hg_const (g u)).symm
    rw [h2, hg_const]
  have hg_eq : g = cfcSCF g := by
    ext u; rw [cfcSCF]
    have hdev : g (fun i ↦ u i - (∑ j, u j) / Fintype.card N) =
        g u - (∑ j, u j) / Fintype.card N := by
      simpa only [sub_eq_add_neg] using hg_shift u (-((∑ j, u j) / Fintype.card N))
    rw [hdev]; ring
  exact ⟨hg_cont, hg_hom, hg_eq⟩

/-- CFC characterization theorem: every continuous, Weak-Pareto, CFC-invariant SCF
$C : (N \to \mathbb{R}) \to \mathbb{R}$ represents the same social ordering as
$\mathrm{cfcSCF}(g, \cdot)$ for a continuous, positively homogeneous function $g$. -/
theorem exists_posHom_cfc_of_isCFCInvariant [Fintype N] [Nonempty N]
    {C : (N → ℝ) → ℝ} (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) (hC_cfc : IsCFCInvariant C) :
    ∃ g : (N → ℝ) → ℝ, Continuous g ∧
      (∀ r : ℝ, 0 < r → ∀ z : N → ℝ, g (fun i ↦ r * z i) = r * g z) ∧
      ∀ u v : N → ℝ, C u ≤ C v ↔ cfcSCF g u ≤ cfcSCF g v := by
  obtain ⟨hg_cont, hg_hom, hg_eq⟩ := normalizeSCF_eq_cfc_of_isCFCInvariant hC_cont hC_wp hC_cfc
  refine ⟨normalizeSCF C, hg_cont, hg_hom, fun u v ↦ ?_⟩
  rw [← normalizeSCF_le_iff hC_cont hC_wp u v]
  nth_rw 1 [hg_eq]
  nth_rw 2 [hg_eq]

/-- Hammond equity: if $u$ and $v$ agree outside $\{i, j\}$ and $v_i < u_i \le u_j < v_j$, then
$C(u) \le C(v)$. -/
def SatisfiesHammondEquity (C : (N → ℝ) → ℝ) : Prop :=
  ∀ (u v : N → ℝ) (i j : N), (∀ k, k ≠ i → k ≠ j → u k = v k) →
    v i < u i → u i ≤ u j → u j < v j → C u ≤ C v

/-- Definitional equality expanding `PaperLib.SocialChoice.SatisfiesHammondEquity`. -/
lemma satisfiesHammondEquity_def (C : (N → ℝ) → ℝ) :
    SatisfiesHammondEquity C =
      (∀ (u v : N → ℝ) (i j : N), (∀ k, k ≠ i → k ≠ j → u k = v k) →
        v i < u i → u i ≤ u j → u j < v j → C u ≤ C v) := by rfl

/-- Characterization of `PaperLib.SocialChoice.SatisfiesHammondEquity`. -/
@[grind =] lemma satisfiesHammondEquity_iff {C : (N → ℝ) → ℝ} :
    SatisfiesHammondEquity C ↔
      ∀ (u v : N → ℝ) (i j : N), (∀ k, k ≠ i → k ≠ j → u k = v k) →
        v i < u i → u i ≤ u j → u j < v j → C u ≤ C v := Iff.rfl

/-- `PaperLib.SocialChoice.normalizeSCF` preserves Hammond equity. -/
lemma SatisfiesHammondEquity.normalizeSCF [Finite N] [Nonempty N] {C : (N → ℝ) → ℝ}
    (hC : SatisfiesHammondEquity C) (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) :
    SatisfiesHammondEquity (normalizeSCF C) := by
  intro u v i j hk hvi huij hujv
  rw [normalizeSCF_le_iff hC_cont hC_wp]; exact hC u v i j hk hvi huij hujv

/-- `PaperLib.SocialChoice.rawlsianSCF` satisfies Hammond equity. -/
theorem satisfiesHammondEquity_rawlsianSCF [Fintype N] [Nonempty N] :
    SatisfiesHammondEquity (rawlsianSCF : (N → ℝ) → ℝ) := by
  intro u v i j hk _ huij hujv
  refine rawlsianSCF_le_iff.mpr fun k ↦ ?_
  rcases eq_or_ne k i with rfl | hki
  · exact (huij.trans hujv.le).trans (le_rawlsianSCF v j)
  · rcases eq_or_ne k j with rfl | hkj
    · exact hujv.le.trans (le_rawlsianSCF v k)
    · rw [hk k hki hkj]; exact le_rawlsianSCF v k

/-- Exact identity `normalizeSCF C = rawlsianSCF` for continuous, Weak-Pareto SCFs satisfying
Hammond equity. -/
theorem normalizeSCF_eq_rawlsian_of_hammondEquity [Fintype N] [Nonempty N]
    {C : (N → ℝ) → ℝ} (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) (hC_he : SatisfiesHammondEquity C) :
    normalizeSCF C = rawlsianSCF := by
  classical
  let W := normalizeSCF C
  have hW_const : ∀ t : ℝ, W (fun _ ↦ t) = t := normalizeSCF_const hC_wp
  have hW_mono : ∀ u v : N → ℝ, (∀ i, u i ≤ v i) → W u ≤ W v :=
    fun u v ↦ normalizeSCF_mono hC_cont hC_wp
  have hW_he : SatisfiesHammondEquity W := hC_he.normalizeSCF hC_cont hC_wp
  ext u
  let M : ℝ := rawlsianSCF u
  have hupper : W u ≤ M := by
    have hle : W u ≤ W (fun _ ↦ M) := hW_mono u (fun _ ↦ M) fun i ↦ le_rawlsianSCF u i
    rwa [hW_const] at hle
  have hlower : ∀ t : ℝ, t < M → t ≤ W u := by
    intro t htM
    obtain ⟨j, hjM⟩ := exists_eq_rawlsianSCF u
    have hjM' : u j = M := hjM.symm
    let δ : ℝ := (M - t) / ((Fintype.card N : ℝ) + 1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr htM) (by positivity)
    let vec : Finset N → ℝ → N → ℝ := fun T y k ↦
      if k = j then y else if k ∈ T then u k else t
    have hstep : ∀ T : Finset N, j ∉ T → (∀ k ∈ T, u k < t) →
        t ≤ W (vec T (t + (T.card : ℝ) * δ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ _
        have hvec0 : vec ∅ (t + ((∅ : Finset N).card : ℝ) * δ) = fun _ ↦ t := by
          ext k; simp only [vec, Finset.card_empty, CharP.cast_eq_zero, zero_mul, add_zero,
            Finset.notMem_empty, ↓reduceIte, ite_self]
        rw [hvec0, hW_const]
      | @insert k₀ T hk₀ ih =>
        intro hj' hT'
        have hk₀j : k₀ ≠ j := fun h ↦ hj' (h ▸ Finset.mem_insert_self k₀ T)
        have hj : j ∉ T := fun h ↦ hj' (Finset.mem_insert_of_mem h)
        have hk₀_lt : u k₀ < t := hT' k₀ (Finset.mem_insert_self k₀ T)
        have hT : ∀ k ∈ T, u k < t := fun k hk ↦ hT' k (Finset.mem_insert_of_mem hk)
        refine (ih hj hT).trans (hW_he _ _ k₀ j ?_ ?_ ?_ ?_)
        · intro m hmk₀ hmj
          simp only [vec, hmj, ↓reduceIte, Finset.mem_insert, hmk₀, false_or]
        · simp only [vec, hk₀j, ↓reduceIte, Finset.mem_insert_self, hk₀, hk₀_lt]
        · simp only [vec, hk₀j, ↓reduceIte, hk₀]
          linarith [mul_nonneg (Nat.cast_nonneg T.card) hδ.le]
        · simp only [vec, ↓reduceIte, Finset.card_insert_of_notMem hk₀, Nat.cast_add, Nat.cast_one]
          linarith
    let T : Finset N := Finset.univ.filter fun k ↦ k ≠ j ∧ u k < t
    have hjT : j ∉ T := fun hj_mem ↦ by
      simp only [T, Finset.mem_filter] at hj_mem; exact hj_mem.2.1 rfl
    have hTu : ∀ k ∈ T, u k < t := fun k hk ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk.2
    refine (hstep T hjT hTu).trans (hW_mono _ u fun k ↦ ?_)
    by_cases hkj : k = j
    · subst hkj; simp only [vec, ↓reduceIte, hjM']
      have hcard : (T.card : ℝ) < (Fintype.card N : ℝ) + 1 := by
        exact_mod_cast Nat.lt_succ_of_le (Finset.card_le_univ T)
      have hmul : (T.card : ℝ) * δ < ((Fintype.card N : ℝ) + 1) * δ :=
        mul_lt_mul_of_pos_right hcard hδ
      have hcancel : ((Fintype.card N : ℝ) + 1) * δ = M - t :=
        mul_div_cancel₀ (M - t) (by positivity)
      linarith
    · simp only [vec, hkj, ↓reduceIte]
      by_cases hkT : k ∈ T
      · simp only [hkT, ↓reduceIte, le_refl]
      · simp only [hkT, ↓reduceIte]
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hkT
        exact hkT hkj
  refine le_antisymm hupper ?_
  by_contra hlt
  have : W u < M := lt_of_not_ge hlt
  have hle : (W u + M) / 2 ≤ W u := hlower ((W u + M) / 2) (by linarith)
  linarith

/-- Characterization of the Rawlsian SCF: any continuous, Weak-Pareto SCF satisfying Hammond
equity induces the exact same social ordering as `PaperLib.SocialChoice.rawlsianSCF`. -/
theorem eq_rawlsian_of_weakPareto_continuous_hammondEquity [Fintype N] [Nonempty N]
    {C : (N → ℝ) → ℝ} (hC_cont : Continuous C)
    (hC_wp : ∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) (hC_he : SatisfiesHammondEquity C) :
    ∀ u v : N → ℝ, C u ≤ C v ↔ rawlsianSCF u ≤ rawlsianSCF v := by
  intro u v
  rw [← normalizeSCF_le_iff hC_cont hC_wp u v,
    normalizeSCF_eq_rawlsian_of_hammondEquity hC_cont hC_wp hC_he]

private lemma fin_two_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Hammond equity separation witness: on `Fin 2`, $C(u) = \min(u_0, u_1)$ is continuous,
permutation-invariant, Weak-Pareto, and OLC-invariant, yet strictly reverses the Rawlsian
ranking on `![1, 2]` vs `![0, 3]`. -/
theorem exists_minimin_olcInvariant_not_rawlsian :
    ∃ C : (Fin 2 → ℝ) → ℝ, Continuous C ∧
      (∀ (π : Equiv.Perm (Fin 2)) (u : Fin 2 → ℝ), C (u ∘ π) = C u) ∧
      (∀ u v : Fin 2 → ℝ, (∀ i, u i < v i) → C u < C v) ∧
      IsOLCInvariant C ∧
      C ![0, 3] < C ![1, 2] ∧ rawlsianSCF ![1, 2] < rawlsianSCF ![0, 3] := by
  let C : (Fin 2 → ℝ) → ℝ := fun u ↦ min (u 0) (u 1)
  refine ⟨C, (continuous_apply (0 : Fin 2)).min (continuous_apply (1 : Fin 2)),
    ?_, fun u v huv ↦ min_lt_min (huv 0) (huv 1), ?_, by norm_num [C], ?_⟩
  · intro π u
    simp only [C, Function.comp_apply]
    have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    rcases fin_two_eq (π 0) with h0 | h0 <;> rcases fin_two_eq (π 1) with h1 | h1
    · exact (h01 (h0.trans h1.symm)).elim
    · rw [h0, h1]
    · rw [h0, h1, min_comm]
    · exact (h01 (h0.trans h1.symm)).elim
  · intro φ hφ u v
    simp only [C, ← hφ.monotone.map_min]; exact hφ.le_iff_le.symm
  · have h12 : rawlsianSCF (![1, 2] : Fin 2 → ℝ) = 2 := le_antisymm
      (rawlsianSCF_le_iff.mpr fun i ↦ by rcases fin_two_eq i with rfl | rfl <;> norm_num)
      (le_rawlsianSCF (![1, 2] : Fin 2 → ℝ) 1)
    have h03 : rawlsianSCF (![0, 3] : Fin 2 → ℝ) = 3 := le_antisymm
      (rawlsianSCF_le_iff.mpr fun i ↦ by rcases fin_two_eq i with rfl | rfl <;> norm_num)
      (le_rawlsianSCF (![0, 3] : Fin 2 → ℝ) 1)
    linarith

/-- Sen's impossibility theorem for cardinal non-comparable utilities: when $2 \le |N|$, there
exists no social cost function $C : (N \to \mathbb{R}) \to \mathbb{R}$ simultaneously satisfying
Weak Pareto, CNC invariance, and permutation invariance. -/
theorem not_exists_permInvariant_cnc_of_two_agents [Fintype N] (hN : 2 ≤ Fintype.card N) :
    ¬ ∃ C : (N → ℝ) → ℝ,
      (∀ u v : N → ℝ, (∀ i, u i < v i) → C u < C v) ∧
      IsCNCInvariant C ∧
      (∀ (π : Equiv.Perm N) (u : N → ℝ), C (u ∘ π) ≤ C u) := by
  classical
  rintro ⟨C, hwp, hcnc, hperm⟩
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le one_lt_two hN)
  have hperm_eq : ∀ (π : Equiv.Perm N) (u : N → ℝ), C (u ∘ π) = C u := by
    intro π u
    refine le_antisymm (hperm π u) ?_
    have hinv : u = (u ∘ π) ∘ (π.symm : Equiv.Perm N) :=
      funext fun k ↦ by simp only [Function.comp_apply, π.apply_symm_apply]
    conv_lhs => rw [hinv]
    exact hperm π.symm (u ∘ π)
  let pv : ℝ → ℝ → N → ℝ := fun x y k ↦ if k = i₀ then x else if k = i₁ then y else 0
  have hswap : ∀ x y : ℝ, C (pv x y) = C (pv y x) := by
    intro x y
    have hcomp : pv x y ∘ Equiv.swap i₀ i₁ = pv y x := by
      ext k; simp only [pv, Function.comp_apply]
      by_cases hk0 : k = i₀
      · subst hk0; simp only [Equiv.swap_apply_left, hne.symm, ↓reduceIte]
      · by_cases hk1 : k = i₁
        · subst hk1; simp only [Equiv.swap_apply_right, hne.symm, ↓reduceIte]
        · simp only [Equiv.swap_apply_of_ne_of_ne hk0 hk1, hk0, ↓reduceIte, hk1]
    rw [← hcomp]; exact (hperm_eq (Equiv.swap i₀ i₁) (pv x y)).symm
  have haff : ∀ (a₀ a₁ : ℝ), 0 < a₀ → 0 < a₁ → ∀ (b₀ b₁ x₁ y₁ x₂ y₂ : ℝ),
      C (pv x₁ y₁) = C (pv x₂ y₂) →
      C (pv (a₀ * x₁ + b₀) (a₁ * y₁ + b₁)) = C (pv (a₀ * x₂ + b₀) (a₁ * y₂ + b₁)) := by
    intro a₀ a₁ ha₀ ha₁ b₀ b₁ x₁ y₁ x₂ y₂ heq
    let a : N → ℝ := fun k ↦ if k = i₀ then a₀ else if k = i₁ then a₁ else 1
    let b : N → ℝ := fun k ↦ if k = i₀ then b₀ else if k = i₁ then b₁ else 0
    have ha : ∀ k, 0 < a k := fun k ↦ by
      dsimp [a]; split_ifs <;> first | exact ha₀ | exact ha₁ | exact zero_lt_one
    have hf : ∀ x y : ℝ, (fun k ↦ a k * pv x y k + b k) = pv (a₀ * x + b₀) (a₁ * y + b₁) :=
      fun x y ↦ funext fun k ↦ by dsimp [a, b, pv]; split_ifs <;> ring
    rw [← hf x₁ y₁, ← hf x₂ y₂]
    exact (hcnc.eq_iff ha (pv x₁ y₁) (pv x₂ y₂)).mp heq
  have e1 : C (pv 1 2) = C (pv 2 1) := hswap 1 2
  have e2 : C (pv 2 2) = C (pv 4 1) := by
    convert haff 2 1 (by norm_num) (by norm_num) 0 0 1 2 2 1 e1 using 2 <;> norm_num
  have e4 : C (pv 2 2) = C (pv 1 4) := e2.trans (hswap 4 1)
  have e5 : C (pv 2 0) = C (pv 1 2) := by
    convert haff 1 1 (by norm_num) (by norm_num) 0 (-2) 2 2 1 4 e4 using 2 <;> norm_num
  have e6 : C (pv 2 0) = C (pv 2 1) := e5.trans e1
  have e7 : C (pv 2 1) = C (pv 2 2) := by
    convert haff 1 1 (by norm_num) (by norm_num) 0 1 2 0 2 1 e6 using 2 <;> norm_num
  have e8 : C (pv 2 0) = C (pv 2 2) := e6.trans e7
  have e9 : C (pv 2 0) = C (pv 2 4) := by
    convert haff 1 2 (by norm_num) (by norm_num) 0 0 2 0 2 2 e8 using 2 <;> norm_num
  have e10 : C (pv 2 2) = C (pv 2 4) := e8.symm.trans e9
  have e11 : C (pv 0 2) = C (pv 2 2) := (hswap 0 2).trans e8
  have e12 : C (pv 2 4) = C (pv 4 4) := by
    convert haff 1 1 (by norm_num) (by norm_num) 2 2 0 2 2 2 e11 using 2 <;> norm_num
  have e13 : C (pv 2 2) = C (pv 4 4) := e10.trans e12
  have e14 : C (pv 1 1) = C (pv 2 2) := by
    convert haff (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      0 0 2 2 4 4 e13 using 2 <;> norm_num
  have e15 : C (pv 0 0) = C (pv 1 1) := by
    convert haff 1 1 (by norm_num) (by norm_num) (-1) (-1) 1 1 2 2 e14 using 2 <;> norm_num
  have e16 : C (pv 0 (-1)) = C (pv 1 0) := by
    convert haff 1 1 (by norm_num) (by norm_num) 0 (-1) 0 0 1 1 e15 using 2 <;> norm_num
  have e18 : C (pv (-1) 0) = C (pv 1 0) := (hswap (-1) 0).trans e16
  have e19 : C (pv 0 0) = C (pv 2 0) := by
    convert haff 1 1 (by norm_num) (by norm_num) 1 0 (-1) 0 1 0 e18 using 2 <;> norm_num
  have e20 : C (pv 0 0) = C (pv 1 0) := by
    convert haff (1 / 2) 1 (by norm_num) (by norm_num) 0 0 0 0 2 0 e19 using 2 <;> norm_num
  let ind : Finset N → N → ℝ := fun T k ↦ if k ∈ T then 1 else 0
  have hind0 : pv 0 0 = ind ∅ :=
    funext fun k ↦ by simp only [pv, ind, Finset.notMem_empty, ↓reduceIte, ite_self]
  have hind_single : ∀ k : N, C (ind ∅) = C (ind {k}) := by
    intro k
    have hcomp : pv 1 0 ∘ Equiv.swap i₀ k = ind {k} := by
      ext m; simp only [pv, ind, Function.comp_apply, Finset.mem_singleton]
      by_cases hm : m = k
      · subst hm; simp only [Equiv.swap_apply_right, ↓reduceIte]
      · have hne' : Equiv.swap i₀ k m ≠ i₀ := fun h ↦ hm <| by
          calc
            m = (Equiv.swap i₀ k).symm (Equiv.swap i₀ k m) :=
              ((Equiv.swap i₀ k).symm_apply_apply m).symm
            _ = Equiv.swap i₀ k i₀ := by rw [Equiv.symm_swap, h]
            _ = k := Equiv.swap_apply_left i₀ k
        simp only [hne', ↓reduceIte, ite_self, hm]
    rw [← hind0, e20, ← hcomp]
    exact (hperm_eq (Equiv.swap i₀ k) (pv 1 0)).symm
  have hind_all : ∀ T : Finset N, C (ind ∅) = C (ind T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert k T hk ih =>
      refine ih.trans ?_
      have h1 : (fun m ↦ (1 : ℝ) * ind ∅ m + ind T m) = ind T :=
        funext fun m ↦ by simp only [ind, Finset.notMem_empty, ↓reduceIte, mul_zero, zero_add]
      have h2 : (fun m ↦ (1 : ℝ) * ind {k} m + ind T m) = ind (insert k T) := by
        ext m; simp only [ind, Finset.mem_singleton, Finset.mem_insert]
        by_cases hmk : m = k
        · subst hmk; simp only [↓reduceIte, mul_one, hk, add_zero, true_or]
        · simp only [hmk, ↓reduceIte, mul_zero, zero_add, false_or]
      rw [← h1, ← h2]
      exact (hcnc.eq_iff (fun _ ↦ zero_lt_one) (ind ∅) (ind {k})).mp (hind_single k)
  have huniv : ind Finset.univ = fun _ ↦ 1 :=
    funext fun k ↦ by simp only [ind, Finset.mem_univ, ↓reduceIte]
  have hzero : ind ∅ = fun _ ↦ 0 :=
    funext fun k ↦ by simp only [ind, Finset.notMem_empty, ↓reduceIte]
  have heq01 : C (fun _ ↦ 0) = C (fun _ ↦ 1) := by rw [← hzero, ← huniv]; exact hind_all Finset.univ
  exact (ne_of_lt (hwp (fun _ ↦ 0) (fun _ ↦ 1) fun _ ↦ zero_lt_one)) heq01

end Characterizations

end PaperLib.SocialChoice
