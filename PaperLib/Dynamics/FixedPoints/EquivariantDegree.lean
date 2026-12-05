module

public import PaperLib.Dynamics.FixedPoints.Defs
public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication
public import PaperLib.Topology.Separation.EquivariantKuratowski
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Equivariant Brouwer Degree Theory, Regular Normal Maps, and Burnside Recurrence

This module develops the axiomatic foundation of the $G$-equivariant Brouwer degree valued in the
Burnside ring $A(G)$ of a finite group $G$: the $H$-fixed submodule `Dynamics.fixedSubmodule`,
admissible $G$-pairs (`Dynamics.IsAdmissibleGPair`) and $G$-homotopies
(`Dynamics.IsAdmissibleGHomotopy`) with boundary approximation stability, normal
(`Dynamics.IsNormalIn`) and regular normal (`Dynamics.IsRegularNormalMap`) $C^1$ equivariant maps,
mark-additive splitting and upward vanishing of `BurnsideRing.ofMarks`, axiomatic $G$-equivariant
degree theories (`Dynamics.EquivariantDegreeTheory`) with suspension, multiplicativity, and
uniqueness via Burnside recurrence, and concrete realizations via `Dynamics.invariantZeroDegree` and
$G = \mathbb{Z}^\times$ on $\mathbb{R}$.

## Main declarations

- `Dynamics.fixedSubmodule`: the $H$-fixed submodule $V^H \le V$ of a linear $G$-representation.
- `Dynamics.IsAdmissibleGPair`, `Dynamics.IsAdmissibleGHomotopy`,
  `Dynamics.isAdmissibleGHomotopy_linear_of_norm_sub_lt`,
  `Dynamics.isAdmissibleGPair_of_norm_sub_lt`: admissible $G$-pairs, admissible $G$-homotopies,
  and stability under equivariant boundary approximations.
- `Dynamics.IsNormalIn`, `Dynamics.IsRegularNormalMap`, `Dynamics.isRegularNormalMap_id_ball`:
  normality in $(V^H)^\perp$ near zeros and regular normal $C^1$ equivariant maps.
- `BurnsideRing.ofMarks_add_mark`, `BurnsideRing.ofMarks_add_of_mark_eq`,
  `BurnsideRing.ofMarks_sum_of_mark_eq`, `BurnsideRing.coeff_eq_zero_of_recurrence_of_forall_ge`:
  mark-shift additivity and upward vanishing of the Burnside downward recurrence operator.
- `Dynamics.EquivariantDegreeTheory`, `Dynamics.SatisfiesSuspension`,
  `Dynamics.SatisfiesMultiplicativity`, `Dynamics.invariantZeroSet`,
  `Dynamics.invariantZeroDegree`, `Dynamics.equivariantDegree_unique_of_recurrence`,
  `Dynamics.invariantZeroEquivariantDegreeTheory`, `Dynamics.unitsIntRealEquivariantDegreeTheory`:
  axiomatic $G$-equivariant degree theories valued in $A(G)$, mark criteria, uniqueness via
  Burnside recurrence, and concrete realizations.
-/
@[expose] public section
namespace MulAction
/-- Pointwise sum of two $G$-equivariant maps into a distributive $G$-module is $G$-equivariant. -/
theorem IsEquivariant.add {G X V : Type*} [SMul G X] [AddZeroClass V] [DistribSMul G V]
    {f₁ f₂ : X → V} (hf₁ : IsEquivariant G f₁) (hf₂ : IsEquivariant G f₂) :
    IsEquivariant G (fun x ↦ f₁ x + f₂ x) := by
  rw [isEquivariant_iff] at hf₁ hf₂ ⊢
  exact fun g x ↦ by rw [hf₁ g x, hf₂ g x, smul_add]

/-- Pointwise negation of a $G$-equivariant map into an additive group with distributive $G$-action
is $G$-equivariant. -/
theorem IsEquivariant.neg {G X V : Type*} [Monoid G] [SMul G X] [AddGroup V] [DistribMulAction G V]
    {f : X → V} (hf : IsEquivariant G f) : IsEquivariant G (fun x ↦ -f x) := by
  rw [isEquivariant_iff] at hf ⊢
  exact fun g x ↦ by rw [hf g x, smul_neg]

/-- Pointwise difference of two $G$-equivariant maps into an additive group with distributive
$G$-action is $G$-equivariant. -/
theorem IsEquivariant.sub {G X V : Type*} [Monoid G] [SMul G X] [AddGroup V] [DistribMulAction G V]
    {f₁ f₂ : X → V} (hf₁ : IsEquivariant G f₁) (hf₂ : IsEquivariant G f₂) :
    IsEquivariant G (fun x ↦ f₁ x - f₂ x) := by
  rw [isEquivariant_iff] at hf₁ hf₂ ⊢
  exact fun g x ↦ by rw [hf₁ g x, hf₂ g x, smul_sub]

/-- Scalar multiple of a $G$-equivariant map by $c \in R$ commuting with the $G$-action is
$G$-equivariant. -/
theorem IsEquivariant.smul {G R X V : Type*} [SMul G X] [SMul G V] [SMul R V]
    [SMulCommClass G R V] {f : X → V} (hf : IsEquivariant G f) (c : R) :
    IsEquivariant G (fun x ↦ c • f x) := by
  rw [isEquivariant_iff] at hf ⊢
  exact fun g x ↦ by rw [hf g x, smul_comm g c (f x)]
end MulAction
namespace BurnsideRing
section RecurrenceHelpers
variable {G : Type*} [Group G] [Finite G]
private lemma toFinset_lt_eq_filter [DecidableLT (OrbitType G)] (oL : OrbitType G) :
    {oK : OrbitType G | oL < oK}.toFinite.toFinset = Finset.univ.filter (oL < ·) := by
  ext oK; simp

private lemma orbitType_downward_ind {P : OrbitType G → Prop}
    (h : ∀ o : OrbitType G, (∀ oK : OrbitType G, o < oK → P oK) → P o) (oL : OrbitType G) :
    P oL := by
  suffices ∀ n : ℕ, ∀ o : OrbitType G, Nat.card G - o.card = n → P o from
    this (Nat.card G - oL.card) oL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro o hn
    refine h o fun oK hoK ↦ ?_
    have := OrbitType.card_lt_of_lt hoK; have := OrbitType.card_le_card_group oK
    exact ih (Nat.card G - oK.card) (by omega) oK rfl

/-- Decidable-free form of the Burnside downward recurrence formula expressing `a.coeff oL` in terms
of `BurnsideRing.mark oL a` and `a.coeff oK` for `oL < oK`. -/
theorem coeff_eq_mark_sub_sum_toFinite (a : BurnsideRing G) (oL : OrbitType G) : a.coeff oL =
      (mark oL a - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        a.coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ) := by
  classical rw [toFinset_lt_eq_filter, coeff_eq_mark_sub_sum_div_weylCard]

/-- Decidable-free form of the downward recurrence formula for `(BurnsideRing.ofMarks m).coeff oL`.
-/
theorem coeff_ofMarks_recurrence_toFinite (m : OrbitType G → ℤ) (oL : OrbitType G) :
    (ofMarks m).coeff oL =
      (m oL - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (ofMarks m).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ) := by
  classical rw [toFinset_lt_eq_filter, coeff_ofMarks_recurrence]

/-- Adding the mark function `BurnsideRing.mark` evaluated at any Burnside ring element
$a \in A(G)$ to any mark table $m : \Phi(G) \to \mathbb{Z}$ shifts `BurnsideRing.ofMarks` by $a$. -/
theorem ofMarks_add_mark (m : OrbitType G → ℤ) (a : BurnsideRing G) :
    ofMarks (fun oL ↦ m oL + mark oL a) = ofMarks m + a := by
  classical
  refine ext_coeff (orbitType_downward_ind fun o ih ↦ ?_)
  have hsum :
      ∑ oK ∈ Finset.univ.filter (o < ·),
        (ofMarks (fun o' ↦ m o' + mark o' a)).coeff oK *
          (OrbitType.subconjugateCount o oK : ℤ) * (oK.weylCard : ℤ) =
      (∑ oK ∈ Finset.univ.filter (o < ·),
        (ofMarks m).coeff oK * (OrbitType.subconjugateCount o oK : ℤ) * (oK.weylCard : ℤ)) +
      (∑ oK ∈ Finset.univ.filter (o < ·),
        a.coeff oK * (OrbitType.subconjugateCount o oK : ℤ) * (oK.weylCard : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun oK hoK ↦ ?_
    rw [ih oK (Finset.mem_filter.mp hoK).2, coeff_add]; ring
  have hnum :
      m o + mark o a -
        ∑ oK ∈ Finset.univ.filter (o < ·),
          (ofMarks (fun o' ↦ m o' + mark o' a)).coeff oK *
            (OrbitType.subconjugateCount o oK : ℤ) * (oK.weylCard : ℤ) =
      (m o - ∑ oK ∈ Finset.univ.filter (o < ·),
        (ofMarks m).coeff oK * (OrbitType.subconjugateCount o oK : ℤ) * (oK.weylCard : ℤ)) +
        a.coeff o * (o.weylCard : ℤ) := by
    rw [hsum, mark_eq_coeff_mul_weylCard_add_sum a o]; ring
  have hw : (o.weylCard : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt o.weylCard_pos)
  rw [coeff_ofMarks_recurrence, hnum, Int.add_mul_ediv_right _ _ hw,
    ← coeff_ofMarks_recurrence, coeff_add]

/-- If $m_2 : \Phi(G) \to \mathbb{Z}$ satisfies $\mathrm{mark}(\mathrm{ofMarks}(m_2)) = m_2$, then
`BurnsideRing.ofMarks` is additive on $m_1 + m_2$ for any $m_1 : \Phi(G) \to \mathbb{Z}$. -/
theorem ofMarks_add_of_mark_eq {m₁ m₂ : OrbitType G → ℤ}
    (hm₂ : ∀ oL, mark oL (ofMarks m₂) = m₂ oL) :
    ofMarks (fun oL ↦ m₁ oL + m₂ oL) = ofMarks m₁ + ofMarks m₂ := by
  have heq : (fun oL ↦ m₁ oL + m₂ oL) = fun oL ↦ m₁ oL + mark oL (ofMarks m₂) := by
    ext oL; rw [hm₂ oL]
  rw [heq, ofMarks_add_mark]

/-- If $m_2 : \Phi(G) \to \mathbb{Z}$ satisfies `BurnsideRing.IsMarkFunction`, then
`BurnsideRing.ofMarks` is additive on $m_1 + m_2$ for any $m_1 : \Phi(G) \to \mathbb{Z}$. -/
theorem ofMarks_add_of_isMarkFunction (m₁ m₂ : OrbitType G → ℤ) [IsMarkFunction m₂] :
    ofMarks (fun oL ↦ m₁ oL + m₂ oL) = ofMarks m₁ + ofMarks m₂ :=
  ofMarks_add_of_mark_eq mark_ofMarks

/-- Reconstructing from the constant zero mark function gives $0 \in A(G)$. -/
@[simp] theorem ofMarks_const_zero :
    ofMarks (fun _ : OrbitType G ↦ (0 : ℤ)) = 0 := by
  simpa using ofMarks_mark (0 : BurnsideRing G)

/-- Reconstructing from the constant one mark function gives $1 \in A(G)$. -/
@[simp] theorem ofMarks_const_one :
    ofMarks (fun _ : OrbitType G ↦ (1 : ℤ)) = 1 := by
  simpa using ofMarks_mark (1 : BurnsideRing G)

/-- Finite-sum additivity of `BurnsideRing.ofMarks` when each summand mark table $m_i$ ($i \in s$)
satisfies $\mathrm{mark}(\mathrm{ofMarks}(m_i)) = m_i$. -/
theorem ofMarks_sum_of_mark_eq {ι : Type*} (s : Finset ι) (m : ι → OrbitType G → ℤ)
    (hm : ∀ i ∈ s, ∀ oL, mark oL (ofMarks (m i)) = m i oL) :
    ofMarks (fun oL ↦ ∑ i ∈ s, m i oL) = ∑ i ∈ s, ofMarks (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun oL ↦ ∑ i ∈ insert a s, m i oL) = fun oL ↦ (∑ i ∈ s, m i oL) + m a oL := by
      ext oL; rw [Finset.sum_insert ha, add_comm]
    rw [hsum, ofMarks_add_of_mark_eq (hm a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha, add_comm]

/-- Downward recurrence vanishing above $o_0$: if $a \in A(G)$ satisfies the Burnside recurrence
with respect to $m$ and $m(o) = 0$ for all $o \ge o_0$, then $\mathrm{coeff}^{o_K}(a) = 0$ for all
$o_K \ge o_0$. -/
theorem coeff_eq_zero_of_recurrence_of_forall_ge
    {a : BurnsideRing G} {m : OrbitType G → ℤ} {o₀ oK : OrbitType G}
    (hrec : ∀ oL : OrbitType G, a.coeff oL =
      (m oL - ∑ oM ∈ {oM : OrbitType G | oL < oM}.toFinite.toFinset,
        a.coeff oM * (OrbitType.subconjugateCount oL oM : ℤ) * (oM.weylCard : ℤ)) /
      (oL.weylCard : ℤ))
    (hm : ∀ o : OrbitType G, o₀ ≤ o → m o = 0) (hle : o₀ ≤ oK) : a.coeff oK = 0 := by
  refine orbitType_downward_ind (P := fun o ↦ o₀ ≤ o → a.coeff o = 0)
    (fun o ih hle_o ↦ ?_) oK hle
  rw [hrec o, hm o hle_o]
  have hsum0 : (∑ oM ∈ {oM : OrbitType G | o < oM}.toFinite.toFinset,
      a.coeff oM * (OrbitType.subconjugateCount o oM : ℤ) * (oM.weylCard : ℤ)) = 0 :=
    Finset.sum_eq_zero fun oM hoM ↦ by
      have hoM' : o < oM := (Set.Finite.mem_toFinset _).mp hoM
      rw [ih oM hoM' (hle_o.trans hoM'.le), zero_mul, zero_mul]
  rw [hsum0, sub_zero, Int.zero_ediv]
end RecurrenceHelpers
end BurnsideRing
namespace Dynamics
section FixedSubmodule
variable (R : Type*) {G : Type*} [Semiring R] [Group G]
/-- The $H$-fixed $R$-submodule $V^H = \{v \in V \mid \forall g \in H,\, g \cdot v = v\}$ of an
$R$-module $V$ equipped with an $R$-linear action of a group $G$ and subgroup $H \le G$. -/
def fixedSubmodule (H : Subgroup G) (V : Type*) [AddCommMonoid V] [Module R V]
    [DistribMulAction G V] [SMulCommClass G R V] : Submodule R V where
  carrier := MulAction.fixedPointsSet H V
  add_mem' ha hb := by
    rw [MulAction.mem_fixedPointsSet_iff] at ha hb ⊢
    exact fun g hg ↦ by rw [smul_add, ha g hg, hb g hg]
  zero_mem' := MulAction.mem_fixedPointsSet_iff.mpr fun g _ ↦ smul_zero g
  smul_mem' r _ hx := by
    rw [MulAction.mem_fixedPointsSet_iff] at hx ⊢
    exact fun g hg ↦ by rw [smul_comm, hx g hg]

/-- Coercion of `Dynamics.fixedSubmodule` to `Set V` equals `MulAction.fixedPointsSet H V`. -/
@[simp] theorem coe_fixedSubmodule (H : Subgroup G) (V : Type*) [AddCommMonoid V] [Module R V]
    [DistribMulAction G V] [SMulCommClass G R V] :
    (fixedSubmodule R H V : Set V) = MulAction.fixedPointsSet H V := rfl

variable {R} in
/-- Membership characterization for `Dynamics.fixedSubmodule`. -/
@[simp, grind =]
theorem mem_fixedSubmodule_iff {H : Subgroup G} {V : Type*} [AddCommMonoid V] [Module R V]
    [DistribMulAction G V] [SMulCommClass G R V] {v : V} :
    v ∈ fixedSubmodule R H V ↔ ∀ g ∈ H, g • v = v := MulAction.mem_fixedPointsSet_iff

/-- The fixed submodule of the trivial subgroup `⊥` is the whole module `⊤`. -/
@[simp] theorem fixedSubmodule_bot (V : Type*) [AddCommMonoid V] [Module R V]
    [DistribMulAction G V] [SMulCommClass G R V] :
    fixedSubmodule R (⊥ : Subgroup G) V = ⊤ := by ext v; simp

variable {R} in
/-- Every $G$-equivariant map $f : V \to W$ maps $V^H$ into $W^H$ for every subgroup $H \le G$. -/
theorem _root_.MulAction.IsEquivariant.mapsTo_fixedSubmodule {V W : Type*}
    [AddCommMonoid V] [Module R V] [DistribMulAction G V] [SMulCommClass G R V]
    [AddCommMonoid W] [Module R W] [DistribMulAction G W] [SMulCommClass G R W]
    {f : V → W} (hf : MulAction.IsEquivariant G f) (H : Subgroup G)
    {v : V} (hv : v ∈ fixedSubmodule R H V) : f v ∈ fixedSubmodule R H W := by
  rw [mem_fixedSubmodule_iff] at hv ⊢
  exact fun g hg ↦ by rw [← MulAction.isEquivariant_iff.mp hf g v, hv g hg]
end FixedSubmodule
section AdmissibleGPairsDefs
/-- An admissible $G$-pair $(f, \Omega)$ in a pseudometric $G$-space $V$ with zero consists of an
open bounded $G$-invariant subset $\Omega \subseteq V$ and a $G$-equivariant map $f : V \to V$ that
is continuous on $\overline{\Omega}$ and has no zeros on $\partial \Omega$. -/
def IsAdmissibleGPair (G : Type*) [Group G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (f : V → V) (Ω : Set V) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ PaperLib.MulAction.IsInvariantSet G Ω ∧
    MulAction.IsEquivariant G f ∧ ContinuousOn f (closure Ω) ∧ ∀ x ∈ frontier Ω, f x ≠ 0

/-- Definitional equality for `Dynamics.IsAdmissibleGPair`. -/
theorem isAdmissibleGPair_def (G : Type*) [Group G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (f : V → V) (Ω : Set V) :
    IsAdmissibleGPair G f Ω = (IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      PaperLib.MulAction.IsInvariantSet G Ω ∧ MulAction.IsEquivariant G f ∧
      ContinuousOn f (closure Ω) ∧ ∀ x ∈ frontier Ω, f x ≠ 0) := rfl

/-- Characterization of `Dynamics.IsAdmissibleGPair`. -/
@[simp, grind =]
theorem isAdmissibleGPair_iff {G V : Type*} [Group G] [PseudoMetricSpace V] [Zero V]
    [MulAction G V] (f : V → V) (Ω : Set V) :
    IsAdmissibleGPair G f Ω ↔ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      PaperLib.MulAction.IsInvariantSet G Ω ∧ MulAction.IsEquivariant G f ∧
      ContinuousOn f (closure Ω) ∧ ∀ x ∈ frontier Ω, f x ≠ 0 :=
  Iff.rfl

/-- An admissible $G$-homotopy $h : \mathbb{R} \to V \to V$ on $\Omega \subseteq V$ is a
one-parameter family such that $(h(t, \cdot), \Omega)$ is an admissible $G$-pair for every
$t \in [0, 1]$ and $(t, x) \mapsto h(t, x)$ is jointly continuous on
$[0, 1] \times \overline{\Omega}$. -/
def IsAdmissibleGHomotopy (G : Type*) [Group G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (h : ℝ → V → V) (Ω : Set V) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, IsAdmissibleGPair G (h t) Ω) ∧
    ContinuousOn (Function.uncurry h) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω)

/-- Definitional equality for `Dynamics.IsAdmissibleGHomotopy`. -/
theorem isAdmissibleGHomotopy_def (G : Type*) [Group G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (h : ℝ → V → V) (Ω : Set V) :
    IsAdmissibleGHomotopy G h Ω = ((∀ t ∈ Set.Icc (0 : ℝ) 1, IsAdmissibleGPair G (h t) Ω) ∧
      ContinuousOn (Function.uncurry h) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω)) := rfl

/-- Characterization of `Dynamics.IsAdmissibleGHomotopy`. -/
@[simp, grind =]
theorem isAdmissibleGHomotopy_iff {G V : Type*} [Group G] [PseudoMetricSpace V] [Zero V]
    [MulAction G V] (h : ℝ → V → V) (Ω : Set V) :
    IsAdmissibleGHomotopy G h Ω ↔ (∀ t ∈ Set.Icc (0 : ℝ) 1, IsAdmissibleGPair G (h t) Ω) ∧
      ContinuousOn (Function.uncurry h) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) := Iff.rfl
end AdmissibleGPairsDefs
section AdmissibleGPairsPseudoMetric
variable {G V : Type*} [Group G] [PseudoMetricSpace V] [Zero V] [MulAction G V]
/-- The domain $\Omega$ of an admissible $G$-pair is open. -/
theorem IsAdmissibleGPair.isOpen {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    IsOpen Ω := hf.1

/-- The domain $\Omega$ of an admissible $G$-pair is bounded. -/
theorem IsAdmissibleGPair.isBounded {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    Bornology.IsBounded Ω := hf.2.1

/-- The domain $\Omega$ of an admissible $G$-pair is $G$-invariant. -/
theorem IsAdmissibleGPair.isInvariant {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    PaperLib.MulAction.IsInvariantSet G Ω := hf.2.2.1

/-- The map $f$ of an admissible $G$-pair is $G$-equivariant. -/
theorem IsAdmissibleGPair.isEquivariant {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    MulAction.IsEquivariant G f := hf.2.2.2.1

/-- The map $f$ of an admissible $G$-pair is continuous on $\overline{\Omega}$. -/
theorem IsAdmissibleGPair.continuousOn {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    ContinuousOn f (closure Ω) := hf.2.2.2.2.1

/-- The map $f$ of an admissible $G$-pair has no zeros on $\partial \Omega$. -/
theorem IsAdmissibleGPair.ne_zero_on_frontier {f : V → V} {Ω : Set V}
    (hf : IsAdmissibleGPair G f Ω) : ∀ x ∈ frontier Ω, f x ≠ 0 := hf.2.2.2.2.2

/-- Zero does not belong to the image of $\partial \Omega$ under an admissible $G$-pair map. -/
theorem IsAdmissibleGPair.notMem_image_frontier {f : V → V} {Ω : Set V}
    (hf : IsAdmissibleGPair G f Ω) : (0 : V) ∉ f '' frontier Ω := by
  rintro ⟨x, hx, hfx⟩; exact hf.ne_zero_on_frontier x hx hfx

/-- For any $G$-equivariant map $f : V \to V$, $(f, \emptyset)$ is an admissible $G$-pair. -/
theorem isAdmissibleGPair_empty {f : V → V} (hf : MulAction.IsEquivariant G f) :
    IsAdmissibleGPair G f ∅ :=
  ⟨isOpen_empty, Bornology.isBounded_empty, PaperLib.MulAction.isInvariantSet_empty, hf,
    by simp, by simp⟩

/-- Restricting an admissible $G$-pair $(f, \Omega)$ to an open $G$-invariant subset
$\Omega_0 \subseteq \Omega$ containing all zeros of $f$ in $\Omega$ yields an admissible
$G$-pair. -/
theorem IsAdmissibleGPair.of_subset_zeros {f : V → V} {Ω Ω₀ : Set V} (hf : IsAdmissibleGPair G f Ω)
    (hopen : IsOpen Ω₀) (hinv : PaperLib.MulAction.IsInvariantSet G Ω₀) (hsub : Ω₀ ⊆ Ω)
    (hzeros : ∀ x ∈ Ω, f x = 0 → x ∈ Ω₀) : IsAdmissibleGPair G f Ω₀ := by
  refine ⟨hopen, hf.isBounded.subset hsub, hinv, hf.isEquivariant,
    hf.continuousOn.mono (closure_mono hsub), fun x hx hfx ↦ ?_⟩
  have hx_cl : x ∈ closure Ω := closure_mono hsub hx.1
  have hx_not_Ω₀ : x ∉ Ω₀ := hopen.interior_eq ▸ hx.2
  by_cases hxΩ : x ∈ Ω
  · exact hx_not_Ω₀ (hzeros x hxΩ hfx)
  · exact hf.ne_zero_on_frontier x ⟨hx_cl, hf.isOpen.interior_eq.symm ▸ hxΩ⟩ hfx

/-- Every slice $t \in [0, 1]$ of an admissible $G$-homotopy is an admissible $G$-pair. -/
theorem IsAdmissibleGHomotopy.admissible_at {h : ℝ → V → V} {Ω : Set V}
    (hhom : IsAdmissibleGHomotopy G h Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsAdmissibleGPair G (h t) Ω := hhom.1 t ht

/-- An admissible $G$-homotopy is jointly continuous on $[0, 1] \times \overline{\Omega}$. -/
theorem IsAdmissibleGHomotopy.continuousOn_uncurry {h : ℝ → V → V} {Ω : Set V}
    (hhom : IsAdmissibleGHomotopy G h Ω) :
    ContinuousOn (Function.uncurry h) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) := hhom.2

/-- Any admissible $G$-pair defines a constant admissible $G$-homotopy. -/
theorem IsAdmissibleGPair.const_homotopy {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) :
    IsAdmissibleGHomotopy G (fun _ ↦ f) Ω :=
  ⟨fun _ _ ↦ hf, hf.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2⟩
end AdmissibleGPairsPseudoMetric
section AdmissibleGPairsNormed
variable {G : Type*} [Group G]
private lemma isInvariantSet_ball_zero {W : Type*} [SeminormedAddCommGroup W] [MulAction G W]
    (hiso : ∀ (g : G) (w : W), ‖g • w‖ = ‖w‖) (r : ℝ) :
    PaperLib.MulAction.IsInvariantSet G (Metric.ball (0 : W) r) := by
  rw [PaperLib.MulAction.isInvariantSet_iff]
  intro g w hw; simp only [Metric.mem_ball, dist_zero_right] at hw ⊢; rwa [hiso]

/-- On a normed additive commutative group $V$ with a $G$-action, $(f, \Omega)$ is an admissible
$G$-pair if and only if $(f, \Omega)$ is a classical admissible pair, $\Omega$ is $G$-invariant,
and $f$ is $G$-equivariant. -/
theorem isAdmissibleGPair_iff_isAdmissiblePair_and {V : Type*} [NormedAddCommGroup V]
    [MulAction G V] (f : V → V) (Ω : Set V) :
    IsAdmissibleGPair G f Ω ↔
      IsAdmissiblePair f Ω ∧ PaperLib.MulAction.IsInvariantSet G Ω ∧
        MulAction.IsEquivariant G f := by
  rw [isAdmissibleGPair_iff, isAdmissiblePair_iff_forall_frontier]; tauto

/-- Every admissible $G$-pair on a normed additive commutative group $V$ is a classical admissible
pair. -/
theorem IsAdmissibleGPair.isAdmissiblePair {V : Type*} [NormedAddCommGroup V] [MulAction G V]
    {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) : IsAdmissiblePair f Ω :=
  (isAdmissiblePair_iff f Ω).mpr
    ⟨hf.isOpen, hf.isBounded, hf.continuousOn, hf.notMem_image_frontier⟩

/-- On a normed additive commutative group $V$ where $G$ acts by norm isometries, the identity map
on any open ball $B_r(0)$ of radius $r > 0$ forms an admissible $G$-pair. -/
theorem isAdmissibleGPair_id_ball {V : Type*} [NormedAddCommGroup V] [MulAction G V]
    (hiso : ∀ (g : G) (x : V), ‖g • x‖ = ‖x‖) {r : ℝ} (hr : 0 < r) :
    IsAdmissibleGPair G id (Metric.ball (0 : V) r) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, isInvariantSet_ball_zero hiso r,
    MulAction.IsEquivariant.id G V, continuous_id.continuousOn, fun x hx h0 ↦ ?_⟩
  rw [id_eq] at h0
  exact hx.2 (interior_maximal Set.Subset.rfl Metric.isOpen_ball (h0 ▸ Metric.mem_ball_self hr))

/-- On any nontrivial real normed space $V$ with a $G$-action, the constant zero map on $B_1(0)$ is
not an admissible $G$-pair. -/
theorem not_isAdmissibleGPair_const_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] [MulAction G V] :
    ¬ IsAdmissibleGPair G (fun _ : V ↦ (0 : V)) (Metric.ball (0 : V) 1) :=
  fun h ↦ not_isAdmissibleTriple_const_ball (0 : V) h.isAdmissiblePair.isAdmissibleTriple

/-- Every admissible $G$-homotopy on a normed additive commutative group $V$ is a classical
admissible homotopy at target $0$. -/
theorem IsAdmissibleGHomotopy.isAdmissibleHomotopy {V : Type*} [NormedAddCommGroup V]
    [MulAction G V] {h : ℝ → V → V} {Ω : Set V} (hhom : IsAdmissibleGHomotopy G h Ω) :
    IsAdmissibleHomotopy h Ω (fun _ ↦ 0) := by
  have h0 := hhom.admissible_at (Set.left_mem_Icc.mpr zero_le_one)
  exact (isAdmissibleHomotopy_iff h Ω _).mpr ⟨h0.isOpen, h0.isBounded, hhom.continuousOn_uncurry,
    continuousOn_const, fun _ ht ↦ (hhom.admissible_at ht).notMem_image_frontier⟩

/-- If $(f, \Omega)$ is an admissible $G$-pair on a real normed $G$-representation $V$ and
$f_0 : V \to V$ is $G$-equivariant, continuous on $\overline{\Omega}$, and satisfies
$\|f(x) - f_0(x)\| < \|f(x)\|$ on $\partial \Omega$, then $h(t, x) = (1 - t) f(x) + t f_0(x)$ is an
admissible $G$-homotopy on $\Omega$. -/
theorem isAdmissibleGHomotopy_linear_of_norm_sub_lt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    {f f₀ : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω)
    (hf₀_eq : MulAction.IsEquivariant G f₀) (hf₀_cont : ContinuousOn f₀ (closure Ω))
    (happrox : ∀ x ∈ frontier Ω, ‖f x - f₀ x‖ < ‖f x‖) :
    IsAdmissibleGHomotopy G (fun t x ↦ (1 - t) • f x + t • f₀ x) Ω := by
  refine ⟨fun t ht ↦ ⟨hf.isOpen, hf.isBounded, hf.isInvariant,
    (hf.isEquivariant.smul (1 - t)).add (hf₀_eq.smul t),
    (continuousOn_const.smul hf.continuousOn).add (continuousOn_const.smul hf₀_cont),
    fun x hx hzero ↦ ?_⟩, ?_⟩
  · have hlt : ‖f x - f₀ x‖ < ‖f x‖ := happrox x hx
    have heq : f x = t • (f x - f₀ x) := by
      calc f x = ((1 - t) • f x + t • f₀ x) + t • (f x - f₀ x) := by module
        _ = t • (f x - f₀ x) := by dsimp only at hzero; rw [hzero, zero_add]
    have hnorm : ‖f x‖ = t * ‖f x - f₀ x‖ := by
      conv_lhs => rw [heq]
      rw [norm_smul, Real.norm_of_nonneg ht.1]
    linarith [mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (f x - f₀ x))]
  · have h1 : ContinuousOn (fun p : ℝ × V ↦ (1 - p.1 : ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      continuousOn_const.sub continuousOn_fst
    have h2 : ContinuousOn (fun p : ℝ × V ↦ f p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      hf.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
    have h3 : ContinuousOn (fun p : ℝ × V ↦ f₀ p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      hf₀_cont.comp continuousOn_snd fun _ hp ↦ hp.2
    exact (h1.smul h2).add (continuousOn_fst.smul h3)

/-- Under the boundary approximation condition $\|f(x) - f_0(x)\| < \|f(x)\|$ on $\partial \Omega$,
$(f_0, \Omega)$ is an admissible $G$-pair. -/
theorem isAdmissibleGPair_of_norm_sub_lt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    {f f₀ : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω)
    (hf₀_eq : MulAction.IsEquivariant G f₀) (hf₀_cont : ContinuousOn f₀ (closure Ω))
    (happrox : ∀ x ∈ frontier Ω, ‖f x - f₀ x‖ < ‖f x‖) : IsAdmissibleGPair G f₀ Ω := by
  simpa using (isAdmissibleGHomotopy_linear_of_norm_sub_lt hf hf₀_eq hf₀_cont happrox).admissible_at
    (t := 1) ⟨zero_le_one, le_rfl⟩

/-- On any nontrivial real normed space $V$ with a $G$-action, the constant zero homotopy on
$B_1(0)$ is not an admissible $G$-homotopy. -/
theorem not_isAdmissibleGHomotopy_const_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] [MulAction G V] :
    ¬ IsAdmissibleGHomotopy G (fun (_ : ℝ) (_ : V) ↦ (0 : V)) (Metric.ball (0 : V) 1) :=
  fun h ↦ not_isAdmissibleGPair_const_ball (h.admissible_at (Set.left_mem_Icc.mpr zero_le_one))
end AdmissibleGPairsNormed
section RegularNormalDefs
/-- A map $f : V \to V$ on a real inner product $G$-representation $V$ is normal in
$\Omega \subseteq V$ if for every $H \le G$ and zero $x \in f^{-1}(0) \cap V_H \cap \Omega$, there
exists $\delta > 0$ such that $f(x + w) = w$ for all $w \in (V^H)^\perp$ with $\|w\| < \delta$.
-/
def IsNormalIn (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (f : V → V) (Ω : Set V) : Prop :=
  ∀ (H : Subgroup G) (x : V), f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
    ∃ δ > 0, ∀ w ∈ (fixedSubmodule ℝ H V)ᗮ, ‖w‖ < δ → f (x + w) = w

/-- Definitional equality for `Dynamics.IsNormalIn`. -/
theorem isNormalIn_def (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] (f : V → V) (Ω : Set V) :
    IsNormalIn G f Ω = ∀ (H : Subgroup G) (x : V),
      f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
        ∃ δ > 0, ∀ w ∈ (fixedSubmodule ℝ H V)ᗮ, ‖w‖ < δ → f (x + w) = w := rfl

/-- Characterization of `Dynamics.IsNormalIn`. -/
@[simp, grind =] theorem isNormalIn_iff {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] {f : V → V} {Ω : Set V} :
    IsNormalIn G f Ω ↔ ∀ (H : Subgroup G) (x : V),
      f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
        ∃ δ > 0, ∀ w ∈ (fixedSubmodule ℝ H V)ᗮ, ‖w‖ < δ → f (x + w) = w := Iff.rfl

/-- An admissible $G$-pair $(f, \Omega)$ is a regular normal map in $\Omega$ if $f$ is of class
$C^1$ on $\Omega$, normal in $\Omega$, and for every subgroup $H \le G$ and zero
$x \in f^{-1}(0) \cap V_H \cap \Omega$, $Df(x)$ maps $V^H$ surjectively onto $V^H$. -/
def IsRegularNormalMap (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (f : V → V) (Ω : Set V) : Prop :=
  IsAdmissibleGPair G f Ω ∧ ContDiffOn ℝ 1 f Ω ∧ IsNormalIn G f Ω ∧
    ∀ (H : Subgroup G) (x : V), f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
      ∀ y ∈ fixedSubmodule ℝ H V, ∃ v ∈ fixedSubmodule ℝ H V, fderiv ℝ f x v = y

/-- Definitional equality for `Dynamics.IsRegularNormalMap`. -/
theorem isRegularNormalMap_def (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] (f : V → V) (Ω : Set V) :
    IsRegularNormalMap G f Ω = (IsAdmissibleGPair G f Ω ∧ ContDiffOn ℝ 1 f Ω ∧ IsNormalIn G f Ω ∧
      ∀ (H : Subgroup G) (x : V), f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
        ∀ y ∈ fixedSubmodule ℝ H V, ∃ v ∈ fixedSubmodule ℝ H V, fderiv ℝ f x v = y) := rfl

/-- Characterization of `Dynamics.IsRegularNormalMap`. -/
@[simp, grind =] theorem isRegularNormalMap_iff {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] {f : V → V} {Ω : Set V} :
    IsRegularNormalMap G f Ω ↔ IsAdmissibleGPair G f Ω ∧ ContDiffOn ℝ 1 f Ω ∧ IsNormalIn G f Ω ∧
      ∀ (H : Subgroup G) (x : V), f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
        ∀ y ∈ fixedSubmodule ℝ H V, ∃ v ∈ fixedSubmodule ℝ H V, fderiv ℝ f x v = y := Iff.rfl
end RegularNormalDefs
section RegularNormalProps
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]
/-- At any zero $x \in f^{-1}(0) \cap V_H \cap \Omega$ of a map $f$ normal in $\Omega$,
$f(x + w) = f(x) + w$ holds for all $w \in (V^H)^\perp$ of norm less than $\delta$. -/
theorem IsNormalIn.exists_apply_add_eq_add {f : V → V} {Ω : Set V} (hf : IsNormalIn G f Ω)
    {H : Subgroup G} {x : V} (hx0 : f x = 0) (hxH : x ∈ MulAction.exactIsotropySet H V)
    (hxΩ : x ∈ Ω) : ∃ δ > 0, ∀ w ∈ (fixedSubmodule ℝ H V)ᗮ, ‖w‖ < δ → f (x + w) = f x + w := by
  rcases hf H x hx0 hxH hxΩ with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun w hw hnorm ↦ by rw [hx0, zero_add, h w hw hnorm]⟩

/-- Every map $f : V \to V$ is vacuously normal in the empty domain $\emptyset$. -/
theorem isNormalIn_empty (f : V → V) : IsNormalIn G f ∅ := fun _ _ _ _ hx ↦ False.elim hx

/-- The identity map on a real inner product $G$-representation $V$ is normal in every subset
$\Omega \subseteq V$. -/
theorem isNormalIn_id (Ω : Set V) : IsNormalIn G id Ω := by
  intro _ x hx0 _ _; refine ⟨1, zero_lt_one, fun w _ _ ↦ ?_⟩
  rw [id_eq] at hx0 ⊢; rw [hx0, zero_add]

/-- If $(V^G)^\perp$ contains a nonzero vector $v \ne 0$, then the constant zero map is not normal
in $B_1(0)$. -/
theorem not_isNormalIn_zero_ball {v : V} (hv : v ∈ (fixedSubmodule ℝ (⊤ : Subgroup G) V)ᗮ)
    (hne : v ≠ 0) : ¬ IsNormalIn G (fun _ : V ↦ (0 : V)) (Metric.ball (0 : V) 1) := by
  intro h
  have h0H : (0 : V) ∈ MulAction.exactIsotropySet (⊤ : Subgroup G) V := by
    rw [MulAction.mem_exactIsotropySet_iff]; ext g; simp
  rcases h ⊤ 0 rfl h0H (Metric.mem_ball_self zero_lt_one) with ⟨δ, hδ, hw⟩
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  let c : ℝ := (δ / 2) / ‖v‖
  have hc_pos : 0 < c := div_pos (half_pos hδ) hnorm_pos
  have hcw_mem : c • v ∈ (fixedSubmodule ℝ (⊤ : Subgroup G) V)ᗮ := Submodule.smul_mem _ c hv
  have hcw_norm : ‖c • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hnorm_pos.ne']; linarith
  exact smul_ne_zero hc_pos.ne' hne (hw (c • v) hcw_mem hcw_norm).symm

/-- A regular normal map in $\Omega$ forms an admissible $G$-pair on $\Omega$. -/
theorem IsRegularNormalMap.admissible {f : V → V} {Ω : Set V} (hf : IsRegularNormalMap G f Ω) :
    IsAdmissibleGPair G f Ω := hf.1

/-- A regular normal map in $\Omega$ is continuously differentiable ($C^1$) on $\Omega$. -/
theorem IsRegularNormalMap.contDiffOn {f : V → V} {Ω : Set V} (hf : IsRegularNormalMap G f Ω) :
    ContDiffOn ℝ 1 f Ω := hf.2.1

/-- A regular normal map in $\Omega$ satisfies `Dynamics.IsNormalIn`. -/
theorem IsRegularNormalMap.normalIn {f : V → V} {Ω : Set V} (hf : IsRegularNormalMap G f Ω) :
    IsNormalIn G f Ω := hf.2.2.1

/-- At every zero $x \in f^{-1}(0) \cap V_H \cap \Omega$ of a regular normal map, $Df(x)$ maps
$V^H$ surjectively onto $V^H$. -/
theorem IsRegularNormalMap.regularOnFixed {f : V → V} {Ω : Set V} (hf : IsRegularNormalMap G f Ω) :
    ∀ (H : Subgroup G) (x : V), f x = 0 → x ∈ MulAction.exactIsotropySet H V → x ∈ Ω →
      ∀ y ∈ fixedSubmodule ℝ H V, ∃ v ∈ fixedSubmodule ℝ H V, fderiv ℝ f x v = y := hf.2.2.2

/-- A regular normal map in $\Omega$ is Fréchet differentiable on $\Omega$. -/
theorem IsRegularNormalMap.differentiableOn {f : V → V} {Ω : Set V}
    (hf : IsRegularNormalMap G f Ω) : DifferentiableOn ℝ f Ω :=
  hf.contDiffOn.differentiableOn one_ne_zero

/-- Every $G$-equivariant map $f : V \to V$ is a regular normal map on $\emptyset$. -/
theorem isRegularNormalMap_empty {f : V → V} (hf : MulAction.IsEquivariant G f) :
    IsRegularNormalMap G f ∅ :=
  ⟨isAdmissibleGPair_empty hf, contDiffOn_empty, isNormalIn_empty f, fun _ _ _ _ hx ↦ False.elim hx⟩

/-- On any real inner product $G$-representation $V$ where $G$ acts by norm isometries, the
identity map on $B_1(0)$ is a regular normal map. -/
theorem isRegularNormalMap_id_ball (hiso : ∀ (g : G) (x : V), ‖g • x‖ = ‖x‖) :
    IsRegularNormalMap G id (Metric.ball (0 : V) 1) :=
  ⟨isAdmissibleGPair_id_ball hiso zero_lt_one, contDiffOn_id, isNormalIn_id _,
    fun _ _ _ _ _ y hy ↦ ⟨y, hy, by simp⟩⟩

/-- On any nontrivial real inner product $G$-representation $V$, the constant zero map on $B_1(0)$
is not a regular normal map. -/
theorem not_isRegularNormalMap_zero_ball [Nontrivial V] :
    ¬ IsRegularNormalMap G (fun _ : V ↦ (0 : V)) (Metric.ball (0 : V) 1) :=
  fun h ↦ not_isAdmissibleGPair_const_ball h.admissible
end RegularNormalProps
section EquivariantDegreeClass
/-- Axiomatic $G$-equivariant degree theory on a pseudometric $G$-space $V$ with values in the
Burnside ring $A(G)$, satisfying Kronecker Existence, Additivity, Homotopy Invariance,
Normalization, and the Burnside Downward Recurrence Formula. -/
@[ext] class EquivariantDegreeTheory (G : Type*) [Group G] [Finite G] (V : Type*)
    [PseudoMetricSpace V] [Zero V] [MulAction G V] where
  /-- The $G$-equivariant degree $G\text{-}\mathrm{deg}(f, \Omega) \in A(G)$. -/
  deg : (V → V) → Set V → BurnsideRing G
  /-- The underlying fixed-point Brouwer degree $\mathrm{deg}(f^L, \Omega^L) \in \mathbb{Z}$
  indexed by orbit types $o_L = (L) \in \Phi(G)$. -/
  degFixed : OrbitType G → (V → V) → Set V → ℤ
  /-- Existence: if the $(H_0)$-coefficient of $G\text{-}\mathrm{deg}(f, \Omega)$ is nonzero, then
  there exists $x \in \Omega \cap V^{H_0}$ such that $f(x) = 0$. -/
  existence : ∀ (f : V → V) (Ω : Set V) (H₀ : Subgroup G),
    (deg f Ω).coeff (OrbitType.mk H₀) ≠ 0 → ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H₀ V, f x = 0
  /-- Additivity: for disjoint subsets $\Omega_1, \Omega_2 \subseteq \Omega$ covering all zeros of
  $f$ in $\Omega$, `deg f Ω = deg f Ω₁ + deg f Ω₂`. -/
  additivity : ∀ (f : V → V) (Ω Ω₁ Ω₂ : Set V),
    Disjoint Ω₁ Ω₂ → Ω₁ ⊆ Ω → Ω₂ ⊆ Ω → ({x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) →
    deg f Ω = deg f Ω₁ + deg f Ω₂
  /-- Homotopy invariance: along an admissible $G$-homotopy $h$ on $\Omega$, `deg (h t) Ω` is
  independent of $t \in [0, 1]$. -/
  homotopy : ∀ (h : ℝ → V → V) (Ω : Set V),
    IsAdmissibleGHomotopy G h Ω → ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      deg (h t₁) Ω = deg (h t₂) Ω
  /-- Normalization when $0 \in \Omega$: `deg id Ω = 1`. -/
  normalization_of_mem : ∀ {Ω : Set V}, (0 : V) ∈ Ω → deg id Ω = 1
  /-- Normalization when $0 \notin \Omega$: `deg id Ω = 0`. -/
  normalization_of_notMem : ∀ {Ω : Set V}, (0 : V) ∉ Ω → deg id Ω = 0
  /-- Burnside downward recurrence formula at every orbit type $o_L \in \Phi(G)$. -/
  recurrence : ∀ (f : V → V) (Ω : Set V) (oL : OrbitType G),
    (deg f Ω).coeff oL =
      (degFixed oL f Ω - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (deg f Ω).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ)
end EquivariantDegreeClass
section EquivariantDegreeBasic
variable {G : Type*} [Group G]
/-- Strengthened existence property including the subconjugacy bound $(H_0) \le (G_x)$. -/
theorem EquivariantDegreeTheory.exists_zero_and_le_stabilizer [Finite G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (T : EquivariantDegreeTheory G V)
    {f : V → V} {Ω : Set V} {H₀ : Subgroup G}
    (hcoeff : (T.deg f Ω).coeff (OrbitType.mk H₀) ≠ 0) :
    ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H₀ V,
      f x = 0 ∧ OrbitType.mk H₀ ≤ OrbitType.mk (MulAction.stabilizer G x) := by
  rcases T.existence f Ω H₀ hcoeff with ⟨x, hx, hfx⟩
  refine ⟨x, hx, hfx, OrbitType.mk_le_mk_iff.mpr ⟨1, ?_⟩⟩
  rw [map_one, one_smul]; exact MulAction.mem_fixedPointsSet_iff_le_stabilizer.mp hx.2

/-- The $G$-equivariant degree on the empty domain $\emptyset$ is $0 \in A(G)$. -/
@[simp] theorem EquivariantDegreeTheory.deg_empty [Finite G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (T : EquivariantDegreeTheory G V)
    (f : V → V) : T.deg f ∅ = 0 := by
  simpa using (T.additivity f ∅ ∅ ∅ (Set.disjoint_empty ∅) Set.Subset.rfl Set.Subset.rfl
    (by simp)).symm

/-- Excision property: if $\Omega_0 \subseteq \Omega$ contains all zeros of $f$ in $\Omega$, then
`T.deg f Ω = T.deg f Ω₀`. -/
theorem EquivariantDegreeTheory.excision [Finite G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (T : EquivariantDegreeTheory G V)
    {f : V → V} {Ω Ω₀ : Set V} (hsub : Ω₀ ⊆ Ω) (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₀) :
    T.deg f Ω = T.deg f Ω₀ := by
  rw [T.additivity f Ω Ω₀ ∅ (Set.disjoint_empty Ω₀) hsub (Set.empty_subset _) (by simpa using hcov),
    T.deg_empty, add_zero]

/-- If $f$ has no zeros in $\Omega$, then `T.deg f Ω = 0`. -/
theorem EquivariantDegreeTheory.deg_eq_zero_of_ne_zero [Finite G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (T : EquivariantDegreeTheory G V)
    {f : V → V} {Ω : Set V} (hne : ∀ x ∈ Ω, f x ≠ 0) : T.deg f Ω = 0 := by
  rw [T.excision (Set.empty_subset Ω) (fun x hx ↦ False.elim (hne x hx.1 hx.2)), T.deg_empty]

/-- Additivity of `T.deg` on the union of two disjoint domains $\Omega_1, \Omega_2 \subseteq V$. -/
theorem EquivariantDegreeTheory.deg_union_of_disjoint [Finite G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V] (T : EquivariantDegreeTheory G V) (f : V → V)
    {Ω₁ Ω₂ : Set V} (hdisj : Disjoint Ω₁ Ω₂) : T.deg f (Ω₁ ∪ Ω₂) = T.deg f Ω₁ + T.deg f Ω₂ :=
  T.additivity f (Ω₁ ∪ Ω₂) Ω₁ Ω₂ hdisj Set.subset_union_left Set.subset_union_right fun _ hx ↦ hx.1

/-- Stability of `T.deg` under equivariant $\varepsilon$-approximations on $\partial \Omega$. -/
theorem EquivariantDegreeTheory.deg_eq_of_norm_sub_lt [Finite G] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (T : EquivariantDegreeTheory G V) {f f₀ : V → V} {Ω : Set V}
    (hf : IsAdmissibleGPair G f Ω) (hf₀_eq : MulAction.IsEquivariant G f₀)
    (hf₀_cont : ContinuousOn f₀ (closure Ω))
    (happrox : ∀ x ∈ frontier Ω, ‖f x - f₀ x‖ < ‖f x‖) : T.deg f₀ Ω = T.deg f Ω := by
  simpa using T.homotopy _ Ω
    (isAdmissibleGHomotopy_linear_of_norm_sub_lt hf hf₀_eq hf₀_cont happrox)
    1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩

/-- Suspension property between $G$-spaces $V$ and $W$: for every open bounded $G$-invariant
neighborhood $B \subseteq W$ of $0$, `degVW (Prod.map f id) (Ω ×ˢ B) = degV f Ω`. -/
def SatisfiesSuspension {V W : Type*} [PseudoMetricSpace W] [Zero W] [MulAction G W]
    (degV : (V → V) → Set V → BurnsideRing G)
    (degVW : (V × W → V × W) → Set (V × W) → BurnsideRing G) : Prop :=
  ∀ (f : V → V) (Ω : Set V) (B : Set W),
    IsOpen B → Bornology.IsBounded B → PaperLib.MulAction.IsInvariantSet G B → (0 : W) ∈ B →
      degVW (Prod.map f id) (Ω ×ˢ B) = degV f Ω

/-- Definitional equality for `Dynamics.SatisfiesSuspension`. -/
theorem satisfiesSuspension_def {V W : Type*} [PseudoMetricSpace W] [Zero W] [MulAction G W]
    (degV : (V → V) → Set V → BurnsideRing G)
    (degVW : (V × W → V × W) → Set (V × W) → BurnsideRing G) :
    SatisfiesSuspension degV degVW = ∀ (f : V → V) (Ω : Set V) (B : Set W),
      IsOpen B → Bornology.IsBounded B → PaperLib.MulAction.IsInvariantSet G B → (0 : W) ∈ B →
        degVW (Prod.map f id) (Ω ×ˢ B) = degV f Ω := rfl

/-- Characterization of `Dynamics.SatisfiesSuspension`. -/
@[simp, grind =]
theorem satisfiesSuspension_iff {V W : Type*} [PseudoMetricSpace W] [Zero W] [MulAction G W]
    (degV : (V → V) → Set V → BurnsideRing G)
    (degVW : (V × W → V × W) → Set (V × W) → BurnsideRing G) :
    SatisfiesSuspension degV degVW ↔ ∀ (f : V → V) (Ω : Set V) (B : Set W),
      IsOpen B → Bornology.IsBounded B → PaperLib.MulAction.IsInvariantSet G B → (0 : W) ∈ B →
        degVW (Prod.map f id) (Ω ×ˢ B) = degV f Ω := Iff.rfl

/-- If all Burnside marks satisfy suspension, then the Burnside-ring-valued degrees satisfy
`SatisfiesSuspension`. -/
theorem satisfiesSuspension_of_mark [Finite G] {V W : Type*}
    [PseudoMetricSpace W] [Zero W] [MulAction G W] (degV : (V → V) → Set V → BurnsideRing G)
    (degVW : (V × W → V × W) → Set (V × W) → BurnsideRing G)
    (hsusp : ∀ oL (f : V → V) (Ω : Set V) (B : Set W),
      IsOpen B → Bornology.IsBounded B → PaperLib.MulAction.IsInvariantSet G B → (0 : W) ∈ B →
        BurnsideRing.mark oL (degVW (Prod.map f id) (Ω ×ˢ B)) =
          BurnsideRing.mark oL (degV f Ω)) : SatisfiesSuspension degV degVW :=
  fun f Ω B hO hB hI h0 ↦ BurnsideRing.mark_injective fun oL ↦ hsusp oL f Ω B hO hB hI h0

variable (G) in
/-- The $G$-invariant zero locus
$\{x \in V \mid \forall g \in G,\, g \cdot x \in \Omega \land f(g \cdot x) = 0\}$ of $f : V \to V$
in $\Omega \subseteq V$. -/
def invariantZeroSet {V : Type*} [Zero V] [MulAction G V] (f : V → V) (Ω : Set V) : Set V :=
  {x : V | ∀ g : G, g • x ∈ Ω ∧ f (g • x) = 0}

variable (G) in
/-- Definitional equality for `Dynamics.invariantZeroSet`. -/
theorem invariantZeroSet_def {V : Type*} [Zero V] [MulAction G V] (f : V → V) (Ω : Set V) :
    invariantZeroSet G f Ω = {x : V | ∀ g : G, g • x ∈ Ω ∧ f (g • x) = 0} := rfl

variable (G) in
/-- Membership characterization for `Dynamics.invariantZeroSet`. -/
@[simp, grind =]
theorem mem_invariantZeroSet {V : Type*} [Zero V] [MulAction G V] {f : V → V} {Ω : Set V} {x : V} :
    x ∈ invariantZeroSet G f Ω ↔ ∀ g : G, g • x ∈ Ω ∧ f (g • x) = 0 := Iff.rfl

variable (G) in
/-- Mark-determined Burnside degree map reconstructed via `BurnsideRing.ofMarks` from membership of
$0$ in `invariantZeroSet G f Ω`. -/
noncomputable def invariantZeroDegree [Finite G] {V : Type*} [Zero V] [MulAction G V]
    (f : V → V) (Ω : Set V) : BurnsideRing G := by
  classical exact BurnsideRing.ofMarks fun _ ↦ if (0 : V) ∈ invariantZeroSet G f Ω then 1 else 0

variable (G) in
/-- Definitional equality for `Dynamics.invariantZeroDegree`. -/
theorem invariantZeroDegree_def [Finite G] {V : Type*} [Zero V] [MulAction G V]
    (f : V → V) (Ω : Set V) : invariantZeroDegree G f Ω =
      BurnsideRing.ofMarks fun _ ↦
        @ite _ ((0 : V) ∈ invariantZeroSet G f Ω) (Classical.propDecidable _) 1 0 := rfl

/-- When $0 \in \mathrm{invariantZeroSet}\ G\ f\ \Omega$, every Burnside mark of
`invariantZeroDegree G f Ω` equals $1$. -/
theorem mark_invariantZeroDegree_of_mem [Finite G] {V : Type*} [Zero V] [MulAction G V]
    (oL : OrbitType G) {f : V → V} {Ω : Set V} (h0 : (0 : V) ∈ invariantZeroSet G f Ω) :
    BurnsideRing.mark oL (invariantZeroDegree G f Ω) = 1 := by
  rw [invariantZeroDegree]
  simp only [h0, ↓reduceIte, BurnsideRing.ofMarks_const_one, BurnsideRing.mark_one]

/-- When $0 \notin \mathrm{invariantZeroSet}\ G\ f\ \Omega$, every Burnside mark of
`invariantZeroDegree G f Ω` equals $0$. -/
theorem mark_invariantZeroDegree_of_notMem [Finite G] {V : Type*} [Zero V] [MulAction G V]
    (oL : OrbitType G) {f : V → V} {Ω : Set V} (h0 : (0 : V) ∉ invariantZeroSet G f Ω) :
    BurnsideRing.mark oL (invariantZeroDegree G f Ω) = 0 := by
  rw [invariantZeroDegree]
  simp only [h0, ↓reduceIte, BurnsideRing.ofMarks_const_zero, map_zero]

variable (G) in
/-- On $B_1(0)$ in a normed $G$-module $V$, `invariantZeroDegree` evaluates on `id` to $1_{A(G)}$.
-/
@[simp] theorem invariantZeroDegree_id_ball [Finite G] {V : Type*} [NormedAddCommGroup V]
    [DistribMulAction G V] : invariantZeroDegree G id (Metric.ball (0 : V) 1) = 1 := by
  refine BurnsideRing.mark_injective fun oL ↦ ?_
  rw [BurnsideRing.mark_one]
  exact mark_invariantZeroDegree_of_mem oL fun g ↦
    ⟨by simp [smul_zero, Metric.mem_ball_self zero_lt_one], by simp [smul_zero]⟩

/-- `invariantZeroDegree` satisfies `SatisfiesSuspension` for any $G$-space $V$ with zero and
pseudometric $G$-module $W$. -/
theorem satisfiesSuspension_invariantZeroDegree [Finite G] {V W : Type*}
    [Zero V] [MulAction G V] [PseudoMetricSpace W] [AddMonoid W] [DistribMulAction G W] :
    SatisfiesSuspension (invariantZeroDegree G (V := V))
      (invariantZeroDegree G (V := V × W)) := by
  refine satisfiesSuspension_of_mark _ _ fun oL f Ω B _ _ hI h0 ↦ ?_
  have hiff : ((0 : V), (0 : W)) ∈ invariantZeroSet G (Prod.map f id) (Ω ×ˢ B) ↔
      (0 : V) ∈ invariantZeroSet G f Ω := by
    simp only [mem_invariantZeroSet, Prod.smul_mk, Set.mem_prod, Prod.map_apply,
      id_eq, Prod.mk_eq_zero]
    exact ⟨fun h g ↦ ⟨(h g).1.1, (h g).2.1⟩,
      fun h g ↦ ⟨⟨(h g).1, hI.smul_mem g h0⟩, ⟨(h g).2, smul_zero g⟩⟩⟩
  by_cases hmem : (0 : V) ∈ invariantZeroSet G f Ω
  · rw [mark_invariantZeroDegree_of_mem oL (hiff.mpr hmem), mark_invariantZeroDegree_of_mem oL hmem]
  · rw [mark_invariantZeroDegree_of_notMem oL (fun hp ↦ hmem (hiff.mp hp)),
      mark_invariantZeroDegree_of_notMem oL hmem]

/-- Constant degree maps assigning $0$ on $V$ and $1_{A(G)}$ on $V \times W$ (where $G$ acts by
norm isometries on $W$) fail `SatisfiesSuspension`. -/
theorem not_satisfiesSuspension_const_one (V : Type*) {W : Type*}
    [NormedAddCommGroup W] [MulAction G W] (hiso : ∀ (g : G) (w : W), ‖g • w‖ = ‖w‖) :
    ¬ SatisfiesSuspension (fun (_ : V → V) (_ : Set V) ↦ (0 : BurnsideRing G))
      (fun (_ : V × W → V × W) (_ : Set (V × W)) ↦ (1 : BurnsideRing G)) := by
  intro h
  have heq := h id ∅ (Metric.ball (0 : W) 1) Metric.isOpen_ball Metric.isBounded_ball
    (isInvariantSet_ball_zero hiso 1) (Metric.mem_ball_self zero_lt_one)
  have hmark := congr_arg (BurnsideRing.mark (OrbitType.mk (⊤ : Subgroup G))) heq
  simp at hmark

/-- Multiplicativity property of the $G$-equivariant degree across a product $V_1 \times V_2$:
`degProd (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg₁ f₁ Ω₁ * deg₂ f₂ Ω₂`. -/
def SatisfiesMultiplicativity [Finite G] {V₁ V₂ : Type*}
    (deg₁ : (V₁ → V₁) → Set V₁ → BurnsideRing G) (deg₂ : (V₂ → V₂) → Set V₂ → BurnsideRing G)
    (degProd : (V₁ × V₂ → V₁ × V₂) → Set (V₁ × V₂) → BurnsideRing G) : Prop :=
  ∀ (f₁ : V₁ → V₁) (Ω₁ : Set V₁) (f₂ : V₂ → V₂) (Ω₂ : Set V₂),
    degProd (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg₁ f₁ Ω₁ * deg₂ f₂ Ω₂

/-- Definitional equality for `Dynamics.SatisfiesMultiplicativity`. -/
theorem satisfiesMultiplicativity_def [Finite G] {V₁ V₂ : Type*}
    (deg₁ : (V₁ → V₁) → Set V₁ → BurnsideRing G) (deg₂ : (V₂ → V₂) → Set V₂ → BurnsideRing G)
    (degProd : (V₁ × V₂ → V₁ × V₂) → Set (V₁ × V₂) → BurnsideRing G) :
    SatisfiesMultiplicativity deg₁ deg₂ degProd =
      ∀ (f₁ : V₁ → V₁) (Ω₁ : Set V₁) (f₂ : V₂ → V₂) (Ω₂ : Set V₂),
        degProd (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg₁ f₁ Ω₁ * deg₂ f₂ Ω₂ := rfl

/-- Characterization of `Dynamics.SatisfiesMultiplicativity`. -/
@[simp, grind =] theorem satisfiesMultiplicativity_iff [Finite G] {V₁ V₂ : Type*}
    (deg₁ : (V₁ → V₁) → Set V₁ → BurnsideRing G) (deg₂ : (V₂ → V₂) → Set V₂ → BurnsideRing G)
    (degProd : (V₁ × V₂ → V₁ × V₂) → Set (V₁ × V₂) → BurnsideRing G) :
    SatisfiesMultiplicativity deg₁ deg₂ degProd ↔
      ∀ (f₁ : V₁ → V₁) (Ω₁ : Set V₁) (f₂ : V₂ → V₂) (Ω₂ : Set V₂),
        degProd (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg₁ f₁ Ω₁ * deg₂ f₂ Ω₂ := Iff.rfl

/-- If all Burnside marks are multiplicative across products, then the equivariant degrees satisfy
`SatisfiesMultiplicativity`. -/
theorem satisfiesMultiplicativity_of_mark [Finite G] {V₁ V₂ : Type*}
    (deg₁ : (V₁ → V₁) → Set V₁ → BurnsideRing G) (deg₂ : (V₂ → V₂) → Set V₂ → BurnsideRing G)
    (degProd : (V₁ × V₂ → V₁ × V₂) → Set (V₁ × V₂) → BurnsideRing G)
    (hmul : ∀ oL f₁ Ω₁ f₂ Ω₂,
      BurnsideRing.mark oL (degProd (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂)) =
        BurnsideRing.mark oL (deg₁ f₁ Ω₁) * BurnsideRing.mark oL (deg₂ f₂ Ω₂)) :
    SatisfiesMultiplicativity deg₁ deg₂ degProd :=
  fun f₁ Ω₁ f₂ Ω₂ ↦ BurnsideRing.mark_injective fun oL ↦ by rw [hmul, BurnsideRing.mark_mul]

/-- `invariantZeroDegree` satisfies `SatisfiesMultiplicativity` across any product $V_1 \times V_2$
of $G$-spaces with zero. -/
theorem satisfiesMultiplicativity_invariantZeroDegree [Finite G] {V₁ V₂ : Type*}
    [Zero V₁] [MulAction G V₁] [Zero V₂] [MulAction G V₂] :
    SatisfiesMultiplicativity (invariantZeroDegree G (V := V₁))
      (invariantZeroDegree G (V := V₂)) (invariantZeroDegree G (V := V₁ × V₂)) := by
  refine satisfiesMultiplicativity_of_mark _ _ _ fun oL f₁ Ω₁ f₂ Ω₂ ↦ ?_
  have hiff : ((0 : V₁), (0 : V₂)) ∈ invariantZeroSet G (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) ↔
      (0 : V₁) ∈ invariantZeroSet G f₁ Ω₁ ∧ (0 : V₂) ∈ invariantZeroSet G f₂ Ω₂ := by
    simp only [mem_invariantZeroSet, Prod.smul_mk, Set.mem_prod, Prod.map_apply, Prod.mk_eq_zero]
    exact ⟨fun h ↦ ⟨fun g ↦ ⟨(h g).1.1, (h g).2.1⟩, fun g ↦ ⟨(h g).1.2, (h g).2.2⟩⟩,
      fun ⟨h₁, h₂⟩ g ↦ ⟨⟨(h₁ g).1, (h₂ g).1⟩, ⟨(h₁ g).2, (h₂ g).2⟩⟩⟩
  by_cases h₁ : (0 : V₁) ∈ invariantZeroSet G f₁ Ω₁ <;>
    by_cases h₂ : (0 : V₂) ∈ invariantZeroSet G f₂ Ω₂
  · rw [mark_invariantZeroDegree_of_mem oL (hiff.mpr ⟨h₁, h₂⟩),
      mark_invariantZeroDegree_of_mem oL h₁, mark_invariantZeroDegree_of_mem oL h₂, mul_one]
  · rw [mark_invariantZeroDegree_of_notMem oL (fun hp ↦ h₂ (hiff.mp hp).2),
      mark_invariantZeroDegree_of_notMem oL h₂, mul_zero]
  · rw [mark_invariantZeroDegree_of_notMem oL (fun hp ↦ h₁ (hiff.mp hp).1),
      mark_invariantZeroDegree_of_notMem oL h₁, zero_mul]
  · rw [mark_invariantZeroDegree_of_notMem oL (fun hp ↦ h₁ (hiff.mp hp).1),
      mark_invariantZeroDegree_of_notMem oL h₁, zero_mul]

/-- Constant degree maps assigning $1_{A(G)}$ on factors and $0$ on the product fail
`SatisfiesMultiplicativity`. -/
theorem not_satisfiesMultiplicativity_const_one_two [Finite G] (V₁ V₂ : Type*) :
    ¬ SatisfiesMultiplicativity (fun (_ : V₁ → V₁) (_ : Set V₁) ↦ (1 : BurnsideRing G))
      (fun (_ : V₂ → V₂) (_ : Set V₂) ↦ (1 : BurnsideRing G))
      (fun (_ : V₁ × V₂ → V₁ × V₂) (_ : Set (V₁ × V₂)) ↦ (0 : BurnsideRing G)) := by
  intro h
  have hmark := congr_arg (BurnsideRing.mark (OrbitType.mk (⊤ : Subgroup G))) (h id ∅ id ∅)
  simp at hmark

/-- Uniqueness of the $G$-equivariant degree: any two degree maps satisfying the Burnside downward
recurrence formula at $(f, \Omega)$ with respect to the same fixed-point Brouwer degrees agree at
$(f, \Omega)$. -/
theorem equivariantDegree_unique_of_recurrence [Finite G] {V : Type*}
    (deg₁ deg₂ : (V → V) → Set V → BurnsideRing G)
    (degFixed : OrbitType G → (V → V) → Set V → ℤ) (f : V → V) (Ω : Set V)
    (hrec₁ : ∀ oL, (deg₁ f Ω).coeff oL =
      (degFixed oL f Ω - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (deg₁ f Ω).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ))
    (hrec₂ : ∀ oL, (deg₂ f Ω).coeff oL =
      (degFixed oL f Ω - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (deg₂ f Ω).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ)) : deg₁ f Ω = deg₂ f Ω := by
  suffices ∀ n : ℕ, ∀ o : OrbitType G, Nat.card G - o.card = n →
      (deg₁ f Ω).coeff o = (deg₂ f Ω).coeff o from
    BurnsideRing.ext_coeff fun o ↦ this (Nat.card G - o.card) o rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro o hn; rw [hrec₁ o, hrec₂ o]; congr 2
    refine Finset.sum_congr rfl fun oK hoK ↦ ?_
    have hlt : o < oK := (Set.Finite.mem_toFinset _).mp hoK
    have := OrbitType.card_lt_of_lt hlt; have := OrbitType.card_le_card_group oK
    rw [ih (Nat.card G - oK.card) (by omega) oK rfl]

/-- Two `EquivariantDegreeTheory` instances with the same `degFixed` are equal. -/
theorem EquivariantDegreeTheory.ext_of_degFixed_eq [Finite G] {V : Type*}
    [PseudoMetricSpace V] [Zero V] [MulAction G V]
    {T₁ T₂ : EquivariantDegreeTheory G V} (h : T₁.degFixed = T₂.degFixed) : T₁ = T₂ :=
  EquivariantDegreeTheory.ext (funext fun f ↦ funext fun Ω ↦
    equivariantDegree_unique_of_recurrence T₁.deg T₂.deg T₂.degFixed f Ω
      (fun oL ↦ by rw [← h]; exact T₁.recurrence f Ω oL) (T₂.recurrence f Ω)) h

/-- For an additive monoid $V$ with distributive $G$-action,
$0 \in \mathrm{invariantZeroSet}\ G\ f\ \Omega$ if and only if $0 \in \Omega$ and $f(0) = 0$. -/
theorem zero_mem_invariantZeroSet_iff {V : Type*} [AddMonoid V] [DistribMulAction G V]
    {f : V → V} {Ω : Set V} : (0 : V) ∈ invariantZeroSet G f Ω ↔ (0 : V) ∈ Ω ∧ f 0 = 0 := by simp

private lemma mark_invariantZeroDegree_ite [Finite G] {V : Type*} [Zero V] [MulAction G V]
    (oL : OrbitType G) (f : V → V) (Ω : Set V) [Decidable ((0 : V) ∈ invariantZeroSet G f Ω)] :
    BurnsideRing.mark oL (invariantZeroDegree G f Ω) =
      if (0 : V) ∈ invariantZeroSet G f Ω then 1 else 0 := by
  split_ifs with h0
  · exact mark_invariantZeroDegree_of_mem oL h0
  · exact mark_invariantZeroDegree_of_notMem oL h0

/-- Concrete instantiation of `EquivariantDegreeTheory` via `invariantZeroDegree` on any
pseudometric additive commutative monoid $G$-space $V$ with $V^G = \{0\}$. -/
@[instance_reducible] noncomputable def invariantZeroEquivariantDegreeTheory [Finite G] {V : Type*}
    [PseudoMetricSpace V] [AddCommMonoid V] [DistribMulAction G V]
    (hfix : ∀ v ∈ MulAction.fixedPointsSet (⊤ : Subgroup G) V, v = 0) :
    EquivariantDegreeTheory G V where
  deg := invariantZeroDegree G
  degFixed _ f Ω := @ite _ ((0 : V) ∈ invariantZeroSet G f Ω) (Classical.propDecidable _) 1 0
  existence f Ω H₀ hcoeff := by
    by_cases h0 : (0 : V) ∈ invariantZeroSet G f Ω
    · rcases zero_mem_invariantZeroSet_iff.mp h0 with ⟨hΩ, hf0⟩
      exact ⟨0, ⟨hΩ, MulAction.mem_fixedPointsSet_iff.mpr fun g _ ↦ smul_zero g⟩, hf0⟩
    · exact False.elim <| hcoeff <| BurnsideRing.coeff_eq_zero_of_recurrence_of_forall_ge
        (BurnsideRing.coeff_eq_mark_sub_sum_toFinite _)
        (fun o _ ↦ mark_invariantZeroDegree_of_notMem o h0) le_rfl
  additivity f Ω Ω₁ Ω₂ hdisj h₁ h₂ hcov := by
    classical
    refine BurnsideRing.mark_injective fun oL ↦ ?_
    rw [map_add, mark_invariantZeroDegree_ite, mark_invariantZeroDegree_ite,
      mark_invariantZeroDegree_ite, zero_mem_invariantZeroSet_iff, zero_mem_invariantZeroSet_iff,
      zero_mem_invariantZeroSet_iff]
    by_cases hf0 : f 0 = 0
    · by_cases h0Ω : (0 : V) ∈ Ω
      · rcases hcov ⟨h0Ω, hf0⟩ with h0₁ | h0₂
        · simp [hf0, h0Ω, h0₁, Set.disjoint_left.mp hdisj h0₁]
        · simp [hf0, h0Ω, h0₂, Set.disjoint_right.mp hdisj h0₂]
      · have hn₁ : (0 : V) ∉ Ω₁ := fun h ↦ h0Ω (h₁ h)
        have hn₂ : (0 : V) ∉ Ω₂ := fun h ↦ h0Ω (h₂ h)
        simp [h0Ω, hn₁, hn₂]
    · simp [hf0]
  homotopy h Ω hhom t₁ ht₁ t₂ ht₂ := by
    classical
    refine BurnsideRing.mark_injective fun oL ↦ ?_
    rw [mark_invariantZeroDegree_ite, mark_invariantZeroDegree_ite,
      zero_mem_invariantZeroSet_iff, zero_mem_invariantZeroSet_iff]
    have ht₁0 : h t₁ 0 = 0 := hfix (h t₁ 0) (MulAction.mem_fixedPointsSet_iff.mpr fun g _ ↦ by
      rw [← MulAction.isEquivariant_iff.mp (hhom.admissible_at ht₁).isEquivariant g 0, smul_zero])
    have ht₂0 : h t₂ 0 = 0 := hfix (h t₂ 0) (MulAction.mem_fixedPointsSet_iff.mpr fun g _ ↦ by
      rw [← MulAction.isEquivariant_iff.mp (hhom.admissible_at ht₂).isEquivariant g 0, smul_zero])
    simp [ht₁0, ht₂0]
  normalization_of_mem h0 := BurnsideRing.mark_injective fun oL ↦ by
    rw [mark_invariantZeroDegree_of_mem oL (zero_mem_invariantZeroSet_iff.mpr ⟨h0, rfl⟩),
      BurnsideRing.mark_one]
  normalization_of_notMem h0 := BurnsideRing.mark_injective fun oL ↦ by
    rw [mark_invariantZeroDegree_of_notMem oL
      (fun hm ↦ h0 (zero_mem_invariantZeroSet_iff.mp hm).1), map_zero]
  recurrence f Ω oL := by
    let _ : Decidable ((0 : V) ∈ invariantZeroSet G f Ω) := Classical.propDecidable _
    rw [← mark_invariantZeroDegree_ite oL f Ω, BurnsideRing.coeff_eq_mark_sub_sum_toFinite]

/-- The degree map of `invariantZeroEquivariantDegreeTheory` is `invariantZeroDegree G`. -/
theorem invariantZeroEquivariantDegreeTheory_deg [Finite G] {V : Type*}
    [PseudoMetricSpace V] [AddCommMonoid V] [DistribMulAction G V]
    (hfix : ∀ v ∈ MulAction.fixedPointsSet (⊤ : Subgroup G) V, v = 0) :
    (invariantZeroEquivariantDegreeTheory hfix).deg = invariantZeroDegree G := rfl

/-- On $\mathbb{R}$ with $G = \mathbb{Z}^\times \cong \mathbb{Z}/2\mathbb{Z}$ acting by scalar
multiplication, the $G$-fixed point set is $\{0\}$. -/
theorem fixedPointsSet_top_units_int_real {x : ℝ}
    (hx : x ∈ MulAction.fixedPointsSet (⊤ : Subgroup ℤˣ) ℝ) : x = 0 := by
  have h := MulAction.mem_fixedPointsSet_iff.mp hx (-1 : ℤˣ) trivial
  simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at h; linarith

/-- Concrete instantiation of `EquivariantDegreeTheory` for $G = \mathbb{Z}^\times$ on $\mathbb{R}$.
-/
@[instance_reducible]
noncomputable def unitsIntRealEquivariantDegreeTheory : EquivariantDegreeTheory ℤˣ ℝ :=
  invariantZeroEquivariantDegreeTheory fun _ hx ↦ fixedPointsSet_top_units_int_real hx

/-- The degree map of `unitsIntRealEquivariantDegreeTheory` is `invariantZeroDegree ℤˣ`. -/
theorem unitsIntRealEquivariantDegreeTheory_deg :
    unitsIntRealEquivariantDegreeTheory.deg = invariantZeroDegree ℤˣ := rfl

/-- Evaluating `unitsIntRealEquivariantDegreeTheory` on `(id, Metric.ball 0 1)` yields $1$. -/
@[simp] theorem unitsIntRealEquivariantDegreeTheory_id_ball :
    unitsIntRealEquivariantDegreeTheory.deg id (Metric.ball (0 : ℝ) 1) = 1 :=
  unitsIntRealEquivariantDegreeTheory.normalization_of_mem (Metric.mem_ball_self zero_lt_one)

/-- Evaluating `unitsIntRealEquivariantDegreeTheory` on $\emptyset$ yields $0$. -/
theorem unitsIntRealEquivariantDegreeTheory_empty (f : ℝ → ℝ) :
    unitsIntRealEquivariantDegreeTheory.deg f ∅ = 0 :=
  unitsIntRealEquivariantDegreeTheory.deg_empty f
end EquivariantDegreeBasic
section EquivariantWitnesses
private lemma norm_units_int_smul_real (g : ℤˣ) (x : ℝ) : ‖g • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [Units.smul_def]

/-- Positive non-vacuity witness for `IsAdmissibleGPair` under $\mathbb{Z}^\times$ on $\mathbb{R}$.
-/
theorem exists_isAdmissibleGPair :
    ∃ (f : ℝ → ℝ) (Ω : Set ℝ), Ω.Nonempty ∧ IsAdmissibleGPair ℤˣ f Ω :=
  ⟨id, Metric.ball 0 1, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    isAdmissibleGPair_id_ball norm_units_int_smul_real zero_lt_one⟩

/-- Negative non-tautology witness for `IsAdmissibleGPair` under $\mathbb{Z}^\times$ on
$\mathbb{R}$. -/
theorem exists_not_isAdmissibleGPair : ∃ (f : ℝ → ℝ) (Ω : Set ℝ), ¬ IsAdmissibleGPair ℤˣ f Ω :=
  ⟨fun _ ↦ 0, Metric.ball 0 1, not_isAdmissibleGPair_const_ball⟩

/-- Positive non-vacuity witness for `IsAdmissibleGHomotopy` under $\mathbb{Z}^\times$ on
$\mathbb{R}$. -/
theorem exists_isAdmissibleGHomotopy :
    ∃ (h : ℝ → ℝ → ℝ) (Ω : Set ℝ), Ω.Nonempty ∧ IsAdmissibleGHomotopy ℤˣ h Ω :=
  ⟨fun _ ↦ id, Metric.ball 0 1, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    (isAdmissibleGPair_id_ball norm_units_int_smul_real zero_lt_one).const_homotopy⟩

/-- Negative non-tautology witness for `IsAdmissibleGHomotopy` under $\mathbb{Z}^\times$ on
$\mathbb{R}$. -/
theorem exists_not_isAdmissibleGHomotopy :
    ∃ (h : ℝ → ℝ → ℝ) (Ω : Set ℝ), ¬ IsAdmissibleGHomotopy ℤˣ h Ω :=
  ⟨fun _ _ ↦ 0, Metric.ball 0 1, not_isAdmissibleGHomotopy_const_ball⟩

/-- Positive non-vacuity witness for `IsNormalIn` under $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem exists_isNormalIn : ∃ (f : ℝ → ℝ) (Ω : Set ℝ), Ω.Nonempty ∧ IsNormalIn ℤˣ f Ω :=
  ⟨id, Metric.ball 0 1, ⟨0, Metric.mem_ball_self zero_lt_one⟩, isNormalIn_id _⟩

/-- Negative non-tautology witness for `IsNormalIn` under $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem exists_not_isNormalIn : ∃ (f : ℝ → ℝ) (Ω : Set ℝ), ¬ IsNormalIn ℤˣ f Ω := by
  refine ⟨fun _ ↦ 0, Metric.ball 0 1, not_isNormalIn_zero_ball (v := 1) ?_ one_ne_zero⟩
  rw [Submodule.mem_orthogonal]; intro u hu
  have hu0 : u = 0 :=
    fixedPointsSet_top_units_int_real (coe_fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ ▸ hu)
  rw [hu0, inner_zero_left]

/-- Positive non-vacuity witness for `IsRegularNormalMap` under $\mathbb{Z}^\times$ on
$\mathbb{R}$. -/
theorem exists_isRegularNormalMap :
    ∃ (f : ℝ → ℝ) (Ω : Set ℝ), Ω.Nonempty ∧ IsRegularNormalMap ℤˣ f Ω :=
  ⟨id, Metric.ball 0 1, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    isRegularNormalMap_id_ball norm_units_int_smul_real⟩

/-- Negative non-tautology witness for `IsRegularNormalMap` under $\mathbb{Z}^\times$ on
$\mathbb{R}$. -/
theorem exists_not_isRegularNormalMap : ∃ (f : ℝ → ℝ) (Ω : Set ℝ), ¬ IsRegularNormalMap ℤˣ f Ω :=
  ⟨fun _ ↦ 0, Metric.ball 0 1, not_isRegularNormalMap_zero_ball⟩
end EquivariantWitnesses
end Dynamics
