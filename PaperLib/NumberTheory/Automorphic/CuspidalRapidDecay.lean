module

public import PaperLib.NumberTheory.Automorphic.SiegelSetReduction
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Harish-Chandra Cuspidal Rapid Decay on General-Rank Siegel Cones and $U(p, q)$

Analytic theory of unipotent constant terms along maximal proper standard parabolics,
Harish-Chandra's iterated root-contraction estimate, the multi-rank maximizing-simple-root rapid
decay theorem, $L^p$-integrability ($1 \le p \le \infty$) on Siegel cones, and rank-$2$ sharpness
counterexamples in arbitrary finite relative rank over `[Fintype Δ] [Nonempty Δ]`, specialized to
indefinite unitary groups $U(p, q)$ (Harish-Chandra 1968, *Lecture Notes in Math.* 62, Ch. I,
Sec. 4, Lemmas 8--10 and Theorem 1, Borel and Jacquet 1979, *Proc. Sympos. Pure Math.* 33, Part 1,
Sec. 1.5--1.8, and Moeglin and Waldspurger 1995, *Spectral Decomposition and Eisenstein Series*,
Cambridge Univ. Press, Ch. I.2.12--I.2.18).
-/

@[expose] public section

open MeasureTheory

namespace NumberTheory.Automorphic.CuspidalRapidDecay

/-! ### 1. Parabolic decay frames and $U(p, q)$ modular root weights -/
/-- Unbundled frame attached to a simple-root index `Δ`, recording minimal-parabolic modular
weights `modularWeight`, moderate-growth exponents `growthExponent`, and `rootThreshold`. -/
structure ParabolicDecayFrame (Δ : Type*) where
  /-- Simple-root exponents $m_\alpha$ of $\delta_{P_0}(a) = \prod_{\alpha} a_\alpha^{m_\alpha}$. -/
  modularWeight : Δ → ℝ
  /-- Moderate-growth exponents $g_\alpha$ in $\prod_{\alpha \in \Delta} a_\alpha^{g_\alpha}$. -/
  growthExponent : Δ → ℝ
  /-- Strictly positive Siegel torus cone lower bound $t > 0$. -/
  rootThreshold : ℝ
/-- Admissibility for `ParabolicDecayFrame`: $t > 0$, $m_\alpha \ge 0$, $g_\alpha \ge 0$. -/
def IsAdmissibleDecayFrame {Δ : Type*} (F : ParabolicDecayFrame Δ) : Prop :=
  0 < F.rootThreshold ∧ (∀ α : Δ, 0 ≤ F.modularWeight α) ∧ ∀ α : Δ, 0 ≤ F.growthExponent α
/-- Definitional characterization of `IsAdmissibleDecayFrame`. -/
@[scoped simp] theorem isAdmissibleDecayFrame_iff {Δ : Type*} (F : ParabolicDecayFrame Δ) :
    IsAdmissibleDecayFrame F ↔ 0 < F.rootThreshold ∧ (∀ α : Δ, 0 ≤ F.modularWeight α) ∧
      ∀ α : Δ, 0 ≤ F.growthExponent α := Iff.rfl
/-- Positivity of `rootThreshold` extracted from `IsAdmissibleDecayFrame`. -/
theorem IsAdmissibleDecayFrame.rootThreshold_pos {Δ : Type*} {F : ParabolicDecayFrame Δ}
    (hF : IsAdmissibleDecayFrame F) : 0 < F.rootThreshold := hF.1
/-- Nonnegativity of `modularWeight` extracted from `IsAdmissibleDecayFrame`. -/
theorem IsAdmissibleDecayFrame.modularWeight_nonneg {Δ : Type*} {F : ParabolicDecayFrame Δ}
    (hF : IsAdmissibleDecayFrame F) (α : Δ) : 0 ≤ F.modularWeight α := hF.2.1 α
/-- Nonnegativity of `growthExponent` extracted from `IsAdmissibleDecayFrame`. -/
theorem IsAdmissibleDecayFrame.growthExponent_nonneg {Δ : Type*} {F : ParabolicDecayFrame Δ}
    (hF : IsAdmissibleDecayFrame F) (α : Δ) : 0 ≤ F.growthExponent α := hF.2.2 α
/-- Minimal-parabolic simple-root modular weight $m_i$ of $U(p, q)$ ($p \ge q \ge 1$):
$2(i+1)(p+q-i-1)$ for $i+1 < q$, $q^2$ at $i+1 = q$ when $p \le q$ ($C_q$), and $2pq$ when $q < p$
($BC_q$). -/
def indefiniteUnitaryModularWeight (p q : ℕ) (i : Fin q) : ℝ :=
  if (i : ℕ) + 1 < q then 2 * ((i : ℝ) + 1) * ((p : ℝ) + (q : ℝ) - (i : ℝ) - 1)
  else if p ≤ q then (q : ℝ) ^ 2 else 2 * (p : ℝ) * (q : ℝ)
/-- Strict positivity of every simple-root modular weight of $U(p, q)$ when $q \le p$. -/
theorem indefiniteUnitaryModularWeight_pos {p q : ℕ} (hpq : q ≤ p) (i : Fin q) :
    0 < indefiniteUnitaryModularWeight p q i := by
  unfold indefiniteUnitaryModularWeight
  have hq_pos : 0 < q := Nat.zero_lt_of_lt i.isLt
  have hp_pos_le : 0 < p := lt_of_lt_of_le hq_pos hpq
  split_ifs with hi hp_le
  · have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hlt_real : ((i : ℕ) + 1 : ℝ) < ((p + q : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_add_left p hi
    push_cast at hlt_real
    nlinarith
  · have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    positivity
  · have hp_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_le
    have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    positivity
/-- General relative-rank-$q$ parabolic decay frame for the indefinite unitary group $U(p, q)$. -/
noncomputable def indefiniteUnitaryDecayFrame (p q : ℕ) : ParabolicDecayFrame (Fin q) where
  modularWeight := indefiniteUnitaryModularWeight p q
  growthExponent := fun _ => 2
  rootThreshold := Real.sqrt 3 / 2
/-- Admissibility of `indefiniteUnitaryDecayFrame p q` for all signatures $q \le p$. -/
theorem isAdmissibleDecayFrame_indefiniteUnitaryDecayFrame {p q : ℕ} (hpq : q ≤ p) :
    IsAdmissibleDecayFrame (indefiniteUnitaryDecayFrame p q) := by
  refine ⟨?_, fun i => le_of_lt (indefiniteUnitaryModularWeight_pos hpq i), fun _ => ?_⟩
  · unfold indefiniteUnitaryDecayFrame
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · norm_num [indefiniteUnitaryDecayFrame]
/-- Closed rank-$2$ parabolic decay frame for quasi-split $U(2, 2)$ ($C_2$ weights $(6, 4)$). -/
noncomputable def unitaryTwoTwoDecayFrame : ParabolicDecayFrame (Fin 2) where
  modularWeight := ![6, 4]
  growthExponent := ![2, 2]
  rootThreshold := Real.sqrt 3 / 2
/-- Closed rank-$2$ parabolic decay frame for quasi-split $U(3, 2)$ ($BC_2$ weights $(8, 12)$). -/
noncomputable def unitaryThreeTwoDecayFrame : ParabolicDecayFrame (Fin 2) where
  modularWeight := ![8, 12]
  growthExponent := ![2, 2]
  rootThreshold := Real.sqrt 3 / 2
/-- Closed rank-$2$ parabolic decay frame for split $SL_3$ ($A_2$ weights $(2, 2)$). -/
noncomputable def specialLinearThreeDecayFrame : ParabolicDecayFrame (Fin 2) where
  modularWeight := ![2, 2]
  growthExponent := ![1, 1]
  rootThreshold := Real.sqrt 3 / 2
/-- First simple-root modular weight of `unitaryTwoTwoDecayFrame` ($m_0 = 6$). -/
@[scoped simp] theorem unitaryTwoTwoDecayFrame_modularWeight_zero :
    unitaryTwoTwoDecayFrame.modularWeight 0 = 6 := rfl
/-- Second simple-root modular weight of `unitaryTwoTwoDecayFrame` ($m_1 = 4$). -/
@[scoped simp] theorem unitaryTwoTwoDecayFrame_modularWeight_one :
    unitaryTwoTwoDecayFrame.modularWeight 1 = 4 := rfl
/-- First simple-root modular weight of `unitaryThreeTwoDecayFrame` ($m_0 = 8$). -/
@[scoped simp] theorem unitaryThreeTwoDecayFrame_modularWeight_zero :
    unitaryThreeTwoDecayFrame.modularWeight 0 = 8 := rfl
/-- Second simple-root modular weight of `unitaryThreeTwoDecayFrame` ($m_1 = 12$). -/
@[scoped simp] theorem unitaryThreeTwoDecayFrame_modularWeight_one :
    unitaryThreeTwoDecayFrame.modularWeight 1 = 12 := rfl
/-- Root threshold of `unitaryTwoTwoDecayFrame`. -/
@[scoped simp] theorem unitaryTwoTwoDecayFrame_rootThreshold :
    unitaryTwoTwoDecayFrame.rootThreshold = Real.sqrt 3 / 2 := rfl
private lemma parabolicDecayFrame_fin2_eq {F G : ParabolicDecayFrame (Fin 2)}
    (hm0 : F.modularWeight 0 = G.modularWeight 0) (hm1 : F.modularWeight 1 = G.modularWeight 1)
    (hg0 : F.growthExponent 0 = G.growthExponent 0) (hg1 : F.growthExponent 1 = G.growthExponent 1)
    (ht : F.rootThreshold = G.rootThreshold) : F = G := by
  cases F
  cases G
  simp only [ParabolicDecayFrame.mk.injEq]
  refine ⟨?_, ?_, ht⟩
  · ext i
    fin_cases i
    · exact hm0
    · exact hm1
  · ext i
    fin_cases i
    · exact hg0
    · exact hg1
/-- Specialization of `indefiniteUnitaryDecayFrame` at $(2, 2)$ to `unitaryTwoTwoDecayFrame`. -/
theorem indefiniteUnitaryDecayFrame_two_two :
    indefiniteUnitaryDecayFrame 2 2 = unitaryTwoTwoDecayFrame :=
  parabolicDecayFrame_fin2_eq
    (by unfold indefiniteUnitaryDecayFrame indefiniteUnitaryModularWeight unitaryTwoTwoDecayFrame
        norm_num)
    (by unfold indefiniteUnitaryDecayFrame indefiniteUnitaryModularWeight unitaryTwoTwoDecayFrame
        norm_num) rfl rfl rfl
/-- Specialization of `indefiniteUnitaryDecayFrame` at $(3, 2)$ to `unitaryThreeTwoDecayFrame`. -/
theorem indefiniteUnitaryDecayFrame_three_two :
    indefiniteUnitaryDecayFrame 3 2 = unitaryThreeTwoDecayFrame :=
  parabolicDecayFrame_fin2_eq
    (by unfold indefiniteUnitaryDecayFrame indefiniteUnitaryModularWeight unitaryThreeTwoDecayFrame
        norm_num)
    (by unfold indefiniteUnitaryDecayFrame indefiniteUnitaryModularWeight unitaryThreeTwoDecayFrame
        norm_num) rfl rfl rfl
/-- Admissibility of `unitaryTwoTwoDecayFrame`. -/
theorem isAdmissibleDecayFrame_unitaryTwoTwoDecayFrame :
    IsAdmissibleDecayFrame unitaryTwoTwoDecayFrame := by
  rw [← indefiniteUnitaryDecayFrame_two_two]
  exact isAdmissibleDecayFrame_indefiniteUnitaryDecayFrame (le_refl 2)
/-- Admissibility of `unitaryThreeTwoDecayFrame`. -/
theorem isAdmissibleDecayFrame_unitaryThreeTwoDecayFrame :
    IsAdmissibleDecayFrame unitaryThreeTwoDecayFrame := by
  rw [← indefiniteUnitaryDecayFrame_three_two]
  exact isAdmissibleDecayFrame_indefiniteUnitaryDecayFrame (by decide)
/-- Admissibility of `specialLinearThreeDecayFrame`. -/
theorem isAdmissibleDecayFrame_specialLinearThreeDecayFrame :
    IsAdmissibleDecayFrame specialLinearThreeDecayFrame := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [specialLinearThreeDecayFrame]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · intro i
    fin_cases i
    · norm_num [specialLinearThreeDecayFrame]
    · norm_num [specialLinearThreeDecayFrame]
  · intro i
    fin_cases i
    · norm_num [specialLinearThreeDecayFrame]
    · norm_num [specialLinearThreeDecayFrame]

/-! ### 2. Siegel torus cones, modular characters, and growth/decay envelopes -/
/-- Closed Siegel torus cone $A_t$: $t \le a(\alpha)$ for all $\alpha \in \Delta$. -/
def InSiegelCone {Δ : Type*} (t : ℝ) (a : Δ → ℝ) : Prop := ∀ α : Δ, t ≤ a α
/-- Definitional characterization of `InSiegelCone`. -/
@[scoped simp] theorem inSiegelCone_iff {Δ : Type*} (t : ℝ) (a : Δ → ℝ) :
    InSiegelCone t a ↔ ∀ α : Δ, t ≤ a α := Iff.rfl
/-- Open Siegel torus cone $\mathring{A}_t = \prod_{\alpha \in \Delta} (t, \infty)$. -/
def openSiegelConeSet {Δ : Type*} (t : ℝ) : Set (Δ → ℝ) := Set.univ.pi fun _ : Δ => Set.Ioi t
/-- Every point of `openSiegelConeSet t` lies in `InSiegelCone t`. -/
theorem inSiegelCone_of_mem_openSiegelConeSet {Δ : Type*} {t : ℝ} {a : Δ → ℝ}
    (ha : a ∈ openSiegelConeSet t) : InSiegelCone t a := fun α => le_of_lt (ha α (Set.mem_univ α))
/-- Monotonicity of `InSiegelCone` under lowering the threshold $t_1 \le t_2$. -/
theorem InSiegelCone.mono {Δ : Type*} {t₁ t₂ : ℝ} {a : Δ → ℝ} (ht : t₁ ≤ t₂)
    (ha : InSiegelCone t₂ a) : InSiegelCone t₁ a := fun α => le_trans ht (ha α)
/-- Strict positivity of every simple-root coordinate on `InSiegelCone t a` when $0 < t$. -/
theorem InSiegelCone.coord_pos {Δ : Type*} {t : ℝ} {a : Δ → ℝ} (ht : 0 < t)
    (ha : InSiegelCone t a) (α : Δ) : 0 < a α := lt_of_lt_of_le ht (ha α)
/-- Nonnegativity of every simple-root coordinate on `InSiegelCone t a` when $0 < t$. -/
theorem InSiegelCone.coord_nonneg {Δ : Type*} {t : ℝ} {a : Δ → ℝ} (ht : 0 < t)
    (ha : InSiegelCone t a) (α : Δ) : 0 ≤ a α := le_of_lt (ha.coord_pos ht α)
/-- Minimal-parabolic modular character $\delta_{P_0}(a) = \prod_{\alpha} a_\alpha^{m_\alpha}$. -/
noncomputable def modularChar {Δ : Type*} [Fintype Δ] (F : ParabolicDecayFrame Δ)
    (a : Δ → ℝ) : ℝ := ∏ α : Δ, (a α) ^ (F.modularWeight α)
/-- Inverse modular character $\delta_{P_0}(a)^{-1} = \prod_{\alpha} a_\alpha^{-m_\alpha}$. -/
noncomputable def invModularChar {Δ : Type*} [Fintype Δ] (F : ParabolicDecayFrame Δ)
    (a : Δ → ℝ) : ℝ := ∏ α : Δ, (a α) ^ (-F.modularWeight α)
/-- Moderate-growth root envelope $\prod_{\beta \in \Delta} a(\beta)^{g_\beta}$. -/
noncomputable def growthEnvelope {Δ : Type*} [Fintype Δ] (F : ParabolicDecayFrame Δ)
    (a : Δ → ℝ) : ℝ := ∏ β : Δ, (a β) ^ (F.growthExponent β)
/-- Degree-$N$ multi-root rapid-decay monomial $\prod_{\alpha \in \Delta} (a(\alpha)^N)^{-1}$. -/
noncomputable def rapidDecayEnvelope {Δ : Type*} [Fintype Δ] (N : ℕ) (a : Δ → ℝ) : ℝ :=
  ∏ α : Δ, ((a α) ^ N)⁻¹
/-- Degree-$0$ `rapidDecayEnvelope` evaluates identically to $1$. -/
@[scoped simp] theorem rapidDecayEnvelope_zero {Δ : Type*} [Fintype Δ] (a : Δ → ℝ) :
    rapidDecayEnvelope 0 a = 1 := by simp [rapidDecayEnvelope]
/-- Agreement between `rapidDecayEnvelope N a` and $\prod_{\alpha \in \Delta} a(\alpha)^{-N}$ on
any positive Siegel cone. -/
theorem rapidDecayEnvelope_eq_prod_rpow_neg {Δ : Type*} [Fintype Δ] {t : ℝ} (ht : 0 < t)
    (N : ℕ) {a : Δ → ℝ} (ha : InSiegelCone t a) :
    rapidDecayEnvelope N a = ∏ α : Δ, (a α) ^ (-(N : ℝ)) := by
  unfold rapidDecayEnvelope
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [Real.rpow_neg (ha.coord_nonneg ht α), Real.rpow_natCast]
/-- Strict positivity of `modularChar F a` on the Siegel cone. -/
theorem modularChar_pos {Δ : Type*} [Fintype Δ] {F : ParabolicDecayFrame Δ}
    (ht : 0 < F.rootThreshold) {a : Δ → ℝ} (ha : InSiegelCone F.rootThreshold a) :
    0 < modularChar F a :=
  Finset.prod_pos fun α _ => Real.rpow_pos_of_pos (ha.coord_pos ht α) (F.modularWeight α)
/-- Strict positivity of `invModularChar F a` on the Siegel cone. -/
theorem invModularChar_pos {Δ : Type*} [Fintype Δ] {F : ParabolicDecayFrame Δ}
    (ht : 0 < F.rootThreshold) {a : Δ → ℝ} (ha : InSiegelCone F.rootThreshold a) :
    0 < invModularChar F a :=
  Finset.prod_pos fun α _ => Real.rpow_pos_of_pos (ha.coord_pos ht α) (-F.modularWeight α)
/-- Strict positivity of `growthEnvelope F a` on the Siegel cone. -/
theorem growthEnvelope_pos {Δ : Type*} [Fintype Δ] {F : ParabolicDecayFrame Δ}
    (ht : 0 < F.rootThreshold) {a : Δ → ℝ} (ha : InSiegelCone F.rootThreshold a) :
    0 < growthEnvelope F a :=
  Finset.prod_pos fun β _ => Real.rpow_pos_of_pos (ha.coord_pos ht β) (F.growthExponent β)
/-- Exact cancellation $\delta_{P_0}(a) \cdot \delta_{P_0}(a)^{-1} = 1$ on the Siegel cone. -/
theorem modularChar_mul_invModularChar {Δ : Type*} [Fintype Δ] {F : ParabolicDecayFrame Δ}
    (ht : 0 < F.rootThreshold) {a : Δ → ℝ} (ha : InSiegelCone F.rootThreshold a) :
    modularChar F a * invModularChar F a = 1 := by
  unfold modularChar invModularChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun α _ => ?_
  rw [← Real.rpow_add (ha.coord_pos ht α), add_neg_cancel, Real.rpow_zero]
/-- Multiplicativity of `modularChar` under pointwise multiplication on nonnegative coordinates. -/
theorem modularChar_pointwise_mul {Δ : Type*} [Fintype Δ] (F : ParabolicDecayFrame Δ)
    {a b : Δ → ℝ} (ha : ∀ α, 0 ≤ a α) (hb : ∀ α, 0 ≤ b α) :
    modularChar F (fun α => a α * b α) = modularChar F a * modularChar F b := by
  unfold modularChar
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => Real.mul_rpow (ha α) (hb α)
/-- Reduction of arbitrary signed growth exponents $g : \Delta \to \mathbb{R}$ on a Siegel cone
$a(\beta) \ge t > 0$ to nonnegative exponents $\max(g(\beta), 0)$. -/
theorem prod_rpow_signed_le_nonneg_on_cone {Δ : Type*} [Fintype Δ] {t : ℝ} (ht : 0 < t)
    (g : Δ → ℝ) {a : Δ → ℝ} (ha : InSiegelCone t a) :
    ∏ β : Δ, (a β) ^ (g β) ≤
      (∏ β : Δ, t ^ (min (g β) 0)) * ∏ β : Δ, (a β) ^ (max (g β) 0) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀
    (fun β _ => le_of_lt (Real.rpow_pos_of_pos (ha.coord_pos ht β) (g β))) fun β _ => ?_
  by_cases hg : 0 ≤ g β
  · rw [min_eq_right hg, max_eq_left hg, Real.rpow_zero, one_mul]
  · have hg_lt : g β < 0 := lt_of_not_ge hg
    rw [min_eq_left (le_of_lt hg_lt), max_eq_right (le_of_lt hg_lt), Real.rpow_zero, mul_one]
    exact Real.rpow_le_rpow_of_nonpos ht (ha β) (le_of_lt hg_lt)

/-! ### 3. Maximal parabolic unipotent constant terms and cuspidal forms -/
/-- Unipotent constant-term operator $c_\alpha(\varphi)(x) = \int_{Q_\alpha} \varphi(u \cdot x)\,
d\mu_\alpha(u)$ along the maximal proper standard parabolic $P_\alpha$ ($\alpha \in \Delta$). -/
noncomputable def constantTerm {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    (μ : ∀ α, Measure (Q α)) (act : ∀ α, Q α → X → X) (α : Δ) (φ : X → ℝ) (x : X) : ℝ :=
  ∫ u, φ (act α u x) ∂(μ α)
/-- A function $\varphi : X \to \mathbb{R}$ is *cuspidal* (`IsCuspidalForm`) if its unipotent
constant term vanishes along every maximal proper standard parabolic $\alpha \in \Delta$. -/
def IsCuspidalForm {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    (μ : ∀ α, Measure (Q α)) (act : ∀ α, Q α → X → X) (φ : X → ℝ) : Prop :=
  ∀ α : Δ, ∀ x : X, constantTerm μ act α φ x = 0
/-- Function-equality characterization of `IsCuspidalForm`. -/
@[scoped simp] theorem isCuspidalForm_iff_fun_eq_zero {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    (act : ∀ α, Q α → X → X) (φ : X → ℝ) :
    IsCuspidalForm μ act φ ↔ ∀ α : Δ, constantTerm μ act α φ = 0 :=
  ⟨fun h α => funext (h α), fun h α x => congrFun (h α) x⟩
/-- The constant term of the zero function vanishes identically. -/
@[scoped simp] theorem constantTerm_zero {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    (act : ∀ α, Q α → X → X) (α : Δ) (x : X) : constantTerm μ act α 0 x = 0 := by
  simp [constantTerm]
/-- The zero function is cuspidal. -/
@[scoped simp] theorem isCuspidalForm_zero {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    (act : ∀ α, Q α → X → X) : IsCuspidalForm μ act 0 :=
  fun α x => constantTerm_zero μ act α x
/-- Over a probability space $(Q_\alpha, \mu_\alpha)$, the constant term of $x \mapsto c$ is $c$. -/
@[scoped simp] theorem constantTerm_const {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α)) [∀ α, IsProbabilityMeasure (μ α)]
    (act : ∀ α, Q α → X → X) (α : Δ) (c : ℝ) (x : X) :
    constantTerm μ act α (fun _ => c) x = c := by
  unfold constantTerm
  rw [integral_const, probReal_univ, one_smul]
/-- Negation commutes with `constantTerm`. -/
theorem constantTerm_neg {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    (μ : ∀ α, Measure (Q α)) (act : ∀ α, Q α → X → X) (α : Δ) (φ : X → ℝ) (x : X) :
    constantTerm μ act α (-φ) x = -constantTerm μ act α φ x :=
  integral_neg fun u => φ (act α u x)
/-- Real scalar multiplication commutes with `constantTerm`. -/
theorem constantTerm_smul {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    (μ : ∀ α, Measure (Q α)) (act : ∀ α, Q α → X → X) (α : Δ) (r : ℝ) (φ : X → ℝ) (x : X) :
    constantTerm μ act α (r • φ) x = r * constantTerm μ act α φ x := by
  unfold constantTerm
  simpa [Pi.smul_apply, smul_eq_mul] using integral_const_mul r fun u => φ (act α u x)
/-- Addition commutes with `constantTerm` on fiberwise integrable functions. -/
theorem constantTerm_add {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    (μ : ∀ α, Measure (Q α)) (act : ∀ α, Q α → X → X) (α : Δ) {φ ψ : X → ℝ} {x : X}
    (hφ : Integrable (fun u => φ (act α u x)) (μ α))
    (hψ : Integrable (fun u => ψ (act α u x)) (μ α)) :
    constantTerm μ act α (φ + ψ) x = constantTerm μ act α φ x + constantTerm μ act α ψ x :=
  integral_add hφ hψ
/-- Subtraction commutes with `constantTerm` on fiberwise integrable functions. -/
theorem constantTerm_sub {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    (μ : ∀ α, Measure (Q α)) (act : ∀ α, Q α → X → X) (α : Δ) {φ ψ : X → ℝ} {x : X}
    (hφ : Integrable (fun u => φ (act α u x)) (μ α))
    (hψ : Integrable (fun u => ψ (act α u x)) (μ α)) :
    constantTerm μ act α (φ - ψ) x = constantTerm μ act α φ x - constantTerm μ act α ψ x :=
  integral_sub hφ hψ
/-- Closure of `IsCuspidalForm` under scalar multiplication. -/
theorem IsCuspidalForm.smul {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    {μ : ∀ α, Measure (Q α)} {act : ∀ α, Q α → X → X} {φ : X → ℝ}
    (hφ : IsCuspidalForm μ act φ) (r : ℝ) : IsCuspidalForm μ act (r • φ) := by
  intro α x
  rw [constantTerm_smul, hφ α x, mul_zero]
/-- Closure of `IsCuspidalForm` under addition when fiberwise integrable. -/
theorem IsCuspidalForm.add {Δ X : Type*} {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    {μ : ∀ α, Measure (Q α)} {act : ∀ α, Q α → X → X} {φ ψ : X → ℝ}
    (hφ : IsCuspidalForm μ act φ) (hψ : IsCuspidalForm μ act ψ)
    (hintφ : ∀ α x, Integrable (fun u => φ (act α u x)) (μ α))
    (hintψ : ∀ α x, Integrable (fun u => ψ (act α u x)) (μ α)) :
    IsCuspidalForm μ act (φ + ψ) := by
  intro α x
  rw [constantTerm_add μ act α (hintφ α x) (hintψ α x), hφ α x, hψ α x, add_zero]
/-- Left $Q_\alpha$-invariance of `constantTerm μ act α φ` under right-invariant $\mu_\alpha$. -/
theorem constantTerm_act_invariant {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] [∀ α, Group (Q α)] [∀ α, MeasurableMul (Q α)]
    (μ : ∀ α, Measure (Q α)) [∀ α, (μ α).IsMulRightInvariant] (act : ∀ α, Q α → X → X)
    (hassoc : ∀ α (u v : Q α) (x : X), act α u (act α v x) = act α (u * v) x)
    (α : Δ) (φ : X → ℝ) (v : Q α) (x : X) :
    constantTerm μ act α φ (act α v x) = constantTerm μ act α φ x := by
  unfold constantTerm
  rw [show (fun u => φ (act α u (act α v x))) = fun u => φ (act α (u * v) x) from
    funext fun u => congrArg φ (hassoc α u v x)]
  exact integral_mul_right_eq_self (fun u => φ (act α u x)) v
/-- Idempotence $c_\alpha(c_\alpha \varphi) = c_\alpha \varphi$ from left `act α`-invariance. -/
theorem constantTerm_idem_of_invariant {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α)) [∀ α, IsProbabilityMeasure (μ α)]
    (act : ∀ α, Q α → X → X) (α : Δ) (φ : X → ℝ)
    (hinv : ∀ (u : Q α) (x : X), constantTerm μ act α φ (act α u x) = constantTerm μ act α φ x)
    (x : X) : constantTerm μ act α (constantTerm μ act α φ) x = constantTerm μ act α φ x := by
  unfold constantTerm at *
  rw [show (fun u => ∫ w, φ (act α w (act α u x)) ∂(μ α)) = fun _ => ∫ w, φ (act α w x) ∂(μ α) from
    funext fun u => hinv u x, integral_const, probReal_univ, one_smul]
/-- Idempotence $c_\alpha(c_\alpha \varphi) = c_\alpha \varphi$ under right-invariant probability
measure $\mu_\alpha$. -/
theorem constantTerm_idem {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] [∀ α, Group (Q α)] [∀ α, MeasurableMul (Q α)]
    (μ : ∀ α, Measure (Q α)) [∀ α, IsProbabilityMeasure (μ α)]
    [∀ α, (μ α).IsMulRightInvariant] (act : ∀ α, Q α → X → X)
    (hassoc : ∀ α (u v : Q α) (x : X), act α u (act α v x) = act α (u * v) x)
    (α : Δ) (φ : X → ℝ) (x : X) :
    constantTerm μ act α (constantTerm μ act α φ) x = constantTerm μ act α φ x :=
  constantTerm_idem_of_invariant μ act α φ
    (fun u y => constantTerm_act_invariant μ act hassoc α φ u y) x
/-- Left-translation invariance $c_\alpha(y \mapsto \varphi(v \cdot y)) = c_\alpha(\varphi)$ under
left-invariant $\mu_\alpha$. -/
theorem constantTerm_left_translate {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] [∀ α, Group (Q α)] [∀ α, MeasurableMul (Q α)]
    (μ : ∀ α, Measure (Q α)) [∀ α, (μ α).IsMulLeftInvariant] (act : ∀ α, Q α → X → X)
    (hassoc : ∀ α (u v : Q α) (x : X), act α u (act α v x) = act α (u * v) x)
    (α : Δ) (φ : X → ℝ) (v : Q α) (x : X) :
    constantTerm μ act α (fun y => φ (act α v y)) x = constantTerm μ act α φ x := by
  unfold constantTerm
  rw [show (fun u => φ (act α v (act α u x))) = fun u => φ (act α (v * u) x) from
    funext fun u => congrArg φ (hassoc α v u x)]
  exact integral_mul_left_eq_self (fun u => φ (act α u x)) v
/-- Vanishing of `constantTerm` on increments $y \mapsto \varphi(v \cdot y) - \varphi(y)$. -/
theorem constantTerm_translate_sub_eq_zero {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] [∀ α, Group (Q α)] [∀ α, MeasurableMul (Q α)]
    (μ : ∀ α, Measure (Q α)) [∀ α, (μ α).IsMulLeftInvariant] (act : ∀ α, Q α → X → X)
    (hassoc : ∀ α (u v : Q α) (x : X), act α u (act α v x) = act α (u * v) x)
    (α : Δ) {φ : X → ℝ} (v : Q α) {x : X}
    (hφ : Integrable (fun u => φ (act α u x)) (μ α)) :
    constantTerm μ act α (fun y => φ (act α v y) - φ y) x = 0 := by
  have htrans : Integrable (fun u => φ (act α v (act α u x))) (μ α) := by
    rw [show (fun u => φ (act α v (act α u x))) = fun u => φ (act α (v * u) x) from
      funext fun u => congrArg φ (hassoc α v u x)]
    exact hφ.comp_mul_left v
  change constantTerm μ act α ((fun y => φ (act α v y)) - φ) x = 0
  rw [constantTerm_sub μ act α htrans hφ, constantTerm_left_translate μ act hassoc α φ v x,
    sub_self]
/-- Pointwise $L^\infty$ contraction $|c_\alpha(\varphi)(x)| \le M$ on $(Q_\alpha, \mu_\alpha)$. -/
theorem abs_constantTerm_le_of_bound {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α)) [∀ α, IsProbabilityMeasure (μ α)]
    (act : ∀ α, Q α → X → X) (α : Δ) {φ : X → ℝ} {x : X} {M : ℝ}
    (hφ : Integrable (fun u => φ (act α u x)) (μ α))
    (hbound : ∀ u : Q α, |φ (act α u x)| ≤ M) : |constantTerm μ act α φ x| ≤ M := by
  unfold constantTerm
  have hnorm : |∫ u, φ (act α u x) ∂(μ α)| ≤ ∫ u, |φ (act α u x)| ∂(μ α) := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm fun u => φ (act α u x)
  have hmono := integral_mono hφ.abs (integrable_const M) hbound
  have hconst : (∫ _ : Q α, M ∂(μ α)) = M := by rw [integral_const, probReal_univ, one_smul]
  linarith
/-- Supremum $L^\infty$ contraction $|c_\alpha(\varphi)(x)| \le \sup_{u} |\varphi(u \cdot x)|$. -/
theorem abs_constantTerm_le_sSup_range {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α)) [∀ α, IsProbabilityMeasure (μ α)]
    (act : ∀ α, Q α → X → X) (α : Δ) {φ : X → ℝ} {x : X}
    (hφ : Integrable (fun u => φ (act α u x)) (μ α))
    (hbdd : BddAbove (Set.range fun u : Q α => |φ (act α u x)|)) :
    |constantTerm μ act α φ x| ≤ sSup (Set.range fun u : Q α => |φ (act α u x)|) :=
  abs_constantTerm_le_of_bound μ act α hφ fun u => le_csSup hbdd ⟨u, rfl⟩

/-! ### 4. Harish-Chandra's fundamental difference estimate and iterated single-root decay -/
/-- Exact zero-mean identity $v = \int_{Q_0} (v - f(u))\, d\mu_0(u)$ when $\int f\, d\mu_0 = 0$. -/
theorem eq_integral_sub_of_integral_eq_zero {Q₀ : Type*} [MeasurableSpace Q₀]
    (μ₀ : Measure Q₀) [IsProbabilityMeasure μ₀] {f : Q₀ → ℝ}
    (hf : Integrable f μ₀) (hzero : ∫ u, f u ∂μ₀ = 0) (v : ℝ) :
    v = ∫ u, (v - f u) ∂μ₀ := by
  rw [integral_sub (integrable_const v) hf, integral_const, probReal_univ, one_smul, hzero,
    sub_zero]
/-- Zero-mean probability oscillation inequality $|v| \le \int_{Q_0} |f(u) - v|\, d\mu_0(u)$. -/
theorem abs_le_integral_abs_sub_of_integral_eq_zero {Q₀ : Type*} [MeasurableSpace Q₀]
    (μ₀ : Measure Q₀) [IsProbabilityMeasure μ₀] {f : Q₀ → ℝ}
    (hf : Integrable f μ₀) (hzero : ∫ u, f u ∂μ₀ = 0) (v : ℝ) :
    |v| ≤ ∫ u, |f u - v| ∂μ₀ := by
  have hv := eq_integral_sub_of_integral_eq_zero μ₀ hf hzero v
  have hnorm : |∫ u, (v - f u) ∂μ₀| ≤ ∫ u, |v - f u| ∂μ₀ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm fun u => v - f u
  rw [show (fun u => |v - f u|) = fun u => |f u - v| from funext fun u => abs_sub_comm v (f u)]
    at hnorm
  linarith [congrArg abs hv]
/-- Harish-Chandra's fundamental difference estimate (*Lecture Notes in Math.* 62, Ch. I, Sec. 4,
Lemma 8): $c_\alpha(\varphi)(x) = 0$ and $|\varphi(u \cdot x) - \varphi(x)| \le \alpha(a)^{-1} M_1$
imply $|\varphi(x)| \le \alpha(a)^{-1} M_1$. -/
theorem zero_constant_term_oscillation_bound {Δ X : Type*} {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α)) [∀ α, IsProbabilityMeasure (μ α)]
    (act : ∀ α, Q α → X → X) (α : Δ) {φ : X → ℝ} {x : X} {aα M₁ : ℝ}
    (hint : Integrable (fun u => φ (act α u x)) (μ α)) (hcusp : constantTerm μ act α φ x = 0)
    (hosc : ∀ u : Q α, |φ (act α u x) - φ x| ≤ aα⁻¹ * M₁) : |φ x| ≤ aα⁻¹ * M₁ := by
  have hbase := abs_le_integral_abs_sub_of_integral_eq_zero (μ α) hint hcusp (φ x)
  have hint_diff : Integrable (fun u => |φ (act α u x) - φ x|) (μ α) :=
    (hint.sub (integrable_const (φ x))).abs
  have hmono := integral_mono hint_diff (integrable_const (aα⁻¹ * M₁)) hosc
  have hconst : (∫ _ : Q α, aα⁻¹ * M₁ ∂(μ α)) = aα⁻¹ * M₁ := by
    rw [integral_const, probReal_univ, one_smul]
  linarith
/-- Mean-value theorem increment estimate for root conjugation $\exp(s X_\alpha) a =
a \exp(s \alpha(a)^{-1} X_\alpha)$ on $[0, 1]$. -/
theorem adjoint_scaled_increment_bound_on_unit_interval {Φ Ψ : ℝ → ℝ} {aα M₁ : ℝ}
    (ha : 0 < aα) (hM : 0 ≤ M₁)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Φ (aα⁻¹ * Ψ s) (Set.Icc 0 1) s)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, |Ψ s| ≤ M₁) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |Φ u - Φ 0| ≤ aα⁻¹ * M₁ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have hd_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖aα⁻¹ * Ψ s‖ ≤ aα⁻¹ * M₁ := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    exact mul_le_mul_of_nonneg_left (hbound s hs) (le_of_lt (inv_pos.mpr ha))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hd_bound
    (convex_Icc 0 1) h0 hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hmvt
  linarith [mul_le_mul_of_nonneg_left hu.2 (mul_nonneg (le_of_lt (inv_pos.mpr ha)) hM)]
/-- Order-shifted inductive kernel for Harish-Chandra's iterated single-root parabolic decay. -/
theorem iterated_parabolic_decay_along_simple_root_shift {Δ X : Type*} [Fintype Δ]
    {Q : Δ → Type*} [∀ β, MeasurableSpace (Q β)] (μ : ∀ β, Measure (Q β))
    [∀ β, IsProbabilityMeasure (μ β)] (F : ParabolicDecayFrame Δ)
    (act : ∀ β, Q β → X → X) (rootCoord : X → Δ → ℝ)
    (hcoord_inv : ∀ α (u : Q α) (x : X), rootCoord (act α u x) = rootCoord x)
    (α : Δ) (D : ℕ → X → ℝ) (C : ℕ → ℝ)
    (hint : ∀ m (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
      Integrable (fun u => D m (act α u x)) (μ α))
    (hcusp : ∀ m (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
      constantTerm μ act α (D m) x = 0)
    (hstep : ∀ m (x : X) (M : ℝ), InSiegelCone F.rootThreshold (rootCoord x) →
      (∀ v : Q α, |D (m + 1) (act α v x)| ≤ M) →
      ∀ u : Q α, |D m (act α u x) - D m x| ≤ (rootCoord x α)⁻¹ * M)
    (hmod : ∀ m (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
      |D m x| ≤ C m * growthEnvelope F (rootCoord x))
    (k m : ℕ) {x : X} (hx : InSiegelCone F.rootThreshold (rootCoord x)) :
    |D m x| ≤ C (m + k) * ((rootCoord x α) ^ k)⁻¹ * growthEnvelope F (rootCoord x) := by
  induction k generalizing m x with
  | zero => simpa using hmod m x hx
  | succ k ih =>
    let M : ℝ := C (m + 1 + k) * ((rootCoord x α) ^ k)⁻¹ * growthEnvelope F (rootCoord x)
    have hv_bound : ∀ v : Q α, |D (m + 1) (act α v x)| ≤ M := by
      intro v
      have hxv : InSiegelCone F.rootThreshold (rootCoord (act α v x)) := by
        rw [hcoord_inv]
        exact hx
      have hih := ih (m + 1) hxv
      rwa [hcoord_inv] at hih
    have hraw := zero_constant_term_oscillation_bound μ act α (hint m x hx) (hcusp m x hx)
      (hstep m x M hx hv_bound)
    have hidx : m + 1 + k = m + (k + 1) := by omega
    have hpow : (rootCoord x α)⁻¹ * ((rootCoord x α) ^ k)⁻¹ = ((rootCoord x α) ^ (k + 1))⁻¹ := by
      rw [pow_succ', mul_inv_rev, mul_comm]
    calc
      |D m x| ≤ (rootCoord x α)⁻¹ * M := hraw
      _ = C (m + 1 + k) * ((rootCoord x α)⁻¹ * ((rootCoord x α) ^ k)⁻¹) *
            growthEnvelope F (rootCoord x) := by
          dsimp [M]
          ring
      _ = C (m + (k + 1)) * ((rootCoord x α) ^ (k + 1))⁻¹ *
            growthEnvelope F (rootCoord x) := by rw [hidx, hpow]
/-- Harish-Chandra's iterated single-parabolic decay theorem (*Lecture Notes in Math.* 62, Ch. I,
Sec. 4, Lemma 9): $|\varphi(x)| \le C_k (\alpha(x)^k)^{-1} \prod_{\beta} \beta(x)^{g_\beta}$ for all
$k \in \mathbb{N}$ along $P_\alpha$. -/
theorem iterated_parabolic_decay_along_simple_root {Δ X : Type*} [Fintype Δ]
    {Q : Δ → Type*} [∀ β, MeasurableSpace (Q β)] (μ : ∀ β, Measure (Q β))
    [∀ β, IsProbabilityMeasure (μ β)] (F : ParabolicDecayFrame Δ)
    (act : ∀ β, Q β → X → X) (rootCoord : X → Δ → ℝ)
    (hcoord_inv : ∀ α (u : Q α) (x : X), rootCoord (act α u x) = rootCoord x)
    (α : Δ) (φ : X → ℝ) (D : ℕ → X → ℝ) (C : ℕ → ℝ) (hbase : D 0 = φ)
    (hint : ∀ m (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
      Integrable (fun u => D m (act α u x)) (μ α))
    (hcusp : ∀ m (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
      constantTerm μ act α (D m) x = 0)
    (hstep : ∀ m (x : X) (M : ℝ), InSiegelCone F.rootThreshold (rootCoord x) →
      (∀ v : Q α, |D (m + 1) (act α v x)| ≤ M) →
      ∀ u : Q α, |D m (act α u x) - D m x| ≤ (rootCoord x α)⁻¹ * M)
    (hmod : ∀ m (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
      |D m x| ≤ C m * growthEnvelope F (rootCoord x))
    (k : ℕ) {x : X} (hx : InSiegelCone F.rootThreshold (rootCoord x)) :
    |φ x| ≤ C k * ((rootCoord x α) ^ k)⁻¹ * growthEnvelope F (rootCoord x) := by
  have h0 := iterated_parabolic_decay_along_simple_root_shift μ F act rootCoord
    hcoord_inv α D C hint hcusp hstep hmod k 0 hx
  rwa [hbase, zero_add] at h0

/-! ### 5. Multi-rank maximizing-simple-root geometry and main rapid decay theorem -/
/-- Total rounded growth degree $G_{\mathrm{tot}}(F) = \sum_\beta \lceil g_\beta \rceil_+$. -/
noncomputable def totalGrowthNat {Δ : Type*} [Fintype Δ] (F : ParabolicDecayFrame Δ) : ℕ :=
  ∑ β : Δ, ⌈F.growthExponent β⌉₊
/-- Siegel-cone scaling constant $B_{\mathrm{cone}}(F) = (\min(t, 1)^{G_{\mathrm{tot}}})^{-1}$,
absorbing the $0 < t < 1$ regime on the Siegel cone. -/
noncomputable def coneGrowthScale {Δ : Type*} [Fintype Δ] (F : ParabolicDecayFrame Δ) : ℝ :=
  ((min F.rootThreshold 1) ^ totalGrowthNat F)⁻¹
/-- Strict positivity of `coneGrowthScale F` for any admissible decay frame. -/
theorem coneGrowthScale_pos {Δ : Type*} [Fintype Δ] {F : ParabolicDecayFrame Δ}
    (hF : IsAdmissibleDecayFrame F) : 0 < coneGrowthScale F :=
  inv_pos.mpr (pow_pos (lt_min hF.rootThreshold_pos zero_lt_one) (totalGrowthNat F))
/-- Selection of a maximizing simple root $\alpha_{\max} \in \Delta$ on finite nonempty $\Delta$. -/
theorem exists_maximizing_simple_root {Δ : Type*} [Finite Δ] [Nonempty Δ] (a : Δ → ℝ) :
    ∃ α_max : Δ, ∀ β : Δ, a β ≤ a α_max := by
  cases nonempty_fintype Δ
  obtain ⟨α_max, _, hmax⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  exact ⟨α_max, fun β => hmax β (Finset.mem_univ β)⟩
/-- Dominant-root majorization $\prod_{\beta} a_\beta^{g_\beta} \le
B_{\mathrm{cone}}(F) a(\alpha_{\max})^{G_{\mathrm{tot}}(F)}$ on `InSiegelCone F.rootThreshold a`. -/
theorem growthEnvelope_le_coneGrowthScale_mul_pow_max {Δ : Type*} [Fintype Δ]
    {F : ParabolicDecayFrame Δ} (hF : IsAdmissibleDecayFrame F) {a : Δ → ℝ}
    (ha : InSiegelCone F.rootThreshold a) {α_max : Δ} (hmax : ∀ β : Δ, a β ≤ a α_max) :
    growthEnvelope F a ≤ coneGrowthScale F * (a α_max) ^ totalGrowthNat F := by
  let t₀ : ℝ := min F.rootThreshold 1
  have ht₀_pos : 0 < t₀ := lt_min hF.rootThreshold_pos zero_lt_one
  have ht₀_le_one : t₀ ≤ 1 := min_le_right F.rootThreshold 1
  have ht₀_le_t : t₀ ≤ F.rootThreshold := min_le_left F.rootThreshold 1
  have hfactor : ∀ β : Δ, (a β) ^ (F.growthExponent β) ≤
      (t₀⁻¹ * a α_max) ^ ⌈F.growthExponent β⌉₊ := by
    intro β
    have ha_ge : t₀ ≤ a β := le_trans ht₀_le_t (ha β)
    have hu_ge_one : 1 ≤ t₀⁻¹ * a β := by
      rw [inv_mul_eq_div, one_le_div ht₀_pos]
      exact ha_ge
    have hu_le_umax : t₀⁻¹ * a β ≤ t₀⁻¹ * a α_max :=
      mul_le_mul_of_nonneg_left (hmax β) (le_of_lt (inv_pos.mpr ht₀_pos))
    have ht₀_rpow_le : t₀ ^ (F.growthExponent β) ≤ 1 :=
      Real.rpow_le_one (le_of_lt ht₀_pos) ht₀_le_one (hF.growthExponent_nonneg β)
    have hsplit : a β = t₀ * (t₀⁻¹ * a β) := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht₀_pos), one_mul]
    have h1 : (a β) ^ (F.growthExponent β) ≤ (t₀⁻¹ * a β) ^ (F.growthExponent β) := by
      conv_lhs => rw [hsplit]
      rw [Real.mul_rpow (le_of_lt ht₀_pos) (by positivity)]
      exact mul_le_of_le_one_left (by positivity) ht₀_rpow_le
    have h2 : (t₀⁻¹ * a β) ^ (F.growthExponent β) ≤
        (t₀⁻¹ * a β) ^ (⌈F.growthExponent β⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu_ge_one (Nat.le_ceil (F.growthExponent β))
    rw [Real.rpow_natCast] at h2
    exact le_trans h1 (le_trans h2 (pow_le_pow_left₀ (by positivity) hu_le_umax _))
  have hprod : growthEnvelope F a ≤ ∏ β : Δ, (t₀⁻¹ * a α_max) ^ ⌈F.growthExponent β⌉₊ :=
    Finset.prod_le_prod₀
      (fun β _ => le_of_lt (Real.rpow_pos_of_pos
        (ha.coord_pos hF.rootThreshold_pos β) (F.growthExponent β))) fun β _ => hfactor β
  have hrhs : (∏ β : Δ, (t₀⁻¹ * a α_max) ^ ⌈F.growthExponent β⌉₊) =
      coneGrowthScale F * (a α_max) ^ totalGrowthNat F := by
    rw [Finset.prod_pow_eq_pow_sum]
    change (t₀⁻¹ * a α_max) ^ totalGrowthNat F =
      (t₀ ^ totalGrowthNat F)⁻¹ * (a α_max) ^ totalGrowthNat F
    rw [mul_pow, inv_pow]
  linarith
/-- Homogeneous multi-root dominance (*Lecture Notes in Math.* 62, Ch. I, Sec. 4, Lemma 10):
$\prod_{\beta \in \Delta} a(\beta)^N \le a(\alpha_{\max})^{|\Delta| \cdot N}$. -/
theorem prod_pow_le_pow_card_mul_max {Δ : Type*} [Fintype Δ] (N : ℕ) {a : Δ → ℝ}
    (ha_nonneg : ∀ β : Δ, 0 ≤ a β) {α_max : Δ} (hmax : ∀ β : Δ, a β ≤ a α_max) :
    ∏ β : Δ, (a β) ^ N ≤ (a α_max) ^ (Fintype.card Δ * N) := by
  have hle : ∏ β : Δ, (a β) ^ N ≤ ∏ _ : Δ, (a α_max) ^ N :=
    Finset.prod_le_prod₀ (fun β _ => pow_nonneg (ha_nonneg β) N)
      fun β _ => pow_le_pow_left₀ (ha_nonneg β) (hmax β) N
  have hconst : (∏ _ : Δ, (a α_max) ^ N) = (a α_max) ^ (Fintype.card Δ * N) := by
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  linarith
/-- Inverse form $(a(\alpha_{\max})^{|\Delta| \cdot N})^{-1} \le \prod_{\beta} (a(\beta)^N)^{-1}$
on any positive Siegel cone. -/
theorem inv_pow_card_mul_max_le_rapidDecayEnvelope {Δ : Type*} [Fintype Δ] {t : ℝ}
    (ht : 0 < t) (N : ℕ) {a : Δ → ℝ} (ha : InSiegelCone t a) {α_max : Δ}
    (hmax : ∀ β : Δ, a β ≤ a α_max) :
    ((a α_max) ^ (Fintype.card Δ * N))⁻¹ ≤ rapidDecayEnvelope N a := by
  have hprod_pos : 0 < ∏ β : Δ, (a β) ^ N :=
    Finset.prod_pos fun β _ => pow_pos (ha.coord_pos ht β) N
  have hinv := inv_anti₀ hprod_pos (prod_pow_le_pow_card_mul_max N (ha.coord_nonneg ht) hmax)
  unfold rapidDecayEnvelope
  rwa [← Finset.prod_inv_distrib] at hinv
/-- Comparison $\prod_{\beta} (a_\beta^N)^{-1} \le (t^{-1})^{(|\Delta|-1) N} (a_\alpha^N)^{-1}$ on
`InSiegelCone t a`. -/
theorem rapidDecayEnvelope_le_scale_mul_single_root {Δ : Type*} [Fintype Δ]
    {t : ℝ} (ht : 0 < t) (N : ℕ) {a : Δ → ℝ} (ha : InSiegelCone t a) (α : Δ) :
    rapidDecayEnvelope N a ≤ (t⁻¹) ^ ((Fintype.card Δ - 1) * N) * ((a α) ^ N)⁻¹ := by
  classical
  unfold rapidDecayEnvelope
  rw [← Finset.mul_prod_erase Finset.univ (fun β => ((a β) ^ N)⁻¹) (Finset.mem_univ α)]
  have herase_le : ∏ β ∈ Finset.univ.erase α, ((a β) ^ N)⁻¹ ≤
      ∏ _ ∈ Finset.univ.erase α, (t⁻¹) ^ N := by
    refine Finset.prod_le_prod₀
      (fun β _ => le_of_lt (inv_pos.mpr (pow_pos (ha.coord_pos ht β) N))) fun β _ => ?_
    rw [← inv_pow]
    exact pow_le_pow_left₀ (le_of_lt (inv_pos.mpr (ha.coord_pos ht β))) (inv_anti₀ ht (ha β)) N
  have hconst : (∏ _ ∈ Finset.univ.erase α, (t⁻¹) ^ N) = (t⁻¹) ^ ((Fintype.card Δ - 1) * N) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ,
      ← pow_mul, mul_comm]
  rw [hconst] at herase_le
  nlinarith [inv_pos.mpr (pow_pos (ha.coord_pos ht α) N)]
/-- Unbundled unipotent differential tower across all maximal parabolics $\alpha \in \Delta$,
recording root derivatives `derivSeq` and moderate-growth constants `boundConst`. -/
structure UnipotentDerivativeTower (Δ X : Type*) where
  /-- Iterated root-derivative family $(\alpha, m) \mapsto D_{\alpha, m}$. -/
  derivSeq : Δ → ℕ → X → ℝ
  /-- Explicit moderate-growth constant $C_{\alpha, m}$ bounding $|D_{\alpha, m}|$. -/
  boundConst : Δ → ℕ → ℝ
/-- Smooth cuspidal admissibility of a `UnipotentDerivativeTower` attached to $\varphi$ across all
maximal proper standard parabolics $\alpha \in \Delta$. -/
def IsAdmissibleCuspidalTower {Δ X : Type*} [Fintype Δ] {Q : Δ → Type*}
    [∀ α, MeasurableSpace (Q α)] (F : ParabolicDecayFrame Δ) (μ : ∀ α, Measure (Q α))
    (act : ∀ α, Q α → X → X) (rootCoord : X → Δ → ℝ) (φ : X → ℝ)
    (T : UnipotentDerivativeTower Δ X) : Prop :=
  (∀ α : Δ, T.derivSeq α 0 = φ) ∧ (∀ α : Δ, ∀ m : ℕ, 0 ≤ T.boundConst α m) ∧
  (∀ α : Δ, ∀ m : ℕ, ∀ x : X, InSiegelCone F.rootThreshold (rootCoord x) →
    Integrable (fun u => T.derivSeq α m (act α u x)) (μ α) ∧
    constantTerm μ act α (T.derivSeq α m) x = 0) ∧
  (∀ α : Δ, ∀ m : ℕ, ∀ x : X, ∀ M : ℝ, InSiegelCone F.rootThreshold (rootCoord x) →
    (∀ v : Q α, |T.derivSeq α (m + 1) (act α v x)| ≤ M) →
    ∀ u : Q α, |T.derivSeq α m (act α u x) - T.derivSeq α m x| ≤ (rootCoord x α)⁻¹ * M) ∧
  (∀ α : Δ, ∀ m : ℕ, ∀ x : X, InSiegelCone F.rootThreshold (rootCoord x) →
    |T.derivSeq α m x| ≤ T.boundConst α m * growthEnvelope F (rootCoord x))
/-- Vanishing of `constantTerm` on the Siegel cone for any admissible cuspidal tower. -/
theorem constantTerm_eq_zero_of_isAdmissibleCuspidalTower {Δ X : Type*} [Fintype Δ]
    {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)] {F : ParabolicDecayFrame Δ}
    {μ : ∀ α, Measure (Q α)} {act : ∀ α, Q α → X → X} {rootCoord : X → Δ → ℝ}
    {φ : X → ℝ} {T : UnipotentDerivativeTower Δ X}
    (hT : IsAdmissibleCuspidalTower F μ act rootCoord φ T)
    (α : Δ) {x : X} (hx : InSiegelCone F.rootThreshold (rootCoord x)) :
    constantTerm μ act α φ x = 0 := by
  have h0 := (hT.2.2.1 α 0 x hx).2
  rwa [hT.1 α] at h0
/-- Uniform finite-rank maximum constant $C^\star_k = \max_{\alpha \in \Delta} C_{\alpha, k}$. -/
noncomputable def uniformTowerConst {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    (T : UnipotentDerivativeTower Δ X) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun α => T.boundConst α k
/-- `uniformTowerConst T k` dominates `T.boundConst α k` for every root $\alpha \in \Delta$. -/
theorem boundConst_le_uniformTowerConst {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    (T : UnipotentDerivativeTower Δ X) (α : Δ) (k : ℕ) :
    T.boundConst α k ≤ uniformTowerConst T k :=
  Finset.le_sup' (fun β => T.boundConst β k) (Finset.mem_univ α)
/-- Explicit degree-$N$ multi-root rapid-decay constant $B_N(F, T)$. -/
noncomputable def multiRootRapidDecayConst {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    (F : ParabolicDecayFrame Δ) (T : UnipotentDerivativeTower Δ X) (N : ℕ) : ℝ :=
  uniformTowerConst T (Fintype.card Δ * N + totalGrowthNat F) * coneGrowthScale F
/-- Explicit degree-$N$ uniform single-root rapid-decay constant $B'_N(F, T)$. -/
noncomputable def singleRootRapidDecayConst {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    (F : ParabolicDecayFrame Δ) (T : UnipotentDerivativeTower Δ X) (N : ℕ) : ℝ :=
  uniformTowerConst T (N + totalGrowthNat F) * coneGrowthScale F
private lemma dominant_root_decay_at_degree {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    {F : ParabolicDecayFrame Δ} (hF : IsAdmissibleDecayFrame F)
    {rootCoord : X → Δ → ℝ} {φ : X → ℝ} {C : Δ → ℕ → ℝ} (hC_nonneg : ∀ α k, 0 ≤ C α k)
    (hsingle : ∀ (α : Δ) (k : ℕ) (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
      |φ x| ≤ C α k * ((rootCoord x α) ^ k)⁻¹ * growthEnvelope F (rootCoord x))
    (M : ℕ) {x : X} (hx : InSiegelCone F.rootThreshold (rootCoord x)) :
    ∃ α_max : Δ, (∀ β : Δ, rootCoord x β ≤ rootCoord x α_max) ∧
      |φ x| ≤ (Finset.univ.sup' Finset.univ_nonempty
        (fun α => C α (M + totalGrowthNat F)) * coneGrowthScale F) *
          ((rootCoord x α_max) ^ M)⁻¹ := by
  let k : ℕ := M + totalGrowthNat F
  let Cstar : ℝ := Finset.univ.sup' Finset.univ_nonempty fun α => C α k
  have hCstar_nonneg : 0 ≤ Cstar := by
    obtain ⟨α₀⟩ := ‹Nonempty Δ›
    exact le_trans (hC_nonneg α₀ k) (Finset.le_sup' (fun α => C α k) (Finset.mem_univ α₀))
  obtain ⟨α_max, hmax⟩ := exists_maximizing_simple_root (rootCoord x)
  refine ⟨α_max, hmax, ?_⟩
  have hamax_pos : 0 < rootCoord x α_max := hx.coord_pos hF.rootThreshold_pos α_max
  have h1 := hsingle α_max k x hx
  have hC_le : C α_max k ≤ Cstar := Finset.le_sup' (fun α => C α k) (Finset.mem_univ α_max)
  have hg_le := growthEnvelope_le_coneGrowthScale_mul_pow_max hF hx hmax
  have hpow_pos : 0 ≤ ((rootCoord x α_max) ^ k)⁻¹ :=
    le_of_lt (inv_pos.mpr (pow_pos hamax_pos k))
  have hg_pos : 0 ≤ growthEnvelope F (rootCoord x) :=
    le_of_lt (growthEnvelope_pos hF.rootThreshold_pos hx)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hC_le hpow_pos) hg_le hg_pos
    (mul_nonneg hCstar_nonneg hpow_pos)
  have hcancel : ((rootCoord x α_max) ^ k)⁻¹ * (rootCoord x α_max) ^ totalGrowthNat F =
      ((rootCoord x α_max) ^ M)⁻¹ := by
    dsimp [k]
    rw [pow_add, mul_inv_rev, mul_comm ((rootCoord x α_max) ^ totalGrowthNat F)⁻¹,
      mul_assoc, inv_mul_cancel₀ (ne_of_gt (pow_pos hamax_pos (totalGrowthNat F))), mul_one]
  calc
    |φ x| ≤ Cstar * ((rootCoord x α_max) ^ k)⁻¹ *
          (coneGrowthScale F * (rootCoord x α_max) ^ totalGrowthNat F) := le_trans h1 h2
    _ = (Cstar * coneGrowthScale F) *
          (((rootCoord x α_max) ^ k)⁻¹ * (rootCoord x α_max) ^ totalGrowthNat F) := by ring
    _ = (Cstar * coneGrowthScale F) * ((rootCoord x α_max) ^ M)⁻¹ := by rw [hcancel]
/-- Multi-rank maximizing-simple-root synthesis from single-parabolic bounds across all $\alpha$. -/
theorem rapid_decay_of_all_simple_root_decays {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    (F : ParabolicDecayFrame Δ) (hF : IsAdmissibleDecayFrame F)
    (rootCoord : X → Δ → ℝ) (φ : X → ℝ) (C : Δ → ℕ → ℝ) (hC_nonneg : ∀ α k, 0 ≤ C α k)
    (hsingle : ∀ (α : Δ) (k : ℕ) (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
      |φ x| ≤ C α k * ((rootCoord x α) ^ k)⁻¹ * growthEnvelope F (rootCoord x)) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, InSiegelCone F.rootThreshold (rootCoord x) →
      |φ x| ≤ B * rapidDecayEnvelope N (rootCoord x) := by
  let M : ℕ := Fintype.card Δ * N
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun α => C α (M + totalGrowthNat F)) * coneGrowthScale F
  have hB_nonneg : 0 ≤ B := by
    obtain ⟨α₀⟩ := ‹Nonempty Δ›
    exact mul_nonneg (le_trans (hC_nonneg α₀ (M + totalGrowthNat F))
      (Finset.le_sup' (fun α => C α (M + totalGrowthNat F)) (Finset.mem_univ α₀)))
      (le_of_lt (coneGrowthScale_pos hF))
  refine ⟨B, hB_nonneg, fun x hx => ?_⟩
  obtain ⟨α_max, hmax, hbd⟩ := dominant_root_decay_at_degree hF hC_nonneg hsingle M hx
  exact le_trans hbd (mul_le_mul_of_nonneg_left
    (inv_pow_card_mul_max_le_rapidDecayEnvelope hF.rootThreshold_pos N hx hmax) hB_nonneg)
/-- **Gelfand--Harish-Chandra--Godement Multi-Rank Cuspidal Rapid Decay Theorem**
(*Lecture Notes in Math.* 62, Ch. I, Sec. 4, Theorem 1, and Moeglin and Waldspurger 1995,
Ch. I.2.18): every smooth cuspidal form $\varphi$ admitting an `IsAdmissibleCuspidalTower` on a
general-rank Siegel cone satisfies $|\varphi(x)| \le B_N(F, T) \prod_\alpha (\alpha(x)^N)^{-1}$. -/
theorem harish_chandra_godement_cuspidal_rapid_decay {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    [∀ α, IsProbabilityMeasure (μ α)] (F : ParabolicDecayFrame Δ) (hF : IsAdmissibleDecayFrame F)
    (act : ∀ α, Q α → X → X) (rootCoord : X → Δ → ℝ)
    (hcoord_inv : ∀ α (u : Q α) (x : X), rootCoord (act α u x) = rootCoord x)
    (φ : X → ℝ) (T : UnipotentDerivativeTower Δ X)
    (hT : IsAdmissibleCuspidalTower F μ act rootCoord φ T) (N : ℕ) :
    0 ≤ multiRootRapidDecayConst F T N ∧
      ∀ x : X, InSiegelCone F.rootThreshold (rootCoord x) →
        |φ x| ≤ multiRootRapidDecayConst F T N * rapidDecayEnvelope N (rootCoord x) := by
  have hsingle : ∀ (α : Δ) (k : ℕ) (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
      |φ x| ≤ T.boundConst α k * ((rootCoord x α) ^ k)⁻¹ * growthEnvelope F (rootCoord x) :=
    fun α k x hx => iterated_parabolic_decay_along_simple_root μ F act rootCoord hcoord_inv α φ
      (T.derivSeq α) (T.boundConst α) (hT.1 α) (fun m y hy => (hT.2.2.1 α m y hy).1)
      (fun m y hy => (hT.2.2.1 α m y hy).2) (hT.2.2.2.1 α) (hT.2.2.2.2 α) k hx
  have hB_nonneg : 0 ≤ multiRootRapidDecayConst F T N := by
    obtain ⟨α₀⟩ := ‹Nonempty Δ›
    exact mul_nonneg (le_trans (hT.2.1 α₀ (Fintype.card Δ * N + totalGrowthNat F))
      (boundConst_le_uniformTowerConst T α₀ (Fintype.card Δ * N + totalGrowthNat F)))
      (le_of_lt (coneGrowthScale_pos hF))
  refine ⟨hB_nonneg, fun x hx => ?_⟩
  obtain ⟨α_max, hmax, hbd⟩ :=
    dominant_root_decay_at_degree hF hT.2.1 hsingle (Fintype.card Δ * N) hx
  exact le_trans hbd (mul_le_mul_of_nonneg_left
    (inv_pow_card_mul_max_le_rapidDecayEnvelope hF.rootThreshold_pos N hx hmax) hB_nonneg)
/-- Simultaneous uniform single-root rapid decay $|\varphi(x)| \le B'_N(F, T) (\alpha(x)^N)^{-1}$
across all simple roots $\alpha \in \Delta$. -/
theorem harish_chandra_single_root_rapid_decay {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    [∀ α, IsProbabilityMeasure (μ α)] (F : ParabolicDecayFrame Δ) (hF : IsAdmissibleDecayFrame F)
    (act : ∀ α, Q α → X → X) (rootCoord : X → Δ → ℝ)
    (hcoord_inv : ∀ α (u : Q α) (x : X), rootCoord (act α u x) = rootCoord x)
    (φ : X → ℝ) (T : UnipotentDerivativeTower Δ X)
    (hT : IsAdmissibleCuspidalTower F μ act rootCoord φ T) (N : ℕ) :
    0 ≤ singleRootRapidDecayConst F T N ∧
      ∀ (α : Δ) (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
        |φ x| ≤ singleRootRapidDecayConst F T N * ((rootCoord x α) ^ N)⁻¹ := by
  have hsingle : ∀ (α : Δ) (k : ℕ) (x : X), InSiegelCone F.rootThreshold (rootCoord x) →
      |φ x| ≤ T.boundConst α k * ((rootCoord x α) ^ k)⁻¹ * growthEnvelope F (rootCoord x) :=
    fun α k x hx => iterated_parabolic_decay_along_simple_root μ F act rootCoord hcoord_inv α φ
      (T.derivSeq α) (T.boundConst α) (hT.1 α) (fun m y hy => (hT.2.2.1 α m y hy).1)
      (fun m y hy => (hT.2.2.1 α m y hy).2) (hT.2.2.2.1 α) (hT.2.2.2.2 α) k hx
  have hB_nonneg : 0 ≤ singleRootRapidDecayConst F T N := by
    obtain ⟨α₀⟩ := ‹Nonempty Δ›
    exact mul_nonneg (le_trans (hT.2.1 α₀ (N + totalGrowthNat F))
      (boundConst_le_uniformTowerConst T α₀ (N + totalGrowthNat F)))
      (le_of_lt (coneGrowthScale_pos hF))
  refine ⟨hB_nonneg, fun α x hx => ?_⟩
  obtain ⟨α_max, hmax, hbd⟩ := dominant_root_decay_at_degree hF hT.2.1 hsingle N hx
  have ha_pos : 0 < rootCoord x α := hx.coord_pos hF.rootThreshold_pos α
  have hinv_le : ((rootCoord x α_max) ^ N)⁻¹ ≤ ((rootCoord x α) ^ N)⁻¹ :=
    inv_anti₀ (pow_pos ha_pos N) (pow_le_pow_left₀ (le_of_lt ha_pos) (hmax α) N)
  exact le_trans hbd (mul_le_mul_of_nonneg_left hinv_le hB_nonneg)

/-! ### 6. Uniform boundedness and $L^p$-integrability ($1 \le p \le \infty$) on Siegel cones -/
private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
private lemma rpow_rapidDecayEnvelope_mul_prod {Δ : Type*} [Fintype Δ] {t : ℝ} (ht : 0 < t)
    {a : Δ → ℝ} (ha : InSiegelCone t a) {v B p : ℝ} (hv0 : 0 ≤ v) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (N : ℕ) (hbd : v ≤ B * rapidDecayEnvelope N a) (w : Δ → ℝ) :
    v ^ p * ∏ α : Δ, (a α) ^ (w α) ≤
      B ^ p * ∏ α : Δ, (a α) ^ (-(p * (N : ℝ)) + w α) := by
  have henv_pos : 0 ≤ rapidDecayEnvelope N a := Finset.prod_nonneg fun α _ =>
    le_of_lt (inv_pos.mpr (pow_pos (ha.coord_pos ht α) N))
  have hrp : v ^ p ≤ (B * rapidDecayEnvelope N a) ^ p := Real.rpow_le_rpow hv0 hbd hp
  rw [Real.mul_rpow hB henv_pos, rapidDecayEnvelope_eq_prod_rpow_neg ht N ha,
    finset_prod_rpow_nonneg Finset.univ _ (fun α _ =>
      le_of_lt (Real.rpow_pos_of_pos (ha.coord_pos ht α) (-(N : ℝ)))) p] at hrp
  have hw_pos : 0 ≤ ∏ α : Δ, (a α) ^ (w α) :=
    Finset.prod_nonneg fun α _ => le_of_lt (Real.rpow_pos_of_pos (ha.coord_pos ht α) (w α))
  calc
    v ^ p * ∏ α : Δ, (a α) ^ (w α) ≤
        (B ^ p * ∏ α : Δ, ((a α) ^ (-(N : ℝ))) ^ p) * ∏ α : Δ, (a α) ^ (w α) :=
          mul_le_mul_of_nonneg_right hrp hw_pos
    _ = B ^ p * ((∏ α : Δ, ((a α) ^ (-(N : ℝ))) ^ p) * ∏ α : Δ, (a α) ^ (w α)) := by ring
    _ = B ^ p * ∏ α : Δ, (a α) ^ (-(p * (N : ℝ)) + w α) := by
          rw [← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun α _ => ?_
          rw [← Real.rpow_mul (ha.coord_nonneg ht α), ← Real.rpow_add (ha.coord_pos ht α)]
          ring_nf
/-- Uniform $L^\infty$ boundedness of smooth cuspidal forms on general-rank Siegel cones
(Borel and Jacquet 1979, Sec. 1.8). -/
theorem cuspidal_form_bounded_on_siegel_cone {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    [∀ α, IsProbabilityMeasure (μ α)] (F : ParabolicDecayFrame Δ) (hF : IsAdmissibleDecayFrame F)
    (act : ∀ α, Q α → X → X) (rootCoord : X → Δ → ℝ)
    (hcoord_inv : ∀ α (u : Q α) (x : X), rootCoord (act α u x) = rootCoord x)
    (φ : X → ℝ) (T : UnipotentDerivativeTower Δ X)
    (hT : IsAdmissibleCuspidalTower F μ act rootCoord φ T) :
    0 ≤ multiRootRapidDecayConst F T 0 ∧
      ∀ x : X, InSiegelCone F.rootThreshold (rootCoord x) →
        |φ x| ≤ multiRootRapidDecayConst F T 0 := by
  obtain ⟨hB, hbd⟩ :=
    harish_chandra_godement_cuspidal_rapid_decay μ F hF act rootCoord hcoord_inv φ T hT 0
  exact ⟨hB, fun x hx => by simpa [rapidDecayEnvelope_zero] using hbd x hx⟩
/-- Rapid decay of $|\varphi(x)|^p \delta_{P_0}(\mathrm{rootCoord}(x))^{-1}$ for every real
$p \ge 1$ and every natural decay degree $N \in \mathbb{N}$. -/
theorem cuspidal_rpow_mul_invModularChar_rapid_decay {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    [∀ α, IsProbabilityMeasure (μ α)] (F : ParabolicDecayFrame Δ) (hF : IsAdmissibleDecayFrame F)
    (act : ∀ α, Q α → X → X) (rootCoord : X → Δ → ℝ)
    (hcoord_inv : ∀ α (u : Q α) (x : X), rootCoord (act α u x) = rootCoord x)
    (φ : X → ℝ) (T : UnipotentDerivativeTower Δ X)
    (hT : IsAdmissibleCuspidalTower F μ act rootCoord φ T)
    {p : ℝ} (hp : 1 ≤ p) (N : ℕ) {x : X} (hx : InSiegelCone F.rootThreshold (rootCoord x)) :
    |φ x| ^ p * invModularChar F (rootCoord x) ≤
      (multiRootRapidDecayConst F T N) ^ p *
        ∏ α : Δ, (rootCoord x α) ^ (-(p * (N : ℝ)) - F.modularWeight α) := by
  obtain ⟨hB, hbd⟩ :=
    harish_chandra_godement_cuspidal_rapid_decay μ F hF act rootCoord hcoord_inv φ T hT N
  have h1 := rpow_rapidDecayEnvelope_mul_prod (p := p) hF.rootThreshold_pos hx
    (abs_nonneg (φ x)) hB (by linarith) N (hbd x hx) (fun α => -F.modularWeight α)
  simpa [invModularChar, sub_eq_add_neg] using h1
/-- Product Lebesgue base measure $\bigotimes_{\alpha \in \Delta} \mathrm{volume}|_{(t, \infty)}$
on $(t, \infty)^\Delta$. -/
noncomputable def siegelConeBaseMeasure (Δ : Type*) [Fintype Δ] (t : ℝ) : Measure (Δ → ℝ) :=
  Measure.pi fun _ : Δ => volume.restrict (Set.Ioi t)
/-- Modular-weighted Siegel Haar density $\prod_{\alpha \in \Delta} a_\alpha^{-m_\alpha - 1}$ on
$(t, \infty)^\Delta$. -/
noncomputable def siegelModularDensity {Δ : Type*} [Fintype Δ] (F : ParabolicDecayFrame Δ)
    (a : Δ → ℝ) : ℝ := ∏ α : Δ, (a α) ^ (-F.modularWeight α - 1)
/-- Canonical modular-weighted Siegel-cone measure on $\Delta \to \mathbb{R}$. -/
noncomputable def siegelModularMeasure {Δ : Type*} [Fintype Δ]
    (F : ParabolicDecayFrame Δ) : Measure (Δ → ℝ) :=
  (siegelConeBaseMeasure Δ F.rootThreshold).withDensity fun a =>
    ENNReal.ofReal (siegelModularDensity F a)
/-- Almost-everywhere membership in `openSiegelConeSet t` under `siegelConeBaseMeasure Δ t`. -/
theorem ae_mem_openSiegelConeSet (Δ : Type*) [Fintype Δ] (t : ℝ) :
    ∀ᵐ a ∂(siegelConeBaseMeasure Δ t), a ∈ openSiegelConeSet t := by
  unfold siegelConeBaseMeasure openSiegelConeSet
  rw [← Measure.restrict_pi_pi (fun _ : Δ => (volume : Measure ℝ)) fun _ : Δ => Set.Ioi t]
  exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)
/-- Multi-variable product integrability of $\prod_{\alpha \in \Delta} a_\alpha^{e_\alpha}$ on
$(t, \infty)^\Delta$ whenever $t > 0$ and every $e_\alpha < -1$. -/
theorem integrable_prod_rpow_siegelConeBaseMeasure {Δ : Type*} [Fintype Δ] {t : ℝ} (ht : 0 < t)
    {e : Δ → ℝ} (he : ∀ α : Δ, e α < -1) :
    Integrable (fun a : Δ → ℝ => ∏ α : Δ, (a α) ^ (e α)) (siegelConeBaseMeasure Δ t) :=
  Integrable.fintype_prod fun α => integrableOn_Ioi_rpow_of_lt (he α) ht
/-- Finite $L^p$ Siegel-cone integrability against `invModularChar` for every real $p \ge 1$ on any
measurable function satisfying degree-$2$ rapid decay. -/
theorem integrable_rpow_mul_invModularChar_of_rapid_decay {Δ : Type*} [Fintype Δ]
    {F : ParabolicDecayFrame Δ} (hF : IsAdmissibleDecayFrame F)
    {φ : (Δ → ℝ) → ℝ} (hmeas : Measurable φ) {B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (hdecay : ∀ a : Δ → ℝ, InSiegelCone F.rootThreshold a →
      |φ a| ≤ B₂ * rapidDecayEnvelope 2 a) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun a => |φ a| ^ p * invModularChar F a)
      (siegelConeBaseMeasure Δ F.rootThreshold) := by
  have hexp : ∀ α : Δ, -(p * (2 : ℝ)) + -F.modularWeight α < -1 := fun α => by
    linarith [hF.modularWeight_nonneg α]
  have hmaj := (integrable_prod_rpow_siegelConeBaseMeasure hF.rootThreshold_pos hexp).const_mul
    (B₂ ^ p)
  have hf_meas : Measurable fun a : Δ → ℝ => |φ a| ^ p * invModularChar F a := by
    unfold invModularChar
    fun_prop
  refine hmaj.mono' hf_meas.aestronglyMeasurable ?_
  filter_upwards [ae_mem_openSiegelConeSet Δ F.rootThreshold] with a ha_open
  have ha := inSiegelCone_of_mem_openSiegelConeSet ha_open
  have hmod_pos : 0 ≤ invModularChar F a := le_of_lt (invModularChar_pos hF.rootThreshold_pos ha)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg (φ a)) p) hmod_pos)]
  exact rpow_rapidDecayEnvelope_mul_prod (p := p) hF.rootThreshold_pos ha (abs_nonneg (φ a)) hB₂
    (by linarith) 2 (hdecay a ha) (fun α => -F.modularWeight α)
/-- Full-rank $L^p$ membership (`MemLp`) on `siegelModularMeasure F` for finite $1 \le p < \infty$
(Borel and Jacquet 1979, Sec. 1.8). -/
theorem cuspidal_memLp_on_siegel_cone {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    [∀ α, IsProbabilityMeasure (μ α)] (F : ParabolicDecayFrame Δ) (hF : IsAdmissibleDecayFrame F)
    (act : ∀ α, Q α → X → X) (rootCoord : X → Δ → ℝ)
    (hcoord_inv : ∀ α (u : Q α) (x : X), rootCoord (act α u x) = rootCoord x)
    (sec : (Δ → ℝ) → X) (hsec : ∀ a, rootCoord (sec a) = a)
    (φ : X → ℝ) (hmeas : Measurable fun a => φ (sec a))
    (T : UnipotentDerivativeTower Δ X) (hT : IsAdmissibleCuspidalTower F μ act rootCoord φ T)
    {p : ℝ} (hp : 1 ≤ p) :
    MemLp (fun a => φ (sec a)) (ENNReal.ofReal p) (siegelModularMeasure F) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [← integrable_norm_rpow_iff hmeas.aestronglyMeasurable (by simp [hp_pos])
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (le_of_lt hp_pos)]
  have hdens_real : Measurable (siegelModularDensity F) := by
    unfold siegelModularDensity
    fun_prop
  have hdens_meas : Measurable fun a : Δ → ℝ => ENNReal.ofReal (siegelModularDensity F a) :=
    ENNReal.measurable_ofReal.comp hdens_real
  unfold siegelModularMeasure
  rw [integrable_withDensity_iff hdens_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  obtain ⟨hB₁, hbd₁⟩ :=
    harish_chandra_godement_cuspidal_rapid_decay μ F hF act rootCoord hcoord_inv φ T hT 1
  have hexp : ∀ α : Δ, -(p * (1 : ℝ)) + (-F.modularWeight α - 1) < -1 := fun α => by
    linarith [hF.modularWeight_nonneg α]
  have hmaj := (integrable_prod_rpow_siegelConeBaseMeasure hF.rootThreshold_pos hexp).const_mul
    ((multiRootRapidDecayConst F T 1) ^ p)
  refine hmaj.mono' ((hmeas.norm.pow_const p).mul hdens_meas.ennreal_toReal).aestronglyMeasurable
    ?_
  filter_upwards [ae_mem_openSiegelConeSet Δ F.rootThreshold] with a ha_open
  have ha := inSiegelCone_of_mem_openSiegelConeSet ha_open
  have hdens_pos : 0 ≤ siegelModularDensity F a := Finset.prod_nonneg fun α _ =>
    le_of_lt (Real.rpow_pos_of_pos (ha.coord_pos hF.rootThreshold_pos α) (-F.modularWeight α - 1))
  rw [ENNReal.toReal_ofReal hdens_pos,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hdens_pos)]
  have h1 : ‖φ (sec a)‖ ≤ multiRootRapidDecayConst F T 1 * rapidDecayEnvelope 1 a := by
    have hsec_a : InSiegelCone F.rootThreshold (rootCoord (sec a)) := by rwa [hsec]
    have hraw := hbd₁ (sec a) hsec_a
    rw [hsec] at hraw
    rwa [Real.norm_eq_abs]
  unfold siegelModularDensity
  simpa using rpow_rapidDecayEnvelope_mul_prod (p := p) hF.rootThreshold_pos ha (norm_nonneg _)
    hB₁ (le_of_lt hp_pos) 1 h1 (fun α => -F.modularWeight α - 1)
/-- Square-integrability (`MemLp ... 2`) of smooth cuspidal forms on general-rank Siegel cones. -/
theorem cuspidal_memLp_two_on_siegel_cone {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    [∀ α, IsProbabilityMeasure (μ α)] (F : ParabolicDecayFrame Δ) (hF : IsAdmissibleDecayFrame F)
    (act : ∀ α, Q α → X → X) (rootCoord : X → Δ → ℝ)
    (hcoord_inv : ∀ α (u : Q α) (x : X), rootCoord (act α u x) = rootCoord x)
    (sec : (Δ → ℝ) → X) (hsec : ∀ a, rootCoord (sec a) = a)
    (φ : X → ℝ) (hmeas : Measurable fun a => φ (sec a))
    (T : UnipotentDerivativeTower Δ X) (hT : IsAdmissibleCuspidalTower F μ act rootCoord φ T) :
    MemLp (fun a => φ (sec a)) 2 (siegelModularMeasure F) := by
  have h2 := cuspidal_memLp_on_siegel_cone μ F hF act rootCoord hcoord_inv sec hsec φ hmeas T hT
    (by norm_num : (1 : ℝ) ≤ 2)
  rwa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at h2
/-- Essential boundedness (`MemLp ... ⊤`) of smooth cuspidal forms on `siegelModularMeasure F`. -/
theorem cuspidal_memLp_top_on_siegel_cone {Δ X : Type*} [Fintype Δ] [Nonempty Δ]
    {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    [∀ α, IsProbabilityMeasure (μ α)] (F : ParabolicDecayFrame Δ) (hF : IsAdmissibleDecayFrame F)
    (act : ∀ α, Q α → X → X) (rootCoord : X → Δ → ℝ)
    (hcoord_inv : ∀ α (u : Q α) (x : X), rootCoord (act α u x) = rootCoord x)
    (sec : (Δ → ℝ) → X) (hsec : ∀ a, rootCoord (sec a) = a)
    (φ : X → ℝ) (hmeas : Measurable fun a => φ (sec a))
    (T : UnipotentDerivativeTower Δ X) (hT : IsAdmissibleCuspidalTower F μ act rootCoord φ T) :
    MemLp (fun a => φ (sec a)) ⊤ (siegelModularMeasure F) := by
  obtain ⟨_, hbd0⟩ :=
    cuspidal_form_bounded_on_siegel_cone μ F hF act rootCoord hcoord_inv φ T hT
  refine memLp_top_of_bound hmeas.aestronglyMeasurable (multiRootRapidDecayConst F T 0) ?_
  have hae_base : ∀ᵐ a ∂(siegelConeBaseMeasure Δ F.rootThreshold),
      ‖φ (sec a)‖ ≤ multiRootRapidDecayConst F T 0 := by
    filter_upwards [ae_mem_openSiegelConeSet Δ F.rootThreshold] with a ha_open
    have hsec_a : InSiegelCone F.rootThreshold (rootCoord (sec a)) := by
      rw [hsec]
      exact inSiegelCone_of_mem_openSiegelConeSet ha_open
    rw [Real.norm_eq_abs]
    exact hbd0 (sec a) hsec_a
  exact Measure.ae_le_iff_absolutelyContinuous.mp le_rfl
    ((withDensity_absolutelyContinuous _ _) hae_base)

/-! ### 7. Rank-$2$ smooth cusp-form ground towers and sharpness counterexamples -/
private lemma fin2_rev_ne (α : Fin 2) : α.rev ≠ α := by
  fin_cases α
  · decide
  · decide
private lemma three_quarters_le_sq_of_sqrt_three_div_two {y : ℝ} (hy : Real.sqrt 3 / 2 ≤ y) :
    (3 : ℝ) / 4 ≤ y ^ 2 := by
  have hmul := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2) hy 2
  have hv : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith
/-- Canonical nilmanifold probability measure family on `unitInterval` across $\Delta$. -/
noncomputable def unitNilmanifoldMeasure (Δ : Type*) : Δ → Measure unitInterval :=
  fun _ => volume
/-- Unipotent translation on $(\Delta \to \mathbb{R}) \times (\Delta \to \mathbb{R})$ shifting
the $\alpha$-th unipotent coordinate by $u \in [0, 1]$. -/
def unipotentFiberShift {Δ : Type*} [DecidableEq Δ] (α : Δ) (u : unitInterval)
    (x : (Δ → ℝ) × (Δ → ℝ)) : (Δ → ℝ) × (Δ → ℝ) :=
  (Function.update x.1 α (x.1 α + (u : ℝ)), x.2)
/-- `unipotentFiberShift` preserves the simple-root torus projection `Prod.snd`. -/
@[scoped simp] theorem snd_unipotentFiberShift {Δ : Type*} [DecidableEq Δ] (α : Δ)
    (u : unitInterval) (x : (Δ → ℝ) × (Δ → ℝ)) : (unipotentFiberShift α u x).2 = x.2 := rfl
/-- Zero-mean integral $\int_0^1 \cos(2\pi s + d)\, ds = 0$ over `unitInterval`. -/
theorem integral_unitInterval_cos_two_pi_add (d : ℝ) :
    (∫ u : unitInterval, Real.cos (2 * Real.pi * (u : ℝ) + d) ∂volume) = 0 := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    fun s => Real.cos (2 * Real.pi * s + d)]
  change (∫ s in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * s + d) ∂volume) = 0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add Real.cos (by positivity : (2 * Real.pi) ≠ 0) d,
    integral_cos, mul_zero, zero_add, mul_one, add_comm (2 * Real.pi) d,
    Real.sin_add_two_pi, sub_self, smul_zero]
/-- Zero-mean integral $\int_0^1 \sin(2\pi s + d)\, ds = 0$ over `unitInterval`. -/
theorem integral_unitInterval_sin_two_pi_add (d : ℝ) :
    (∫ u : unitInterval, Real.sin (2 * Real.pi * (u : ℝ) + d) ∂volume) = 0 := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    fun s => Real.sin (2 * Real.pi * s + d)]
  change (∫ s in Set.Icc (0 : ℝ) 1, Real.sin (2 * Real.pi * s + d) ∂volume) = 0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add Real.sin (by positivity : (2 * Real.pi) ≠ 0) d,
    integral_sin, mul_zero, zero_add, mul_one, add_comm (2 * Real.pi) d,
    Real.cos_add_two_pi, sub_self, smul_zero]
/-- Iterated $2\pi$-periodic cosine Fourier mode $(2\pi)^m \cos(2\pi t + m \pi / 2)$. -/
noncomputable def periodicCosMode (m : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ m * Real.cos (2 * Real.pi * t + (m : ℝ) * (Real.pi / 2))
/-- Iterated $2\pi$-periodic sine Fourier mode $(2\pi)^m \sin(2\pi t + m \pi / 2)$. -/
noncomputable def periodicSinMode (m : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ m * Real.sin (2 * Real.pi * t + (m : ℝ) * (Real.pi / 2))
/-- Derivative recurrence $\frac{d}{ds} \mathrm{periodicCosMode}(m, u_0 + s) =
\mathrm{periodicCosMode}(m + 1, u_0 + s)$. -/
theorem hasDerivAt_periodicCosMode_add (m : ℕ) (u₀ s : ℝ) :
    HasDerivAt (fun r => periodicCosMode m (u₀ + r))
      (periodicCosMode (m + 1) (u₀ + s)) s := by
  unfold periodicCosMode
  have hlin : HasDerivAt (fun r => 2 * Real.pi * (u₀ + r) + (m : ℝ) * (Real.pi / 2))
      (2 * Real.pi) s := by
    simpa [mul_one] using (((hasDerivAt_id s).const_add u₀).const_mul (2 * Real.pi)).add_const
      ((m : ℝ) * (Real.pi / 2))
  refine (hlin.cos.const_mul ((2 * Real.pi) ^ m)).congr_deriv ?_
  push_cast
  rw [show 2 * Real.pi * (u₀ + s) + ((m : ℝ) + 1) * (Real.pi / 2) =
      (2 * Real.pi * (u₀ + s) + (m : ℝ) * (Real.pi / 2)) + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, pow_succ]
  ring
/-- Explicit smooth rank-$2$ cusp form $\cos(2\pi u_0)\cos(2\pi u_1)\exp(-(a_0 + a_1))$. -/
noncomputable def rankTwoCosineCuspForm (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  periodicCosMode 0 (x.1 0) * periodicCosMode 0 (x.1 1) * Real.exp (-(x.2 0 + x.2 1))
/-- Explicit smooth rank-$2$ sine cusp form $\sin(2\pi u_0)\sin(2\pi u_1)\exp(-(a_0 + a_1))$. -/
noncomputable def rankTwoSineCuspForm (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  periodicSinMode 0 (x.1 0) * periodicSinMode 0 (x.1 1) * Real.exp (-(x.2 0 + x.2 1))
/-- Rank-$2$ Iwasawa unipotent-torus coordinate space $(\mathrm{Fin}\, 2 \to \mathbb{R}) \times
(\mathrm{Fin}\, 2 \to \mathbb{R})$. -/
abbrev RankTwoSiegelSpace : Type := (Fin 2 → ℝ) × (Fin 2 → ℝ)
/-- Closed rank-$2$ ground producer for `UnipotentDerivativeTower` (`rankTwoCosineCuspForm`). -/
noncomputable def rankTwoCosineExpTower : UnipotentDerivativeTower (Fin 2) RankTwoSiegelSpace :=
  { derivSeq := fun α m x =>
      (x.2 α) ^ m * periodicCosMode m (x.1 α) * periodicCosMode 0 (x.1 α.rev) *
        Real.exp (-(x.2 0 + x.2 1))
    boundConst := fun _ m => (16 / 9) * (2 * Real.pi) ^ m * (m.factorial : ℝ) }
/-- Closed rank-$2$ ground producer for `UnipotentDerivativeTower` (`rankTwoSineCuspForm`). -/
noncomputable def rankTwoSineExpTower : UnipotentDerivativeTower (Fin 2) RankTwoSiegelSpace :=
  { derivSeq := fun α m x =>
      (x.2 α) ^ m * periodicSinMode m (x.1 α) * periodicSinMode 0 (x.1 α.rev) *
        Real.exp (-(x.2 0 + x.2 1))
    boundConst := fun _ m => (16 / 9) * (2 * Real.pi) ^ m * (m.factorial : ℝ) }
/-- Non-vanishing of `rankTwoCosineCuspForm` at $(0, (1, 1))$. -/
theorem rankTwoCosineCuspForm_pos_at_one : 0 < rankTwoCosineCuspForm (0, ![1, 1]) := by
  unfold rankTwoCosineCuspForm periodicCosMode
  simp only [Pi.zero_apply, pow_zero, one_mul, mul_zero, Nat.cast_zero, zero_mul, add_zero,
    Real.cos_zero]
  exact Real.exp_pos _
/-- Admissibility of `rankTwoCosineExpTower` on `unitaryTwoTwoDecayFrame`. -/
theorem isAdmissibleCuspidalTower_rankTwoCosineExpTower :
    IsAdmissibleCuspidalTower unitaryTwoTwoDecayFrame (unitNilmanifoldMeasure (Fin 2))
      unipotentFiberShift Prod.snd rankTwoCosineCuspForm rankTwoCosineExpTower := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α
    funext x
    unfold rankTwoCosineExpTower rankTwoCosineCuspForm
    fin_cases α
    · simp [Fin.rev]
    · dsimp [Fin.rev]
      ring
  · intro _ m
    unfold rankTwoCosineExpTower
    positivity
  · intro α m x hx
    have hcont : Continuous fun u : unitInterval =>
        rankTwoCosineExpTower.derivSeq α m (unipotentFiberShift α u x) := by
      unfold rankTwoCosineExpTower periodicCosMode unipotentFiberShift
      dsimp only
      simp only [Function.update_self, Function.update_of_ne (fin2_rev_ne α)]
      fun_prop
    have hbound_int : Integrable
        (fun u : unitInterval => rankTwoCosineExpTower.derivSeq α m (unipotentFiberShift α u x))
        (unitNilmanifoldMeasure (Fin 2) α) := by
      unfold unitNilmanifoldMeasure
      have hxα : 0 ≤ (x.2 α) ^ m := pow_nonneg
        (hx.coord_nonneg isAdmissibleDecayFrame_unitaryTwoTwoDecayFrame.rootThreshold_pos α) m
      let B : ℝ := (x.2 α) ^ m * (2 * Real.pi) ^ m * Real.exp (-(x.2 0 + x.2 1))
      refine Integrable.of_mem_Icc (-B) B hcont.aemeasurable
        (Filter.Eventually.of_forall fun u => abs_le.mp ?_)
      unfold rankTwoCosineExpTower periodicCosMode unipotentFiberShift
      dsimp only
      simp only [Function.update_self, Function.update_of_ne (fin2_rev_ne α), pow_zero, one_mul,
        Nat.cast_zero, zero_mul, add_zero]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hxα, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_nonneg (by positivity)]
      let θ : ℝ := 2 * Real.pi * (x.1 α + (u : ℝ)) + (m : ℝ) * (Real.pi / 2)
      have hpr : |Real.cos θ| * |Real.cos (2 * Real.pi * x.1 α.rev)| ≤ 1 := by
        nlinarith [Real.abs_cos_le_one θ, Real.abs_cos_le_one (2 * Real.pi * x.1 α.rev),
          abs_nonneg (Real.cos θ)]
      have hlhs : (x.2 α) ^ m * ((2 * Real.pi) ^ m * |Real.cos θ|) *
          |Real.cos (2 * Real.pi * x.1 α.rev)| =
          (x.2 α) ^ m * (2 * Real.pi) ^ m *
            (|Real.cos θ| * |Real.cos (2 * Real.pi * x.1 α.rev)|) := by ring
      change (x.2 α) ^ m * ((2 * Real.pi) ^ m * |Real.cos θ|) *
        |Real.cos (2 * Real.pi * x.1 α.rev)| * Real.exp (-(x.2 0 + x.2 1)) ≤ B
      rw [hlhs]
      simpa [B] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpr (by positivity)) (le_of_lt (Real.exp_pos _))
    refine ⟨hbound_int, ?_⟩
    unfold constantTerm unitNilmanifoldMeasure rankTwoCosineExpTower periodicCosMode
      unipotentFiberShift
    dsimp only
    simp only [Function.update_self, Function.update_of_ne (fin2_rev_ne α)]
    have hfun : (fun u : unitInterval =>
        (x.2 α) ^ m * ((2 * Real.pi) ^ m *
          Real.cos (2 * Real.pi * (x.1 α + (u : ℝ)) + (m : ℝ) * (Real.pi / 2))) *
          ((2 * Real.pi) ^ 0 * Real.cos (2 * Real.pi * x.1 α.rev + (0 : ℕ) * (Real.pi / 2))) *
          Real.exp (-(x.2 0 + x.2 1))) =
        fun u : unitInterval =>
          ((x.2 α) ^ m * (2 * Real.pi) ^ m * Real.cos (2 * Real.pi * x.1 α.rev) *
            Real.exp (-(x.2 0 + x.2 1))) *
            Real.cos (2 * Real.pi * (u : ℝ) +
              (2 * Real.pi * x.1 α + (m : ℝ) * (Real.pi / 2))) := by
      funext u
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      ring_nf
    rw [hfun, integral_const_mul, integral_unitInterval_cos_two_pi_add, mul_zero]
  · intro α m x M hx hM u
    have ht_pos := isAdmissibleDecayFrame_unitaryTwoTwoDecayFrame.rootThreshold_pos
    have ha_pos : 0 < x.2 α := hx.coord_pos ht_pos α
    let Φ : ℝ → ℝ := fun s => (x.2 α) ^ m * periodicCosMode m (x.1 α + s) *
      periodicCosMode 0 (x.1 α.rev) * Real.exp (-(x.2 0 + x.2 1))
    let Ψ : ℝ → ℝ := fun s => (x.2 α) ^ (m + 1) * periodicCosMode (m + 1) (x.1 α + s) *
      periodicCosMode 0 (x.1 α.rev) * Real.exp (-(x.2 0 + x.2 1))
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Φ ((x.2 α)⁻¹ * Ψ s) (Set.Icc 0 1) s := by
      intro s _
      have h1 := (((hasDerivAt_periodicCosMode_add m (x.1 α) s).const_mul ((x.2 α) ^ m)).mul_const
        (periodicCosMode 0 (x.1 α.rev))).mul_const (Real.exp (-(x.2 0 + x.2 1)))
      refine HasDerivAt.hasDerivWithinAt ?_
      convert h1 using 1
      dsimp [Ψ]
      rw [pow_succ']
      field_simp [ne_of_gt ha_pos]
    have hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, |Ψ s| ≤ M := fun s hs => by
      simpa [Ψ, rankTwoCosineExpTower, unipotentFiberShift, Function.update_self,
        Function.update_of_ne (fin2_rev_ne α)] using hM ⟨s, hs⟩
    simpa [Φ, rankTwoCosineExpTower, unipotentFiberShift, Function.update_self,
      Function.update_of_ne (fin2_rev_ne α)] using
      adjoint_scaled_increment_bound_on_unit_interval ha_pos (le_trans (abs_nonneg _) (hM 0)) hd
        hb u.2
  · intro α m x hx
    have hge_one : 1 ≤ (16 / 9) * growthEnvelope unitaryTwoTwoDecayFrame x.2 := by
      unfold growthEnvelope unitaryTwoTwoDecayFrame
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.rpow_two]
      nlinarith [three_quarters_le_sq_of_sqrt_three_div_two (hx 0),
        three_quarters_le_sq_of_sqrt_three_div_two (hx 1)]
    have hmode : ∀ k t, |periodicCosMode k t| ≤ (2 * Real.pi) ^ k := fun k t => by
      unfold periodicCosMode
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have ht_pos := isAdmissibleDecayFrame_unitaryTwoTwoDecayFrame.rootThreshold_pos
    have ha_nn : 0 ≤ x.2 α := hx.coord_nonneg ht_pos α
    have hfac : (x.2 α) ^ m ≤ Real.exp (x.2 α) * (m.factorial : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
        (Real.pow_div_factorial_le_exp (x.2 α) ha_nn m)
    have hle_sum : x.2 α ≤ x.2 0 + x.2 1 := by
      by_cases hα : α = 0
      · rw [hα]
        linarith [hx.coord_nonneg ht_pos 1]
      · rw [Fin.eq_one_of_ne_zero α hα]
        linarith [hx.coord_nonneg ht_pos 0]
    have hexp_le : Real.exp (x.2 α) * Real.exp (-(x.2 0 + x.2 1)) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have he_bd : (x.2 α) ^ m * Real.exp (-(x.2 0 + x.2 1)) ≤ (m.factorial : ℝ) := by
      calc
        (x.2 α) ^ m * Real.exp (-(x.2 0 + x.2 1)) ≤
            (Real.exp (x.2 α) * (m.factorial : ℝ)) * Real.exp (-(x.2 0 + x.2 1)) :=
              mul_le_mul_of_nonneg_right hfac (le_of_lt (Real.exp_pos _))
        _ = (m.factorial : ℝ) * (Real.exp (x.2 α) * Real.exp (-(x.2 0 + x.2 1))) := by ring
        _ ≤ (m.factorial : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (m.factorial : ℝ) := mul_one _
    unfold rankTwoCosineExpTower
    have hxα : 0 ≤ (x.2 α) ^ m := pow_nonneg ha_nn m
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hxα, abs_of_pos (Real.exp_pos _)]
    have hm_rev : |periodicCosMode 0 (x.1 α.rev)| ≤ 1 := by simpa using hmode 0 (x.1 α.rev)
    have hprod1 : |periodicCosMode m (x.1 α)| * |periodicCosMode 0 (x.1 α.rev)| ≤
        (2 * Real.pi) ^ m := by nlinarith [hmode m (x.1 α), abs_nonneg (periodicCosMode m (x.1 α))]
    have hstep1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod1 hxα)
      (le_of_lt (Real.exp_pos (-(x.2 0 + x.2 1))))
    have hstep2 := mul_le_mul_of_nonneg_left he_bd (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ m)
    have hcomm : (x.2 α) ^ m * (2 * Real.pi) ^ m * Real.exp (-(x.2 0 + x.2 1)) =
        (2 * Real.pi) ^ m * ((x.2 α) ^ m * Real.exp (-(x.2 0 + x.2 1))) := by ring
    calc
      (x.2 α) ^ m * |periodicCosMode m (x.1 α)| * |periodicCosMode 0 (x.1 α.rev)| *
          Real.exp (-(x.2 0 + x.2 1)) =
        (x.2 α) ^ m * (|periodicCosMode m (x.1 α)| * |periodicCosMode 0 (x.1 α.rev)|) *
          Real.exp (-(x.2 0 + x.2 1)) := by ring
      _ ≤ (2 * Real.pi) ^ m * (m.factorial : ℝ) * 1 := by linarith
      _ ≤ (2 * Real.pi) ^ m * (m.factorial : ℝ) *
            ((16 / 9) * growthEnvelope unitaryTwoTwoDecayFrame x.2) :=
            mul_le_mul_of_nonneg_left hge_one (by positivity)
      _ = (16 / 9) * (2 * Real.pi) ^ m * (m.factorial : ℝ) *
            growthEnvelope unitaryTwoTwoDecayFrame x.2 := by ring
/-- Global cuspidality (`IsCuspidalForm`) of `rankTwoCosineCuspForm` across $\mathrm{Fin}\, 2$. -/
theorem isCuspidalForm_rankTwoCosineCuspForm :
    IsCuspidalForm (unitNilmanifoldMeasure (Fin 2)) unipotentFiberShift rankTwoCosineCuspForm := by
  intro α x
  rw [(isAdmissibleCuspidalTower_rankTwoCosineExpTower.1 α).symm]
  unfold constantTerm unitNilmanifoldMeasure rankTwoCosineExpTower periodicCosMode
    unipotentFiberShift
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, Function.update_self,
    Function.update_of_ne (fin2_rev_ne α)]
  have hfun : (fun u : unitInterval =>
      Real.cos (2 * Real.pi * (x.1 α + (u : ℝ))) * Real.cos (2 * Real.pi * x.1 α.rev) *
        Real.exp (-(x.2 0 + x.2 1))) = fun u : unitInterval =>
      (Real.cos (2 * Real.pi * x.1 α.rev) * Real.exp (-(x.2 0 + x.2 1))) *
        Real.cos (2 * Real.pi * (u : ℝ) + 2 * Real.pi * x.1 α) := funext fun _ => by ring_nf
  rw [hfun, integral_const_mul, integral_unitInterval_cos_two_pi_add, mul_zero]
/-- **Sharpness Counterexample 1 (Non-Cuspidal Constant / Zero-Weight Eisenstein Form)**:
$\varphi \equiv 1$ has degree-$0$ moderate growth yet $c_\alpha(1) = 1 \ne 0$, and violates
degree-$1$ rapid decay on every Siegel cone $t > 0$. -/
theorem constant_one_noncuspidal_obstruction {Δ : Type*} [Fintype Δ] [Nonempty Δ]
    {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)] (μ : ∀ α, Measure (Q α))
    [∀ α, IsProbabilityMeasure (μ α)] (act : ∀ α, Q α → (Δ → ℝ) → (Δ → ℝ)) {t : ℝ} (ht : 0 < t) :
    (∀ a : Δ → ℝ, |Function.const (Δ → ℝ) (1 : ℝ) a| ≤ 1 * rapidDecayEnvelope 0 a) ∧
    ¬ IsCuspidalForm μ act (Function.const (Δ → ℝ) (1 : ℝ)) ∧
    ∀ (α₀ : Δ) (C : ℝ), ∃ a : Δ → ℝ, InSiegelCone t a ∧ C * (a α₀)⁻¹ < |(1 : ℝ)| := by
  refine ⟨fun a => by simp [rapidDecayEnvelope_zero], fun hcusp => ?_, fun α₀ C => ?_⟩
  · have hfn : Function.const (Δ → ℝ) (1 : ℝ) = fun _ => (1 : ℝ) := rfl
    rw [hfn] at hcusp
    obtain ⟨α₀⟩ := ‹Nonempty Δ›
    linarith [constantTerm_const μ act α₀ 1 (fun _ => t), hcusp α₀ (fun _ => t)]
  · let R : ℝ := max t (max C 0 + 1)
    have hRt : t ≤ R := le_max_left t (max C 0 + 1)
    have hRC : C < R := lt_of_le_of_lt (le_max_left C 0)
      (lt_of_lt_of_le (lt_add_one (max C 0)) (le_max_right t (max C 0 + 1)))
    have hR_pos : 0 < R := lt_of_lt_of_le ht hRt
    refine ⟨fun _ => R, fun _ => hRt, ?_⟩
    rw [abs_one]
    have hlt := mul_lt_mul_of_pos_right hRC (inv_pos.mpr hR_pos)
    rwa [mul_inv_cancel₀ (ne_of_gt hR_pos)] at hlt
/-- Explicit smooth rank-$2$ partially cuspidal function
$\varphi_{\mathrm{part}}(u, a) = \cos(2\pi u_0) \cdot (a_0^2)^{-1} \cdot a_1^2$. -/
noncomputable def rankTwoPartialCuspForm (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  Real.cos (2 * Real.pi * x.1 0) * ((x.2 0) ^ 2)⁻¹ * (x.2 1) ^ 2
/-- Vanishing of the constant term of `rankTwoPartialCuspForm` along $P_0$. -/
theorem constantTerm_zero_rankTwoPartialCuspForm (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    constantTerm (unitNilmanifoldMeasure (Fin 2)) unipotentFiberShift 0
      rankTwoPartialCuspForm x = 0 := by
  unfold constantTerm unitNilmanifoldMeasure rankTwoPartialCuspForm unipotentFiberShift
  have hfun : (fun u : unitInterval =>
      Real.cos (2 * Real.pi * Function.update x.1 0 (x.1 0 + (u : ℝ)) 0) *
        ((x.2 0) ^ 2)⁻¹ * (x.2 1) ^ 2) = fun u : unitInterval =>
      (((x.2 0) ^ 2)⁻¹ * (x.2 1) ^ 2) * Real.cos (2 * Real.pi * (u : ℝ) + 2 * Real.pi * x.1 0) :=
    funext fun _ => by
      rw [Function.update_self]
      ring_nf
  rw [hfun, integral_const_mul, integral_unitInterval_cos_two_pi_add, mul_zero]
/-- Non-vanishing constant term $c_1(\varphi_{\mathrm{part}}) = \varphi_{\mathrm{part}}$. -/
@[scoped simp] theorem constantTerm_one_rankTwoPartialCuspForm (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    constantTerm (unitNilmanifoldMeasure (Fin 2)) unipotentFiberShift 1
      rankTwoPartialCuspForm x = rankTwoPartialCuspForm x := by
  unfold constantTerm unitNilmanifoldMeasure rankTwoPartialCuspForm unipotentFiberShift
  rw [show (fun u : unitInterval =>
      Real.cos (2 * Real.pi * Function.update x.1 1 (x.1 1 + (u : ℝ)) 0) *
        ((x.2 0) ^ 2)⁻¹ * (x.2 1) ^ 2) =
      fun _ : unitInterval => Real.cos (2 * Real.pi * x.1 0) * ((x.2 0) ^ 2)⁻¹ * (x.2 1) ^ 2 from
    funext fun _ => by rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)],
    integral_const, probReal_univ, one_smul]
/-- **Sharpness Counterexample 2 (Rank-$2$ Partial Cuspidality Failure on $U(2, 2)$)**:
`rankTwoPartialCuspForm` has moderate growth on the $U(2, 2)$ Siegel cone and $c_0 = 0$, yet
$c_1 \ne 0$, violating rapid decay of every degree $N \in \mathbb{N}$ along $a_0 = t, a_1 = R$. -/
theorem rank_two_partial_cuspidal_obstruction :
    let F := unitaryTwoTwoDecayFrame
    (∀ x : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      constantTerm (unitNilmanifoldMeasure (Fin 2)) unipotentFiberShift 0
        rankTwoPartialCuspForm x = 0) ∧
    constantTerm (unitNilmanifoldMeasure (Fin 2)) unipotentFiberShift 1
      rankTwoPartialCuspForm (0, ![1, 1]) = 1 ∧
    (∀ x : (Fin 2 → ℝ) × (Fin 2 → ℝ), InSiegelCone F.rootThreshold x.2 →
      |rankTwoPartialCuspForm x| ≤ (16 / 9) * growthEnvelope F x.2) ∧
    ∀ (N : ℕ) (B : ℝ), ∃ a : Fin 2 → ℝ, InSiegelCone F.rootThreshold a ∧
      B * rapidDecayEnvelope N a < |rankTwoPartialCuspForm (0, a)| := by
  refine ⟨constantTerm_zero_rankTwoPartialCuspForm, ?_, fun x hx => ?_, fun N B => ?_⟩
  · rw [constantTerm_one_rankTwoPartialCuspForm]
    norm_num [rankTwoPartialCuspForm]
  · unfold rankTwoPartialCuspForm growthEnvelope unitaryTwoTwoDecayFrame
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.rpow_two]
    have hx0_sq_pos : 0 < (x.2 0) ^ 2 := by
      linarith [three_quarters_le_sq_of_sqrt_three_div_two (hx 0)]
    have hinv4 : ((x.2 0) ^ 2)⁻¹ ≤ (16 / 9) * (x.2 0) ^ 2 :=
      (inv_le_iff_one_le_mul₀ hx0_sq_pos).mpr
        (by nlinarith [three_quarters_le_sq_of_sqrt_three_div_two (hx 0)])
    rw [abs_mul, abs_of_nonneg (sq_nonneg (x.2 1)), abs_mul, abs_of_pos (inv_pos.mpr hx0_sq_pos)]
    have hle1 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (2 * Real.pi * x.1 0))
      (le_of_lt (inv_pos.mpr hx0_sq_pos))
    nlinarith [sq_nonneg (x.2 1)]
  · let t : ℝ := unitaryTwoTwoDecayFrame.rootThreshold
    have ht_pos : 0 < t := isAdmissibleDecayFrame_unitaryTwoTwoDecayFrame.rootThreshold_pos
    let M : ℝ := max B 0 * ((t ^ N)⁻¹ + 1)
    let R : ℝ := max t (max 1 (t ^ 2 * M + 1))
    have hRt : t ≤ R := le_max_left _ _
    have hR1 : 1 ≤ R := le_trans (le_max_left 1 _) (le_max_right t _)
    have hRM : t ^ 2 * M + 1 ≤ R := le_trans (le_max_right 1 _) (le_max_right t _)
    let a : Fin 2 → ℝ := ![t, R]
    have ha_cone : InSiegelCone t a := fun i => by
      fin_cases i
      · exact le_refl t
      · exact hRt
    refine ⟨a, ha_cone, ?_⟩
    have hRN_inv_le : (R ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR1)
    have hprod_eq : rapidDecayEnvelope N a = (t ^ N)⁻¹ * (R ^ N)⁻¹ := by
      unfold rapidDecayEnvelope
      rw [Fin.prod_univ_two]
      rfl
    have hB_le : B * rapidDecayEnvelope N a ≤ M := by
      rw [hprod_eq]
      have h1 : B * ((t ^ N)⁻¹ * (R ^ N)⁻¹) ≤ max B 0 * ((t ^ N)⁻¹ * (R ^ N)⁻¹) :=
        mul_le_mul_of_nonneg_right (le_max_left B 0) (by positivity)
      have h2 : (t ^ N)⁻¹ * (R ^ N)⁻¹ ≤ (t ^ N)⁻¹ + 1 := by
        linarith [mul_le_of_le_one_right (le_of_lt (inv_pos.mpr (pow_pos ht_pos N))) hRN_inv_le]
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_max_right B 0))
    have hval : |rankTwoPartialCuspForm (0, a)| = (t ^ 2)⁻¹ * R ^ 2 := by
      unfold rankTwoPartialCuspForm
      dsimp [a]
      rw [mul_zero, Real.cos_zero, one_mul, abs_of_nonneg (by positivity)]
    rw [hval]
    have hmul := mul_lt_mul_of_pos_left (show t ^ 2 * M < R ^ 2 by nlinarith)
      (inv_pos.mpr (pow_pos ht_pos 2))
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (pow_pos ht_pos 2)), one_mul] at hmul
    linarith

/-! ### 8. Global boundedness across Borel-Harish-Chandra cuspidal Siegel covers -/
/-- Canonical `ParabolicDecayFrame` induced by a `SiegelSetReduction.SplitRootChamber` and $M$. -/
def chamberDecayFrame {Δ : Type*} (C : SiegelSetReduction.SplitRootChamber Δ) (M : ℝ) :
    ParabolicDecayFrame Δ where
  modularWeight := C.modularExponent
  growthExponent := fun α => M * C.heightExponent α
  rootThreshold := C.coneThreshold
/-- Identification between `InSiegelCone` and `SiegelSetReduction.InAcuteWeylCone`. -/
@[scoped simp] theorem inSiegelCone_iff_inAcuteWeylCone {Δ : Type*} (t : ℝ) (a : Δ → ℝ) :
    InSiegelCone t a ↔ SiegelSetReduction.InAcuteWeylCone t a := Iff.rfl
/-- Identification between `modularChar (chamberDecayFrame C M)` and `modularCharacter C`. -/
@[scoped simp] theorem modularChar_chamberDecayFrame {Δ : Type*} [Fintype Δ]
    (C : SiegelSetReduction.SplitRootChamber Δ) (M : ℝ) (a : Δ → ℝ) :
    modularChar (chamberDecayFrame C M) a = SiegelSetReduction.modularCharacter C a := rfl
/-- Admissibility of `chamberDecayFrame C M` for any admissible `SplitRootChamber` and $M \ge 0$. -/
theorem isAdmissibleDecayFrame_chamberDecayFrame {Δ : Type*}
    {C : SiegelSetReduction.SplitRootChamber Δ} (hC : SiegelSetReduction.IsAdmissibleChamber C)
    {M : ℝ} (hM : 0 ≤ M) : IsAdmissibleDecayFrame (chamberDecayFrame C M) :=
  ⟨hC.coneThreshold_pos, fun α => le_of_lt (hC.modularExponent_pos α),
    fun α => mul_nonneg hM (le_of_lt (hC.heightExponent_pos α))⟩
/-- Exact agreement $\mathcal{E}_{F_{C, M}}(a) = W_{\mathrm{dom}}(a)^M$ on the acute Weyl cone. -/
theorem growthEnvelope_chamberDecayFrame {Δ : Type*} [Fintype Δ]
    (C : SiegelSetReduction.SplitRootChamber Δ) (ht : 0 < C.coneThreshold) (M : ℝ) {a : Δ → ℝ}
    (ha : SiegelSetReduction.InAcuteWeylCone C.coneThreshold a) :
    growthEnvelope (chamberDecayFrame C M) a =
      (SiegelSetReduction.dominantTorusWeight C a) ^ M := by
  unfold growthEnvelope chamberDecayFrame
  rw [SiegelSetReduction.dominantTorusWeight_apply, finset_prod_rpow_nonneg Finset.univ _
    (fun α _ => le_of_lt (Real.rpow_pos_of_pos
      (SiegelSetReduction.torusRoot_pos_of_inAcuteWeylCone ht ha α) _)) M]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← Real.rpow_mul (le_of_lt (SiegelSetReduction.torusRoot_pos_of_inAcuteWeylCone ht ha α)),
    mul_comm]
/-- **Godement-Harish-Chandra Global Boundedness of Cusp Forms**: finite Siegel covering
$G = \Gamma \mathcal{C} \mathfrak{S}_{t, \omega}$ plus multi-rank Siegel-cone rapid decay yields a
global $L^\infty$ bound $|\varphi(g)| \le B$ across $G$. -/
theorem global_cuspidal_bounded_of_siegel_cover {G N_u Δ K : Type*} [Group G] [Norm N_u]
    [Fintype Δ] [Nonempty Δ] {Q : Δ → Type*} [∀ α, MeasurableSpace (Q α)]
    (μ : ∀ α, Measure (Q α)) [∀ α, IsProbabilityMeasure (μ α)]
    {Γ : Subgroup G} {cusps : Finset G}
    {D : SiegelSetReduction.AdelicSiegelDomain G N_u Δ K} {ωK : Set K}
    (hC : SiegelSetReduction.IsAdmissibleChamber D.chamber)
    (hcov : SiegelSetReduction.cuspidalSiegelCover Γ cusps D ωK = Set.univ)
    (act : ∀ α, Q α → SiegelSetReduction.IwasawaTriple N_u Δ K →
      SiegelSetReduction.IwasawaTriple N_u Δ K)
    (hcoord_inv : ∀ α (u : Q α) (x : SiegelSetReduction.IwasawaTriple N_u Δ K),
      (act α u x).torusRoot = x.torusRoot)
    {M : ℝ} (hM : 0 ≤ M) {φ : G → ℝ} (hinv : ∀ γ ∈ Γ, ∀ g : G, φ (γ * g) = φ g)
    (T : G → UnipotentDerivativeTower Δ (SiegelSetReduction.IwasawaTriple N_u Δ K))
    (hT : ∀ c ∈ cusps, IsAdmissibleCuspidalTower (chamberDecayFrame D.chamber M) μ act
      SiegelSetReduction.IwasawaTriple.torusRoot (fun x => φ (c * D.iwasawaMap x)) (T c)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : G, |φ g| ≤ B := by
  rcases (hcov ▸ Set.mem_univ (1 : G) :
    (1 : G) ∈ SiegelSetReduction.cuspidalSiegelCover Γ cusps D ωK) with ⟨_, _, c₀, hc₀, _, _, _⟩
  have hcusps : cusps.Nonempty := ⟨c₀, hc₀⟩
  let F := chamberDecayFrame D.chamber M
  have hF : IsAdmissibleDecayFrame F := isAdmissibleDecayFrame_chamberDecayFrame hC hM
  let B : ℝ := cusps.sup' hcusps fun c => multiRootRapidDecayConst F (T c) 0
  have hB_nonneg : 0 ≤ B := le_trans
    (cuspidal_form_bounded_on_siegel_cone μ F hF act SiegelSetReduction.IwasawaTriple.torusRoot
      hcoord_inv (fun x => φ (c₀ * D.iwasawaMap x)) (T c₀) (hT c₀ hc₀)).1
    (Finset.le_sup' (fun c => multiRootRapidDecayConst F (T c) 0) hc₀)
  refine ⟨B, hB_nonneg, fun g => ?_⟩
  rcases (hcov ▸ Set.mem_univ g : g ∈ SiegelSetReduction.cuspidalSiegelCover Γ cusps D ωK) with
    ⟨γ, hγ, c, hc, _, ⟨x, hx, rfl⟩, hg_eq⟩
  rw [hg_eq, mul_assoc, hinv γ hγ (c * D.iwasawaMap x)]
  exact le_trans ((cuspidal_form_bounded_on_siegel_cone μ F hF act
    SiegelSetReduction.IwasawaTriple.torusRoot hcoord_inv (fun y => φ (c * D.iwasawaMap y))
    (T c) (hT c hc)).2 x hx.2.1)
    (Finset.le_sup' (fun c' => multiRootRapidDecayConst F (T c') 0) hc)

end NumberTheory.Automorphic.CuspidalRapidDecay
