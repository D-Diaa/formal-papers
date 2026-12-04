module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.Mass
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Ambrosio-Kirchheim Metric Currents: Boundary, Mass, Pushforward, and Flat Norm
General-$k$ theory of Ambrosio-Kirchheim metric currents on pseudometric spaces under standard
Lean axioms, building on `PaperLib.MeasureTheory.MetricCurrent`: vector-space operations, minimal
mass measure and dual supremum characterization, weak* lower semicontinuity, boundary operator
with $\partial^2 = 0$, Lipschitz pushforward with sharp mass bound and boundary naturality, normal
currents, flat-norm semi-metric, Dirac/interval/segment currents, Stokes' theorem, and linear
homotopy bounds.
-/

namespace PaperLib.Geometry.FlowCurrentManifold
public section
open _root_.MeasureTheory PaperLib.MeasureTheory Set
open scoped ENNReal NNReal Topology
/-- Canonical $k$-dimensional Ambrosio-Kirchheim metric current carrier. -/
public abbrev MetricCurrent := PaperLib.MeasureTheory.MetricCurrent
/-- Canonical $k$-dimensional Ambrosio-Kirchheim metric differential form carrier. -/
public abbrev MetricForm := PaperLib.MeasureTheory.MetricForm
namespace MetricCurrent

section GeneralAlgebra
private lemma tendsto_sum_aux {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) (f : ι → α → β) (g : ι → β)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integrable_and_integral_sum_aux {E ι : Type*} [MeasurableSpace E] (μ : Measure E)
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ⟨his, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    exact ⟨hfn ▸ (hf a (Finset.mem_insert_self a s)).add his, by
      rw [hfn, integral_add (hf a (Finset.mem_insert_self a s)) his, heq, Finset.sum_insert ha]⟩
variable {E : Type*} [PseudoMetricSpace E]
private def zeroForm (k : ℕ) : MetricForm E k :=
    ⟨0, isBoundedLip_zero, fun _ ↦ 0, fun _ ↦ isLip_zero⟩
private def mulForm {k : ℕ} (g : E → ℝ) (hg : IsBoundedLip g) (ω : MetricForm E k) :
    MetricForm E k := ⟨fun x ↦ g x * ω.f x, hg.mul ω.hf, ω.π, ω.hπ⟩
variable [MeasurableSpace E] {k : ℕ}
private lemma mc_ext {T₁ T₂ : MetricCurrent E k} (h : ∀ ω, T₁ ω = T₂ ω) : T₁ = T₂ :=
  PaperLib.MeasureTheory.MetricCurrent.ext h
/-- Evaluation on a form with zero coefficient vanishes for every $k$-current. -/
lemma map_zero_left (T : MetricCurrent E k) {π : Fin k → E → ℝ} (hπ : ∀ i : Fin k, IsLip (π i)) :
    T ⟨0, isBoundedLip_zero, π, hπ⟩ = 0 := by
  rw [← show (⟨fun x ↦ (0 : ℝ) * (0 : E → ℝ) x, isBoundedLip_zero.smul 0, π, hπ⟩ :
      MetricForm E k) = ⟨0, isBoundedLip_zero, π, hπ⟩ from
      PaperLib.MeasureTheory.MetricForm.ext (funext fun _ ↦ by simp) rfl,
    T.map_smul_left 0 ⟨0, isBoundedLip_zero, π, hπ⟩, zero_mul]
/-- Evaluation on the canonical zero $k$-form vanishes for every $k$-current. -/
lemma apply_zero_form (T : MetricCurrent E k) :
    T (PaperLib.MeasureTheory.MetricForm.zero k) = 0 := map_zero_left T fun _ ↦ isLip_zero
/-- Linearity under subtraction in the first argument $f \in \mathrm{Lip}_b(E, \mathbb{R})$. -/
lemma map_sub_left (T : MetricCurrent E k) {f₁ f₂ : E → ℝ} (hf₁ : IsBoundedLip f₁)
    (hf₂ : IsBoundedLip f₂) {π : Fin k → E → ℝ} (hπ : ∀ i : Fin k, IsLip (π i)) :
    T ⟨fun x ↦ f₁ x - f₂ x, hf₁.sub hf₂, π, hπ⟩ = T ⟨f₁, hf₁, π, hπ⟩ - T ⟨f₂, hf₂, π, hπ⟩ := by
  rw [show (⟨fun x ↦ f₁ x - f₂ x, hf₁.sub hf₂, π, hπ⟩ : MetricForm E k) =
      ⟨fun x ↦ f₁ x + (-1 : ℝ) * f₂ x, hf₁.add (hf₂.smul (-1)), π, hπ⟩ from
      PaperLib.MeasureTheory.MetricForm.ext (funext fun _ ↦ by ring) rfl,
    T.map_add_left _ _ hf₁ (hf₂.smul (-1)) π hπ, T.map_smul_left (-1) ⟨f₂, hf₂, π, hπ⟩]; ring
/-- Evaluation vanishes whenever any Lipschitz argument $\pi_i$ is constant. -/
lemma map_const_right (T : MetricCurrent E k) (ω : MetricForm E k) (i : Fin k) (c : ℝ) :
    T ⟨ω.f, ω.hf, Function.update ω.π i (fun _ ↦ c), isLip_update ω.hπ i (isLip_const c)⟩ = 0 :=
  T.locality _ i c fun _ _ ↦ by simp
/-- Evaluation vanishes whenever any Lipschitz argument $\pi_i$ is identically zero. -/
lemma map_zero_right (T : MetricCurrent E k) (ω : MetricForm E k) (i : Fin k) :
    T ⟨ω.f, ω.hf, Function.update ω.π i 0, isLip_update ω.hπ i isLip_zero⟩ = 0 :=
  map_const_right T ω i 0
private lemma isMassDominatingMeasure_add [BorelSpace E] {L₁ L₂ : MetricForm E k → ℝ}
    {μ₁ μ₂ : Measure E} (h₁ : IsMassDominatingMeasure L₁ μ₁) (h₂ : IsMassDominatingMeasure L₂ μ₂) :
    IsMassDominatingMeasure (fun ω ↦ L₁ ω + L₂ ω) (μ₁ + μ₂) := by
  have := h₁.1; have := h₂.1; refine ⟨inferInstance, fun ω ↦ ?_⟩
  rw [integral_add_measure (integrable_abs_of_isBoundedLip μ₁ ω.hf)
    (integrable_abs_of_isBoundedLip μ₂ ω.hf), mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h₁.2 ω) (h₂.2 ω))
private lemma isMassDominatingMeasure_smul (c : ℝ) {L : MetricForm E k → ℝ} {μ : Measure E}
    (hμ : IsMassDominatingMeasure L μ) :
    IsMassDominatingMeasure (fun ω ↦ c * L ω) (ENNReal.ofReal |c| • μ) := by
  have := hμ.1; refine ⟨⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
                            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩,
    fun ω ↦ ?_⟩
  rw [abs_mul, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg c), smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hμ.2 ω) (abs_nonneg c)).trans_eq (by ring)
/-- The zero $k$-dimensional metric current. -/
def zero (k : ℕ) : MetricCurrent E k :=
  ⟨fun _ ↦ 0, fun _ _ _ _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ ↦ tendsto_const_nhds, fun _ _ _ _ ↦ rfl,
    ⟨0, isMassDominatingMeasure_zero k⟩⟩
@[simp] lemma zero_apply (ω : MetricForm E k) : (zero k : MetricCurrent E k) ω = 0 := by rfl
/-- Scalar multiple $c \cdot T$ of a $k$-dimensional metric current. -/
def smul (c : ℝ) (T : MetricCurrent E k) : MetricCurrent E k := ⟨fun ω ↦ c * T ω,
  fun f₁ f₂ hf₁ hf₂ π hπ ↦ by rw [T.map_add_left f₁ f₂ hf₁ hf₂ π hπ]; ring,
  fun a ω ↦ by rw [T.map_smul_left a ω]; ring,
  fun ω i π' hπ' ↦ by rw [T.map_add_right ω i π' hπ']; ring,
  fun a ω i ↦ by rw [T.map_smul_right a ω i]; ring,
  fun f hf πs hπs π hπ C hC ht ↦
    tendsto_const_nhds.mul (T.continuous_of_tendsto f hf πs hπs π hπ C hC ht),
  fun ω i a hloc ↦ by rw [T.locality ω i a hloc, mul_zero],
  let ⟨_, hμ⟩ := T.exists_massDominatingMeasure; ⟨_, isMassDominatingMeasure_smul c hμ⟩⟩
@[simp] lemma smul_apply (c : ℝ) (T : MetricCurrent E k) (ω : MetricForm E k) :
    smul c T ω = c * T ω := by rfl
/-- Negation $-T = (-1) \cdot T$ of a $k$-dimensional metric current. -/
def neg (T : MetricCurrent E k) : MetricCurrent E k := smul (-1) T
@[simp] lemma neg_apply (T : MetricCurrent E k) (ω : MetricForm E k) :
    neg T ω = -T ω := by change (-1 : ℝ) * T ω = -T ω; ring
lemma zero_smul (T : MetricCurrent E k) : smul 0 T = zero k := mc_ext fun _ ↦ by simp
section BorelOps
variable [BorelSpace E]
/-- Pointwise sum of two $k$-dimensional metric currents on a Borel space. -/
def add (T₁ T₂ : MetricCurrent E k) : MetricCurrent E k := ⟨fun ω ↦ T₁ ω + T₂ ω,
  fun f₁ f₂ hf₁ hf₂ π hπ ↦ by
    rw [T₁.map_add_left f₁ f₂ hf₁ hf₂ π hπ, T₂.map_add_left f₁ f₂ hf₁ hf₂ π hπ]; ring,
  fun c ω ↦ by rw [T₁.map_smul_left c ω, T₂.map_smul_left c ω]; ring,
  fun ω i π' hπ' ↦ by rw [T₁.map_add_right ω i π' hπ', T₂.map_add_right ω i π' hπ']; ring,
  fun c ω i ↦ by rw [T₁.map_smul_right c ω i, T₂.map_smul_right c ω i]; ring,
  fun f hf πs hπs π hπ C hC ht ↦ (T₁.continuous_of_tendsto f hf πs hπs π hπ C hC ht).add
    (T₂.continuous_of_tendsto f hf πs hπs π hπ C hC ht),
  fun ω i c hloc ↦ by rw [T₁.locality ω i c hloc, T₂.locality ω i c hloc, add_zero],
  let ⟨_, h₁⟩ := T₁.exists_massDominatingMeasure; let ⟨_, h₂⟩ := T₂.exists_massDominatingMeasure
  ⟨_, isMassDominatingMeasure_add h₁ h₂⟩⟩
@[simp] lemma add_apply (T₁ T₂ : MetricCurrent E k) (ω : MetricForm E k) :
    add T₁ T₂ ω = T₁ ω + T₂ ω := by rfl
/-- Difference $T_1 - T_2 = T_1 + (-T_2)$ of two $k$-dimensional metric currents. -/
def sub (T₁ T₂ : MetricCurrent E k) : MetricCurrent E k := add T₁ (neg T₂)
@[simp] lemma sub_apply (T₁ T₂ : MetricCurrent E k) (ω : MetricForm E k) :
    sub T₁ T₂ ω = T₁ ω - T₂ ω := by change T₁ ω + (-1 : ℝ) * T₂ ω = T₁ ω - T₂ ω; ring
/-- Finite sum $\sum_{i \in s} g_i$ of $k$-dimensional metric currents on a Borel space. -/
def finsetSum {ι : Type*} (s : Finset ι) (g : ι → MetricCurrent E k) : MetricCurrent E k :=
  ⟨fun ω ↦ ∑ i ∈ s, g i ω,
    fun f₁ f₂ hf₁ hf₂ π hπ ↦ by
      simp only [Finset.sum_congr rfl fun i _ ↦ (g i).map_add_left f₁ f₂ hf₁ hf₂ π hπ,
        Finset.sum_add_distrib],
    fun c ω ↦ by simp only [Finset.sum_congr rfl fun i _ ↦ (g i).map_smul_left c ω, Finset.mul_sum],
    fun ω j π' hπ' ↦ by
      simp only [Finset.sum_congr rfl fun i _ ↦ (g i).map_add_right ω j π' hπ',
        Finset.sum_add_distrib],
    fun c ω j ↦ by
      simp only [Finset.sum_congr rfl fun i _ ↦ (g i).map_smul_right c ω j, Finset.mul_sum],
    fun f hf πs hπs π hπ C hC ht ↦
      tendsto_sum_aux s _ _ fun i _ ↦ (g i).continuous_of_tendsto f hf πs hπs π hπ C hC ht,
    fun ω j c hloc ↦ Finset.sum_eq_zero fun i _ ↦ (g i).locality ω j c hloc,
    by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simpa using isMassDominatingMeasure_zero (E := E) k⟩
      | @insert a s ha ih =>
        rcases (g a).exists_massDominatingMeasure with ⟨_, hμa⟩; rcases ih with ⟨_, hμs⟩
        exact ⟨_, by simpa [Finset.sum_insert ha] using isMassDominatingMeasure_add hμa hμs⟩⟩
@[simp] lemma finsetSum_apply {ι : Type*} (s : Finset ι) (g : ι → MetricCurrent E k)
    (ω : MetricForm E k) : finsetSum s g ω = ∑ i ∈ s, g i ω := by rfl
@[simp] lemma finsetSum_empty {ι : Type*} (g : ι → MetricCurrent E k) :
    finsetSum (∅ : Finset ι) g = zero k := mc_ext fun _ ↦ by simp
lemma finsetSum_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (g : ι → MetricCurrent E k) : finsetSum (insert a s) g = add (g a) (finsetSum s g) :=
  mc_ext fun _ ↦ by simp [Finset.sum_insert ha]
@[simp] lemma zero_add (T : MetricCurrent E k) : add (zero k) T = T := mc_ext fun _ ↦ by simp
@[simp] lemma add_zero (T : MetricCurrent E k) : add T (zero k) = T := mc_ext fun _ ↦ by simp
@[simp] lemma sub_self (T : MetricCurrent E k) : sub T T = zero k := mc_ext fun _ ↦ by simp
lemma neg_sub (T₁ T₂ : MetricCurrent E k) : neg (sub T₁ T₂) = sub T₂ T₁ := mc_ext fun _ ↦ by simp
lemma sub_add_sub (T₁ T₂ T₃ : MetricCurrent E k) : add (sub T₁ T₂) (sub T₂ T₃) = sub T₁ T₃ :=
  mc_ext fun _ ↦ by simp
end BorelOps
end GeneralAlgebra
section MinimalMassAndDuality
variable {E : Type*} [PseudoMetricSpace E]
/-- A countable sequence of $k$-forms $\omega_p = (f_p, \pi_{p,1}, \dots, \pi_{p,k})$ is
admissible for the dual mass supremum if $\mathrm{Lip}(\pi_{p,i}) \le 1$ and
$\sum_{p=0}^\infty |f_p(x)| \le 1$ for all $x \in E$. -/
def IsAdmissibleMassSeqK {k : ℕ} (ωs : ℕ → MetricForm E k) : Prop :=
  (∀ p : ℕ, ∀ i : Fin k, lipConst ((ωs p).π i) ≤ 1) ∧
  (∀ x : E, (∑' p : ℕ, ENNReal.ofReal |(ωs p).f x|) ≤ 1)
private def IsAdmissibleOnK {k : ℕ} (U : Set E) (ωs : ℕ → MetricForm E k) : Prop :=
  IsAdmissibleMassSeqK ωs ∧ ∀ p x, x ∉ U → (ωs p).f x = 0
private lemma isLip_infDist (s : Set E) : IsLip (fun x : E ↦ Metric.infDist x s) :=
  ⟨1, zero_le_one, fun x y ↦ by
    rw [one_mul, abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add'.mpr Metric.infDist_le_infDist_add_dist,
      sub_le_iff_le_add'.mpr (by rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist)⟩⟩
private lemma pos_infDist_compl {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hne : Uᶜ.Nonempty) : 0 < Metric.infDist x Uᶜ :=
  lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
    (by rw [hU.isClosed_compl.closure_eq]; exact not_not.mpr hx : x ∉ closure Uᶜ)
      ((Metric.mem_closure_iff_infDist_zero hne).mpr h0.symm)
private lemma isBoundedLip_finset_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i, IsBoundedLip (f i)) : IsBoundedLip (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedLip_const 0
  | @insert a s ha ih =>
    exact (show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha) ▸ (hf a).add ih
private def scaleForm {k : ℕ} (s : Finset (Fin k)) (c : Fin k → ℝ) (ω : MetricForm E k) :
    MetricForm E k :=
  ⟨ω.f, ω.hf, fun i ↦ if i ∈ s then (fun x ↦ c i * ω.π i x) else ω.π i, fun i ↦
    if hi : i ∈ s then by simpa [hi] using (ω.hπ i).smul (c i) else by simpa [hi] using ω.hπ i⟩
private lemma isAdmissibleOnK_mul {k : ℕ} {U V : Set E} {ωs : ℕ → MetricForm E k}
    (hω : IsAdmissibleOnK U ωs) {g : E → ℝ} (hg : IsBoundedLip g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hsupp : ∀ p x, x ∉ V → g x * (ωs p).f x = 0) :
    IsAdmissibleOnK V fun p ↦ mulForm g hg (ωs p) :=
  ⟨⟨hω.1.1, fun x ↦ (tsum_le_tsum fun p ↦ ENNReal.ofReal_le_ofReal (by
    change |g x * (ωs p).f x| ≤ |(ωs p).f x|; rw [abs_mul, abs_of_nonneg (hg01 x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg01 x).2)).trans (hω.1.2 x)⟩, hsupp⟩
private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih (fun i hi ↦ hf i
      (Finset.mem_insert_of_mem hi)) (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
variable [MeasurableSpace E]
private lemma map_sum_left {k : ℕ} {ι : Type*} (T : MetricCurrent E k) (s : Finset ι)
    (f : ι → E → ℝ) (hf : ∀ i, IsBoundedLip (f i)) {π : Fin k → E → ℝ}
    (hπ : ∀ j : Fin k, IsLip (π j)) :
    T ⟨fun x ↦ ∑ i ∈ s, f i x, isBoundedLip_finset_sum s f hf, π, hπ⟩ =
      ∑ i ∈ s, T ⟨f i, hf i, π, hπ⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⟨fun x ↦ ∑ i ∈ (∅ : Finset ι), f i x, _, π, hπ⟩ : MetricForm E k) =
      ⟨0, isBoundedLip_zero, π,
        hπ⟩ from PaperLib.MeasureTheory.MetricForm.ext (funext fun _ ↦ by simp) rfl,
      map_zero_left, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [show (⟨fun x ↦ ∑ i ∈ insert a s, f i x, isBoundedLip_finset_sum (insert a s) f hf,
        π, hπ⟩ : MetricForm E k) = ⟨fun x ↦ f a x + ∑ i ∈ s, f i x,
        (hf a).add (isBoundedLip_finset_sum s f hf), π, hπ⟩ from
      PaperLib.MeasureTheory.MetricForm.ext (funext fun x ↦ Finset.sum_insert ha) rfl,
      T.map_add_left _ _ (hf a) (isBoundedLip_finset_sum s f hf) π hπ, ih, Finset.sum_insert ha]
private lemma map_smul_right_finset {k : ℕ} (T : MetricCurrent E k) (s : Finset (Fin k))
    (c : Fin k → ℝ) (ω : MetricForm E k) : T (scaleForm s c ω) = (∏ i ∈ s, c i) * T ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show scaleForm ∅ c ω = ω from
      PaperLib.MeasureTheory.MetricForm.ext rfl (by ext i x; simp [scaleForm]), Finset.prod_empty,
        one_mul]
  | @insert a s ha ih =>
    let ωs := scaleForm s c ω
    rw [show scaleForm (insert a s) c ω = ⟨ωs.f, ωs.hf, Function.update ωs.π a (fun x ↦ c a *
        ωs.π a x), isLip_update ωs.hπ a ((ωs.hπ a).smul _)⟩ from
      PaperLib.MeasureTheory.MetricForm.ext rfl (by
        ext i x; by_cases hi : i = a <;> simp [ωs, scaleForm, hi, ha]),
      T.map_smul_right (c a) ωs a, ih, Finset.prod_insert ha, mul_assoc]
private lemma abs_eval_mul_le_integral {k : ℕ} {T : MetricCurrent E k} {μ : Measure E}
    (hμ : IsMassDominatingMeasure T μ) {r : E → ℝ} (hr : IsBoundedLip r) (hr0 : ∀ x, 0 ≤ r x)
    {ω : MetricForm E k} (hπ1 : ∀ i : Fin k, lipConst (ω.π i) ≤ 1) :
    |T (mulForm r hr ω)| ≤ ∫ x, r x * |ω.f x| ∂μ :=
  ((hμ.2 (mulForm r hr ω)).trans (mul_le_of_le_one_left (integral_nonneg fun _ ↦ abs_nonneg _)
    ((prod_le_prod_nonneg Finset.univ (fun i _ ↦ lipConst_nonneg _) (fun i _ ↦ hπ1 i)).trans_eq
      (by simp)))).trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        change |r x * ω.f x| = _; rw [abs_mul, abs_of_nonneg (hr0 x)]))
private noncomputable def openDualMass {k : ℕ} (T : MetricCurrent E k) (U : Set E) : ℝ≥0∞ :=
  ⨆ (ωs : ℕ → MetricForm E k) (_ : IsAdmissibleOnK U ωs), ∑' p : ℕ, ENNReal.ofReal |T (ωs p)|
private lemma openDualMass_mono {k : ℕ} (T : MetricCurrent E k) {U V : Set E} (hUV : U ⊆ V) :
    openDualMass T U ≤ openDualMass T V :=
  iSup₂_le fun ωs hω ↦ le_iSup₂_of_le ωs ⟨hω.1, fun p x hx ↦ hω.2 p x fun h ↦ hx (hUV h)⟩ le_rfl
private lemma openDualMass_empty {k : ℕ} (T : MetricCurrent E k) : openDualMass T ∅ = 0 := by
  refine le_antisymm (iSup₂_le fun ωs hω ↦ ?_) bot_le
  have hz (p : ℕ) : T (ωs p) = 0 := by
    rw [show ωs p = ⟨0, isBoundedLip_zero, (ωs p).π, (ωs p).hπ⟩ from
      PaperLib.MeasureTheory.MetricForm.ext (funext fun x ↦ hω.2 p x (notMem_empty x)) rfl,
        map_zero_left]
  simp [hz]
private lemma openDualMass_le_of_rem [BorelSpace E] {k : ℕ} (T : MetricCurrent E k)
    {U : Set E} {M : ℝ≥0∞}
    (hstep : ∀ (ωs : ℕ → MetricForm E k) (_ : IsAdmissibleOnK U ωs) (P : ℕ) (μ₀ : Measure E)
      (_ : IsMassDominatingMeasure T μ₀), ∃ r : ℕ → E → ℝ,
        (∀ m, IsBoundedLip (r m)) ∧ (∀ m x, 0 ≤ r m x ∧ r m x ≤ 1) ∧
        (∀ p x, Filter.Tendsto (fun m ↦ r m x * |(ωs p).f x|) Filter.atTop (nhds 0)) ∧
        ∀ m, ∑ p ∈ Finset.range P, ENNReal.ofReal |T (ωs p)| ≤
          M + ∑ p ∈ Finset.range P, ENNReal.ofReal (∫ x, r m x * |(ωs p).f x| ∂μ₀)) :
    openDualMass T U ≤ M := by
  rcases T.exists_massDominatingMeasure with ⟨μ₀, hμ₀⟩; have := hμ₀.1
  refine iSup₂_le fun ωs hω ↦ ?_; rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun P ↦ ?_
  obtain ⟨r, hr_bl, hr01, hpt, hbd⟩ := hstep ωs hω P μ₀ hμ₀
  have hrem (p : ℕ) : Filter.Tendsto (fun m ↦ ∫ x,
    r m x * |(ωs p).f x| ∂μ₀) Filter.atTop (nhds 0) :=
    (show (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂μ₀ by simp) ▸ tendsto_integral_of_dominated_convergence
      (fun x ↦ |(ωs p).f x|) (fun m ↦ ((hr_bl m).continuous.measurable.mul
        (ωs p).hf.continuous.abs.measurable).aestronglyMeasurable)
      (integrable_abs_of_isBoundedLip μ₀ (ωs p).hf) (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr01 m x).1 (abs_nonneg _))]
        exact mul_le_of_le_one_left (abs_nonneg _) (hr01 m x).2)
          (Filter.Eventually.of_forall (hpt p))
  exact ge_of_tendsto (by
    simpa using tendsto_const_nhds.add (tendsto_sum_aux (Finset.range P) _
      (fun _ ↦ ENNReal.ofReal 0) fun p _ ↦
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrem p)) :
    Filter.Tendsto (fun m ↦ M + ∑ p ∈ Finset.range P,
      ENNReal.ofReal (∫ x, r m x * |(ωs p).f x| ∂μ₀)) Filter.atTop (nhds M))
    (Filter.Eventually.of_forall hbd)
private lemma openDualMass_le_measure [BorelSpace E] {k : ℕ} (T : MetricCurrent E k)
    {μ : Measure E} (hμ : IsMassDominatingMeasure T μ) {U : Set E} (hU : MeasurableSet U) :
    openDualMass T U ≤ μ U := by
  have := hμ.1; refine iSup₂_le fun ωs hω ↦ ?_
  have hterm (p : ℕ) : ENNReal.ofReal |T (ωs p)| ≤ ∫⁻ x in U, ENNReal.ofReal |(ωs p).f x| ∂μ := by
    rw [← lintegral_indicator hU, show U.indicator (fun x ↦ ENNReal.ofReal |(ωs p).f x|) =
        fun x ↦ ENNReal.ofReal |(ωs p).f x| from funext fun x ↦ by
          by_cases hx : x ∈ U <;> simp [hx, hω.2 p x],
      ← ofReal_integral_eq_lintegral_ofReal (integrable_abs_of_isBoundedLip μ (ωs p).hf)
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((hμ.2 (ωs p)).trans (mul_le_of_le_one_left
      (integral_nonneg fun _ ↦ abs_nonneg _) ((prod_le_prod_nonneg Finset.univ
        (fun i _ ↦ lipConst_nonneg _) (fun i _ ↦ hω.1.1 p i)).trans_eq (by simp))))
  exact (tsum_le_tsum hterm).trans ((lintegral_tsum fun p ↦
    ((ωs p).hf.continuous.abs.measurable.ennreal_ofReal).aemeasurable).symm.trans_le
      ((lintegral_mono fun x ↦ hω.1.2 x).trans_eq (by simp)))
private lemma openDualMass_iUnion_le [BorelSpace E] {k : ℕ} (T : MetricCurrent E k)
    (U : ℕ → Set E) (hU : ∀ n, IsOpen (U n)) :
    openDualMass T (⋃ n, U n) ≤ ∑' n, openDualMass T (U n) := by
  refine openDualMass_le_of_rem T fun ωs hω P μ₀ hμ₀ ↦ ?_
  let φ (m n : ℕ) (x : E) : ℝ :=
    if (U n)ᶜ = ∅ then 1 else min 1 ((m : ℝ) * Metric.infDist x (U n)ᶜ)
  have hφ01 (m n : ℕ) (x : E) : 0 ≤ φ m n x ∧ φ m n x ≤ 1 := by
    dsimp [φ]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg),
        min_le_left _ _⟩
  have hφ_bl (m n : ℕ) : IsBoundedLip (φ m n) := by
    dsimp [φ]; split_ifs
    · exact isBoundedLip_const 1
    · exact ⟨(isLip_const 1).min ((isLip_infDist _).smul (m : ℝ)), 1, zero_le_one, fun x ↦ by
        rw [abs_of_nonneg (le_min zero_le_one
          (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg))]; exact min_le_left _ _⟩
  let rem (m M : ℕ) (x : E) : ℝ := ∏ j ∈ Finset.range M, (1 - φ m j x)
  let ψ (m n : ℕ) (x : E) : ℝ := φ m n x * rem m n x
  have hrem01 (m M : ℕ) (x : E) : 0 ≤ rem m M x ∧ rem m M x ≤ 1 := by
    induction M with
    | zero => simp [rem]
    | succ M ih =>
      simp only [rem, Finset.prod_range_succ] at ih ⊢
      exact ⟨mul_nonneg ih.1 (by linarith [(hφ01 m M x).2]),
        (mul_le_mul ih.2 (by linarith [(hφ01 m M x).1]) (by linarith [(hφ01 m M x).2])
          zero_le_one).trans_eq (mul_one 1)⟩
  have hrem_bl (m M : ℕ) : IsBoundedLip (rem m M) := by
    induction M with
    | zero => simpa [rem] using isBoundedLip_const (1 : ℝ)
    | succ M ih =>
      exact (show rem m (M + 1) = fun x ↦ rem m M x * (1 - φ m M x) from
        funext fun x ↦ Finset.prod_range_succ _ M) ▸ ih.mul ((isBoundedLip_const 1).sub (hφ_bl m M))
  have hψ_bl (m n : ℕ) : IsBoundedLip (ψ m n) := (hφ_bl m n).mul (hrem_bl m n)
  have hψ01 (m n : ℕ) (x : E) : 0 ≤ ψ m n x ∧ ψ m n x ≤ 1 :=
    ⟨mul_nonneg (hφ01 m n x).1 (hrem01 m n x).1,
     (mul_le_mul (hφ01 m n x).2 (hrem01 m n x).2 (hrem01 m n x).1 zero_le_one).trans_eq (mul_one 1)⟩
  have htele (m M : ℕ) (x : E) : (∑ n ∈ Finset.range M, ψ m n x) + rem m M x = 1 := by
    induction M with
    | zero => simp [rem]
    | succ M ih =>
      rw [Finset.sum_range_succ, show rem m (M + 1) x = rem m M x * (1 - φ m M x) from
        Finset.prod_range_succ _ M]; dsimp [ψ]; linarith
  refine ⟨fun m ↦ rem m m, fun m ↦ hrem_bl m m, fun m x ↦ hrem01 m m x, fun p x ↦ ?_, fun m ↦ ?_⟩
  · by_cases hx : x ∈ ⋃ n, U n
    · obtain ⟨n₀, hxn₀⟩ := mem_iUnion.mp hx; by_cases hemp : (U n₀)ᶜ = ∅
      · refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun m hm ↦ ?_
        have hrem0 : rem m m x = 0 := Finset.prod_eq_zero (i := n₀)
          (Finset.mem_range.mpr (by omega)) (by simp [φ, compl_empty_iff.mp hemp])
        change rem m m x * |(ωs p).f x| = 0; rw [hrem0, zero_mul]
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x (U n₀)ᶜ)
        refine tendsto_atTop_of_eventually_const (i₀ := max (n₀ + 1) N) fun m hm ↦ ?_
        have hge : 1 ≤ (m : ℝ) * Metric.infDist x (U n₀)ᶜ :=
          ((div_lt_iff₀ (pos_infDist_compl (hU n₀) hxn₀ (Set.nonempty_iff_ne_empty.mpr hemp))).mp
            (hN.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hm)))).le
        have hrem0 : rem m m x = 0 := Finset.prod_eq_zero (i := n₀)
          (Finset.mem_range.mpr (by omega)) (by simp [φ, min_eq_left hge])
        change rem m m x * |(ωs p).f x| = 0; rw [hrem0, zero_mul]
    · simp [hω.2 p x hx]
  · have hp_split (p : ℕ) : ENNReal.ofReal |T (ωs p)| ≤
        (∑ n ∈ Finset.range m, ENNReal.ofReal |T (mulForm (ψ m n) (hψ_bl m n) (ωs p))|) +
        ENNReal.ofReal (∫ x, rem m m x * |(ωs p).f x| ∂μ₀) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), ← ENNReal.ofReal_add
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (integral_nonneg fun x ↦ mul_nonneg (hrem01 m m x).1 (abs_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsplit : T (ωs p) =
          (∑ n ∈ Finset.range m, T (mulForm (ψ m n) (hψ_bl m n) (ωs p))) +
          T (mulForm (rem m m) (hrem_bl m m) (ωs p)) := by
        have hform : ωs p = ⟨fun x ↦ (∑ n ∈ Finset.range m, ψ m n x * (ωs p).f x) +
            rem m m x * (ωs p).f x, (isBoundedLip_finset_sum _ _ fun n ↦
              (hψ_bl m n).mul (ωs p).hf).add ((hrem_bl m m).mul (ωs p).hf), (ωs p).π, (ωs p).hπ⟩ :=
          PaperLib.MeasureTheory.MetricForm.ext (funext fun x ↦ by
            dsimp only; rw [← Finset.sum_mul, ← add_mul, htele m m x, one_mul]) rfl
        conv_lhs => rw [hform]
        rw [T.map_add_left _ _ (isBoundedLip_finset_sum _ _ fun n ↦ (hψ_bl m n).mul (ωs p).hf)
          ((hrem_bl m m).mul (ωs p).hf) (ωs p).π (ωs p).hπ,
          map_sum_left T (Finset.range m) (fun n x ↦ ψ m n x * (ωs p).f x)
            (fun n ↦ (hψ_bl m n).mul (ωs p).hf) (ωs p).hπ]
        rfl
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
        (abs_eval_mul_le_integral hμ₀ (hrem_bl m m) (fun x ↦ (hrem01 m m x).1) (hω.1.1 p)))
    refine (Finset.sum_le_sum fun p _ ↦ hp_split p).trans ?_; rw [Finset.sum_add_distrib,
      Finset.sum_comm]
    refine add_le_add ((Finset.sum_le_sum fun n _ ↦ (sum_le_tsum _).trans (le_iSup₂_of_le _
      (isAdmissibleOnK_mul hω (hψ_bl m n) (hψ01 m n) fun p x hx ↦ by
        simp [ψ, show φ m n x = 0 by
          dsimp only [φ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩),
            Metric.infDist_zero_of_mem hx, mul_zero, min_eq_right zero_le_one]])
      le_rfl)).trans (sum_le_tsum _)) le_rfl
private lemma interleave_range_sum_eq (f g : ℕ → ℝ≥0∞) (K : ℕ) :
    ∑ r ∈ Finset.range (2 * K), (if r % 2 = 0 then f (r / 2) else g (r / 2)) =
      (∑ p ∈ Finset.range K, f p) + ∑ q ∈ Finset.range K, g q := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2),
      show (2 * K + 1) % 2 ≠ 0 by omega, show (2 * K + 1) / 2 = K by omega]; ring
private lemma openDualMass_union_disjoint_ge {k : ℕ} (T : MetricCurrent E k)
    {U V : Set E} (hd : Disjoint U V) :
    openDualMass T U + openDualMass T V ≤ openDualMass T (U ∪ V) := by
  have hpair (ωs ηs : ℕ → MetricForm E k) (hω : IsAdmissibleOnK U ωs) (hη : IsAdmissibleOnK V ηs) :
      (∑' p, ENNReal.ofReal |T (ωs p)|) + (∑' q, ENNReal.ofReal |T (ηs q)|) ≤
        openDualMass T (U ∪ V) := by
    let ζ (r : ℕ) : MetricForm E k := if r % 2 = 0 then ωs (r / 2) else ηs (r / 2)
    have hζ_adm : IsAdmissibleOnK (U ∪ V) ζ := by
      refine ⟨⟨fun r i ↦ if h : r % 2 = 0 then by simpa [ζ, h] using hω.1.1 _ i
          else by simpa [ζ, h] using hη.1.1 _ i, fun x ↦ ?_⟩,
        fun r x hx ↦ if h : r % 2 = 0 then by simpa [ζ, h] using hω.2 _ x fun hu ↦ hx (Or.inl hu)
          else by simpa [ζ, h] using hη.2 _ x fun hv ↦ hx (Or.inr hv)⟩
      rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
      have hle2 : ∑ r ∈ Finset.range N, ENNReal.ofReal |(ζ r).f x| ≤
          (∑ p ∈ Finset.range N, ENNReal.ofReal |(ωs p).f x|) +
          ∑ q ∈ Finset.range N, ENNReal.ofReal |(ηs q).f x| := by
        rw [← interleave_range_sum_eq]
        exact (Finset.sum_congr rfl fun r _ ↦ by dsimp [ζ]; split_ifs <;> rfl).trans_le
          (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
      by_cases hxU : x ∈ U
      · rw [show ∑ q ∈ Finset.range N, ENNReal.ofReal |(ηs q).f x| = 0 from
          Finset.sum_eq_zero fun q _ ↦ by rw [hη.2 q x fun h ↦ hd.le_bot ⟨hxU, h⟩]; simp,
          _root_.add_zero] at hle2; exact hle2.trans ((sum_le_tsum _).trans (hω.1.2 x))
      · rw [show ∑ p ∈ Finset.range N, ENNReal.ofReal |(ωs p).f x| = 0 from
          Finset.sum_eq_zero fun p _ ↦ by rw [hω.2 p x hxU]; simp, _root_.zero_add] at hle2
        exact hle2.trans ((sum_le_tsum _).trans (hη.1.2 x))
    refine le_trans ?_ (le_iSup₂_of_le ζ hζ_adm le_rfl)
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_add]
    refine iSup_le fun M ↦ ?_; rw [ENNReal.add_iSup]; refine iSup_le fun N ↦ ?_
    let K := max M N
    have hsplit : ∑ r ∈ Finset.range (2 * K), ENNReal.ofReal |T (ζ r)| =
        (∑ p ∈ Finset.range K, ENNReal.ofReal |T (ωs p)|) +
        ∑ q ∈ Finset.range K, ENNReal.ofReal |T (ηs q)| := by
      simpa only [show ∀ r, ENNReal.ofReal |T (ζ r)| = if r % 2 = 0 then
          ENNReal.ofReal |T (ωs (r / 2))| else ENNReal.ofReal |T (ηs (r / 2))| from
        fun r ↦ by dsimp [ζ]; split_ifs <;> rfl] using interleave_range_sum_eq
          (fun p ↦ ENNReal.ofReal |T (ωs p)|) (fun q ↦ ENNReal.ofReal |T (ηs q)|) K
    exact (add_le_add (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left M N)))
      (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right M N)))).trans
      (hsplit.symm.trans_le (sum_le_tsum _))
  have hzero (W : Set E) : Nonempty {ωs // IsAdmissibleOnK W ωs} :=
    ⟨⟨fun _ ↦ zeroForm k, ⟨fun _ _ ↦ by simp [zeroForm, lipConst_zero],
      fun _ ↦ by simp [zeroForm]⟩, fun _ _ _ ↦ rfl⟩⟩
  have := hzero U; have := hzero V
  have heq (W : Set E) : openDualMass T W =
      ⨆ x : {ωs // IsAdmissibleOnK W ωs}, ∑' p, ENNReal.ofReal |T (x.1 p)| :=
    le_antisymm (iSup₂_le fun ωs hω ↦ le_iSup (fun x : {ωs // IsAdmissibleOnK W ωs} ↦
      ∑' p, ENNReal.ofReal |T (x.1 p)|) ⟨ωs, hω⟩) (iSup_le fun x ↦ le_iSup₂_of_le x.1 x.2 le_rfl)
  rw [heq U, heq V, ENNReal.iSup_add]; refine iSup_le fun x ↦ ?_
  rw [ENNReal.add_iSup]; exact iSup_le fun y ↦ hpair x.1 y.1 x.2 y.2
section DualMeasure
variable [BorelSpace E] {k : ℕ}
private noncomputable def dualOuterMeasure (T : MetricCurrent E k) : OuterMeasure E where
  measureOf A := ⨅ (U : Set E) (_ : IsOpen U ∧ A ⊆ U), openDualMass T U
  empty := le_antisymm (iInf₂_le_of_le ∅ ⟨isOpen_empty,
    Subset.rfl⟩ (openDualMass_empty T).le) bot_le
  mono {_ _} hAB := le_iInf₂ fun U ⟨hU, hBU⟩ ↦ iInf₂_le_of_le U ⟨hU, hAB.trans hBU⟩ le_rfl
  iUnion_nat s _ := by
    by_cases htop : (∑' n, ⨅ (U : Set E) (_ : IsOpen U ∧ s n ⊆ U), openDualMass T U) = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hex (n : ℕ) : ∃ U : Set E, IsOpen U ∧ s n ⊆ U ∧ openDualMass T U ≤
          (⨅ (V : Set E) (_ : IsOpen V ∧ s n ⊆ V), openDualMass T V) +
            (ε : ℝ≥0∞) / 2 ^ (n + 1) := by
        have hlt := ENNReal.lt_add_right (ne_top_of_le_ne_top htop (le_tsum (fun m ↦
          ⨅ (V : Set E) (_ : IsOpen V ∧ s m ⊆ V), openDualMass T V) n))
          (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne')
            (ENNReal.pow_ne_top (n := n + 1) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).ne'
        obtain ⟨U, h1⟩ := iInf_lt_iff.mp hlt; obtain ⟨⟨hU, hsU⟩, h2⟩ := iInf_lt_iff.mp h1
        exact ⟨U, hU, hsU, h2.le⟩
      choose U hU hsU hUle using hex
      have hgeom : (∑' n : ℕ, (ε : ℝ≥0∞) / 2 ^ (n + 1)) = (ε : ℝ≥0∞) := by
        simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_left, ENNReal.inv_pow, pow_succ',
          ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.sub_eq_of_eq_add
            (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ ⊤) ENNReal.inv_two_add_inv_two.symm,
          ENNReal.mul_inv_cancel (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0) (by norm_num), mul_one]
      exact (iInf₂_le_of_le (⋃ n, U n) ⟨isOpen_iUnion hU, iUnion_mono hsU⟩ le_rfl).trans
        ((openDualMass_iUnion_le T U hU).trans
          ((tsum_le_tsum hUle).trans_eq (by rw [tsum_add, hgeom])))
private lemma dualOuterMeasure_apply (T : MetricCurrent E k) (A : Set E) :
    dualOuterMeasure T A = ⨅ (U : Set E) (_ : IsOpen U ∧ A ⊆ U), openDualMass T U := by
  simp [dualOuterMeasure]
private lemma dualOuterMeasure_apply_isOpen (T : MetricCurrent E k) {U : Set E} (hU : IsOpen U) :
    dualOuterMeasure T U = openDualMass T U := by
  rw [dualOuterMeasure_apply]; exact le_antisymm (iInf₂_le_of_le U ⟨hU, Subset.rfl⟩ le_rfl)
    (le_iInf₂ fun _ ⟨_, hsub⟩ ↦ openDualMass_mono T hsub)
private lemma dualOuterMeasure_borel_le_caratheodory (T : MetricCurrent E k) :
    borel E ≤ (dualOuterMeasure T).caratheodory := by
  refine MeasurableSpace.generateFrom_le fun U hU ↦
    (dualOuterMeasure T).isCaratheodory_iff_le.mpr fun s ↦ ?_
  rcases Uᶜ.eq_empty_or_nonempty with hemp | hne
  · rw [compl_empty_iff.mp hemp]; simp
  · rw [dualOuterMeasure_apply T s]; refine le_iInf₂ fun W ⟨hW, hsW⟩ ↦ ?_
    let Un (n : ℕ) : Set E := W ∩ {x : E | ((n : ℝ) + 1)⁻¹ < Metric.infDist x Uᶜ}
    let Vn (n : ℕ) : Set E := W ∩ {x : E | Metric.infDist x Uᶜ < (2 * ((n : ℝ) + 1))⁻¹}
    have hstep (n : ℕ) : openDualMass T (Un n) + dualOuterMeasure T (s \ U) ≤ openDualMass T W := by
      have hV_le : dualOuterMeasure T (s \ U) ≤ openDualMass T (Vn n) :=
        (dualOuterMeasure_apply T _).trans_le (iInf₂_le_of_le (Vn n)
          ⟨hW.inter (isOpen_lt (Metric.continuous_infDist_pt Uᶜ) continuous_const),
            fun x ⟨hxs, hxU⟩ ↦ ⟨hsW hxs, by
              change Metric.infDist x Uᶜ < _
              rw [Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hxU)]; positivity⟩⟩ le_rfl)
      have hdisj : Disjoint (Un n) (Vn n) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
        have hlt : (2 * ((n : ℝ) + 1))⁻¹ < ((n : ℝ) + 1)⁻¹ :=
          inv_strictAnti₀ (by positivity) (by linarith : ((n : ℝ) + 1) < 2 * ((n : ℝ) + 1))
        exact absurd (lt_trans h2.2 (lt_trans hlt h1.2)) (lt_irrefl _)
      exact (add_le_add le_rfl hV_le).trans ((openDualMass_union_disjoint_ge T hdisj).trans
        (openDualMass_mono T (union_subset inter_subset_left inter_subset_left)))
    have hsup : openDualMass T (W ∩ U) ≤ ⨆ n : ℕ, openDualMass T (Un n) := by
      refine openDualMass_le_of_rem T fun ωs hω P μ₀ hμ₀ ↦ ?_
      let φ (n : ℕ) (x : E) : ℝ :=
        min 1 (2 * ((n : ℝ) + 1) * max 0 (Metric.infDist x Uᶜ - (2 * ((n : ℝ) + 1))⁻¹))
      have hφ01 (n : ℕ) (x : E) : 0 ≤ φ n x ∧ φ n x ≤ 1 :=
        ⟨le_min zero_le_one (mul_nonneg (by positivity) (le_max_left 0 _)), min_le_left _ _⟩
      have hφ_bl (n : ℕ) : IsBoundedLip (φ n) :=
        ⟨(isLip_const 1).min (((isLip_const 0).max ((isLip_infDist _).sub (isLip_const _))).smul _),
          1, zero_le_one, fun x ↦ by rw [abs_of_nonneg (hφ01 n x).1]; exact (hφ01 n x).2⟩
      refine ⟨fun n x ↦ 1 - φ n x, fun n ↦ (isBoundedLip_const 1).sub (hφ_bl n),
        fun n x ↦ ⟨by linarith [(hφ01 n x).2], by linarith [(hφ01 n x).1]⟩, fun p x ↦ ?_,
          fun n ↦ ?_⟩
      · by_cases hx : x ∈ W ∩ U
        · obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x Uᶜ)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hge : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x Uᶜ := by
            have h1 := (div_lt_iff₀ (pos_infDist_compl hU hx.2 hne)).mp hN
            have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
            have h3 : 0 ≤ Metric.infDist x Uᶜ := Metric.infDist_nonneg
            nlinarith
          have h1 : 1 ≤ 2 * ((n : ℝ) + 1) *
              max 0 (Metric.infDist x Uᶜ - (2 * ((n : ℝ) + 1))⁻¹) := by
            have hsub : 2 * ((n : ℝ) + 1) * (Metric.infDist x Uᶜ - (2 * ((n : ℝ) + 1))⁻¹) =
                2 * (((n : ℝ) + 1) * Metric.infDist x Uᶜ) - 1 := by
              field_simp [show (2 : ℝ) * ((n : ℝ) + 1) ≠ 0 by positivity]
            exact (by linarith : (1 : ℝ) ≤ 2 * (((n : ℝ) + 1) * Metric.infDist x Uᶜ) - 1).trans
              (hsub.symm.trans_le (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)))
          change (1 - φ n x) * |(ωs p).f x| = 0
          rw [show φ n x = 1 from min_eq_left h1, _root_.sub_self, zero_mul]
        · simp [hω.2 p x hx]
      · let ηs (p : ℕ) : MetricForm E k := mulForm (φ n) (hφ_bl n) (ωs p)
        have hη : IsAdmissibleOnK (Un (2 * n + 1)) ηs :=
          isAdmissibleOnK_mul hω (hφ_bl n) (hφ01 n) fun p x hx ↦ by
            by_cases hxW : x ∈ W
            · have hle : Metric.infDist x Uᶜ ≤ (2 * ((n : ℝ) + 1))⁻¹ := by
                have hnot : ¬ (((2 * n + 1 : ℕ) : ℝ) + 1)⁻¹ < Metric.infDist x Uᶜ :=
                  fun h ↦ hx ⟨hxW, h⟩
                push_cast at hnot; rw [show 2 * (n : ℝ) + 1 + 1 = 2 * ((n : ℝ) + 1) by ring] at hnot
                exact not_lt.mp hnot
              rw [show φ n x = 0 by dsimp only [φ]; rw [max_eq_left (sub_nonpos.mpr hle),
                mul_zero, min_eq_right zero_le_one], zero_mul]
            · simp [hω.2 p x fun h ↦ hxW h.1]
        have hp_le (p : ℕ) : ENNReal.ofReal |T (ωs p)| ≤ ENNReal.ofReal |T (ηs p)| +
            ENNReal.ofReal (∫ x, (1 - φ n x) * |(ωs p).f x| ∂μ₀) := by
          rw [← ENNReal.ofReal_add (abs_nonneg _)
            (integral_nonneg fun x ↦ mul_nonneg (by linarith [(hφ01 n x).2]) (abs_nonneg _))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsplit : T (ωs p) = T (ηs p) +
              T (mulForm (fun x ↦ 1 - φ n x) ((isBoundedLip_const 1).sub (hφ_bl n)) (ωs p)) := by
            have hform : ωs p = ⟨fun x ↦ φ n x * (ωs p).f x + (1 - φ n x) * (ωs p).f x,
                ((hφ_bl n).mul (ωs p).hf).add (((isBoundedLip_const 1).sub (hφ_bl n)).mul
                  (ωs p).hf), (ωs p).π, (ωs p).hπ⟩ :=
              PaperLib.MeasureTheory.MetricForm.ext (funext fun _ ↦ by ring) rfl
            conv_lhs => rw [hform]
            rw [T.map_add_left _ _ ((hφ_bl n).mul (ωs p).hf)
              (((isBoundedLip_const 1).sub (hφ_bl n)).mul (ωs p).hf) (ωs p).π (ωs p).hπ]
            rfl
          rw [hsplit]
          exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_eval_mul_le_integral hμ₀
            ((isBoundedLip_const 1).sub (hφ_bl n)) (fun x ↦ by linarith [(hφ01 n x).2]) (hω.1.1 p)))
        refine (Finset.sum_le_sum fun p _ ↦ hp_le p).trans ?_; rw [Finset.sum_add_distrib]
        exact add_le_add (((sum_le_tsum _).trans (le_iSup₂_of_le ηs hη le_rfl)).trans
          (le_iSup (fun m ↦ openDualMass T (Un m)) (2 * n + 1))) le_rfl
    exact (add_le_add (((dualOuterMeasure_apply T _).trans_le (iInf₂_le_of_le (W ∩ U)
      ⟨hW.inter hU, inter_subset_inter_left U hsW⟩ le_rfl)).trans hsup) le_rfl).trans
      ((ENNReal.iSup_add (fun n ↦ openDualMass T (Un n))).trans_le (iSup_le hstep))
private noncomputable def dualMassMeasure (T : MetricCurrent E k) : Measure E :=
  (dualOuterMeasure T).toMeasure
    (BorelSpace.measurable_eq.le.trans (dualOuterMeasure_borel_le_caratheodory T))
private lemma dualMassMeasure_apply_isOpen (T : MetricCurrent E k) {U : Set E} (hU : IsOpen U) :
    dualMassMeasure T U = openDualMass T U := by
  rw [dualMassMeasure, toMeasure_apply _ _ hU.measurableSet, dualOuterMeasure_apply_isOpen T hU]
private lemma dualMassMeasure_le_of_isMassDominatingMeasure (T : MetricCurrent E k) {μ : Measure E}
    (hμ : IsMassDominatingMeasure T μ) : dualMassMeasure T ≤ μ := by
  have := hμ.1; refine Measure.le_iff.mpr fun A hA ↦ ?_
  rw [dualMassMeasure, toMeasure_apply _ _ hA, dualOuterMeasure_apply, Set.measure_eq_iInf_isOpen]
  exact le_iInf fun U ↦ le_iInf fun hAU ↦ le_iInf fun hU ↦
    iInf₂_le_of_le U ⟨hU, hAU⟩ (openDualMass_le_measure T hμ hU.measurableSet)
private lemma isMassDominatingMeasure_dualMassMeasure (T : MetricCurrent E k) :
    IsMassDominatingMeasure T (dualMassMeasure T) := by
  have hfin : IsFiniteMeasure (dualMassMeasure T) :=
    let ⟨μ₀, hμ₀⟩ := T.exists_massDominatingMeasure; have := hμ₀.1
    isFiniteMeasure_of_le μ₀ (dualMassMeasure_le_of_isMassDominatingMeasure T hμ₀)
  have hunit (ω : MetricForm E k) (hπ1 : ∀ i : Fin k, lipConst (ω.π i) ≤ 1) :
      |T ω| ≤ ∫ x, |ω.f x| ∂(dualMassMeasure T) := by
    let M : ℝ := supNorm ω.f + 1; have hM : 0 < M := by linarith [supNorm_nonneg ω.f]
    have hstep (N : ℕ) (hN : 0 < N) : |T ω| ≤
        (M / (N : ℝ)) * (dualMassMeasure T).real univ + ∫ x, |ω.f x| ∂(dualMassMeasure T) := by
      let h : ℝ := M / (N : ℝ); have hh : 0 < h := div_pos hM (Nat.cast_pos.mpr hN)
      let ramp (j : ℕ) (t : ℝ) : ℝ := max 0 (min (t - (j : ℝ) * h) h)
      have hramp_sum (t : ℝ) (ht0 : 0 ≤ t) (htM : t ≤ M) : ∑ j ∈ Finset.range N, ramp j t = t := by
        have hind (m : ℕ) : ∑ j ∈ Finset.range m, ramp j t = min t ((m : ℝ) * h) := by
          induction m with
          | zero => simp [ht0]
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]; push_cast
            simp only [ramp, max_def, min_def]; split_ifs <;> linarith
        rw [hind N, mul_div_cancel₀ M (Nat.cast_ne_zero.mpr hN.ne'), min_eq_left htM]
      let fp (x : E) : ℝ := max 0 (ω.f x); let fm (x : E) : ℝ := max 0 (-ω.f x)
      let gj (j : ℕ) (x : E) : ℝ := ramp j (fp x) - ramp j (fm x)
      have hgj_bl (j : ℕ) : IsBoundedLip (gj j) :=
        ((isBoundedLip_const 0).max ((((isBoundedLip_const 0).max ω.hf).sub
          (isBoundedLip_const _)).min (isBoundedLip_const h))).sub
        ((isBoundedLip_const 0).max ((((isBoundedLip_const 0).max
          (by simpa using ω.hf.smul (-1))).sub (isBoundedLip_const _)).min (isBoundedLip_const h)))
      have hgj_sum (x : E) : ∑ j ∈ Finset.range N, gj j x = ω.f x := by
        have hfx := ω.hf.abs_le_supNorm x
        rw [Finset.sum_sub_distrib, hramp_sum (fp x) (le_max_left 0 _) (max_le hM.le
          ((le_abs_self _).trans (hfx.trans (by linarith)))), hramp_sum (fm x) (le_max_left 0 _)
          (max_le hM.le ((neg_le_abs _).trans (hfx.trans (by linarith))))]
        rcases le_total 0 (ω.f x) with hx | hx <;> simp [fp, fm, hx]
      let U (j : ℕ) : Set E := {x : E | (j : ℝ) * h < |ω.f x|}
      have hU_open (j : ℕ) : IsOpen (U j) := isOpen_lt continuous_const ω.hf.continuous.abs
      have hgj_bd (j : ℕ) (x : E) : |gj j x| ≤ h := by
        have h01 (t : ℝ) : 0 ≤ ramp j t ∧ ramp j t ≤ h :=
          ⟨le_max_left 0 _, max_le hh.le (min_le_right _ h)⟩
        rw [abs_le]; constructor <;> linarith [h01 (fp x), h01 (fm x)]
      have hgj_supp (j : ℕ) (x : E) (hx : x ∉ U j) : gj j x = 0 := by
        have h0 (t : ℝ) (ht : t ≤ (j : ℝ) * h) : ramp j t = 0 :=
          max_eq_left ((min_le_left _ h).trans (sub_nonpos.mpr ht))
        dsimp only [gj]
        rw [h0 _ (max_le (mul_nonneg (Nat.cast_nonneg j) hh.le)
          ((le_abs_self _).trans (not_lt.mp hx))), h0 _ (max_le (mul_nonneg (Nat.cast_nonneg j)
            hh.le) ((neg_le_abs _).trans (not_lt.mp hx))), _root_.sub_self]
      have hT_j (j : ℕ) : |T ⟨gj j, hgj_bl j, ω.π, ω.hπ⟩| ≤ h * (dualMassMeasure T).real (U j) := by
        let ηs (p : ℕ) : MetricForm E k :=
          if p = 0 then ⟨fun x ↦ h⁻¹ * gj j x, (hgj_bl j).smul h⁻¹, ω.π, ω.hπ⟩ else zeroForm k
        have hη : IsAdmissibleOnK (U j) ηs := by
          refine ⟨⟨fun p i ↦ if hp : p = 0 then by simpa [ηs, hp] using hπ1 i
            else by simp [ηs, hp, zeroForm, lipConst_zero], fun x ↦ ?_⟩,
            fun p x hx ↦ if hp : p = 0 then by simp [ηs, hp, hgj_supp j x hx]
              else by simp [ηs, hp, zeroForm]⟩
          rw [tsum_eq_single 0 (fun p hp ↦ by simp [ηs, hp, zeroForm])]
          simp only [ηs, ↓reduceIte, abs_mul, abs_of_pos (inv_pos.mpr hh)]
          exact (ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hh).mpr
            (by simpa using hgj_bd j x))).trans_eq ENNReal.ofReal_one
        have hreal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (by
          rw [dualMassMeasure_apply_isOpen T (hU_open j), ← show (∑' p : ℕ,
              ENNReal.ofReal |T (ηs p)|) = ENNReal.ofReal |T (ηs 0)| from
            tsum_eq_single 0 fun p hp ↦ by simp [ηs, hp, zeroForm, map_zero_left]]
          exact le_iSup₂_of_le ηs hη le_rfl)
        rw [show T (ηs 0) = h⁻¹ * T ⟨gj j, hgj_bl j, ω.π, ω.hπ⟩ by
          simpa [ηs] using T.map_smul_left h⁻¹ ⟨gj j, hgj_bl j, ω.π, ω.hπ⟩,
          abs_mul, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh] at hreal; exact hreal
      have hlayer (x : E) : h * (∑ j ∈ Finset.range (N - 1), (U (j + 1)).indicator (1 : E → ℝ) x) ≤
          |ω.f x| := by
        suffices ∀ m, h * (∑ j ∈ Finset.range m, (U (j + 1)).indicator (1 : E → ℝ) x) ≤ |ω.f x|
          from this (N - 1)
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          by_cases hx : x ∈ U (m + 1)
          · have hle_sum : ∑ j ∈ Finset.range m, (U (j + 1)).indicator (1 : E → ℝ) x ≤ (m : ℝ) :=
              (Finset.sum_le_sum fun j _ ↦ show (U (j + 1)).indicator (1 : E → ℝ) x ≤ 1 by
                by_cases h' : x ∈ U (j + 1) <;> simp [h']).trans_eq (by simp)
            rw [indicator_of_mem hx, Pi.one_apply]
            have hlt : ((m + 1 : ℕ) : ℝ) * h < |ω.f x| := hx; push_cast at hlt; nlinarith
          · rw [indicator_of_notMem hx, _root_.add_zero]; exact ih
      have hT_eq : T ω = ∑ j ∈ Finset.range N, T ⟨gj j, hgj_bl j, ω.π, ω.hπ⟩ := by
        rw [show ω = ⟨fun x ↦ ∑ j ∈ Finset.range N, gj j x, isBoundedLip_finset_sum _ _ hgj_bl,
          ω.π, ω.hπ⟩ from
            PaperLib.MeasureTheory.MetricForm.ext (funext fun x ↦ (hgj_sum x).symm) rfl]
        exact map_sum_left T (Finset.range N) gj hgj_bl ω.hπ
      have ⟨hint_s, heq_s⟩ := integrable_and_integral_sum_aux (dualMassMeasure T)
        (Finset.range (N - 1)) (fun j ↦ (U (j + 1)).indicator (1 : E → ℝ))
        fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hU_open (j + 1)).measurableSet
      calc |T ω| ≤ ∑ j ∈ Finset.range N, h * (dualMassMeasure T).real (U j) :=
            (hT_eq ▸ Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hT_j j)
        _ = h * (dualMassMeasure T).real (U 0) +
            h * ∑ j ∈ Finset.range (N - 1), (dualMassMeasure T).real (U (j + 1)) := by
            conv_lhs => rw [(Nat.sub_add_cancel hN).symm]
            rw [Finset.sum_range_succ', add_comm, ← Finset.mul_sum]
        _ ≤ h * (dualMassMeasure T).real univ + ∫ x, (h * ∑ j ∈ Finset.range (N - 1),
              (U (j + 1)).indicator (1 : E → ℝ) x) ∂(dualMassMeasure T) :=
            add_le_add (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
              (measure_mono (subset_univ _))) hh.le) (by
                rw [integral_const_mul, heq_s]
                exact le_of_eq (congrArg (h * ·) (Finset.sum_congr rfl fun j _ ↦
                  (integral_indicator_one (hU_open (j + 1)).measurableSet).symm)))
        _ ≤ h * (dualMassMeasure T).real univ + ∫ x, |ω.f x| ∂(dualMassMeasure T) :=
            add_le_add le_rfl (integral_mono (hint_s.const_mul h)
              (integrable_abs_of_isBoundedLip _ ω.hf) hlayer)
    exact ge_of_tendsto (show Filter.Tendsto (fun N : ℕ ↦ M * ((N : ℝ) + 1)⁻¹ *
        (dualMassMeasure T).real univ + ∫ x, |ω.f x| ∂(dualMassMeasure T)) Filter.atTop
        (nhds (∫ x, |ω.f x| ∂(dualMassMeasure T))) by
      simpa using ((((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))).const_mul M).mul_const _).add tendsto_const_nhds))
      (Filter.Eventually.of_forall fun N ↦ by
        simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using hstep (N + 1) (Nat.succ_pos N))
  refine ⟨hfin, fun ω ↦ ?_⟩
  by_cases hzero : ∃ i : Fin k, lipConst (ω.π i) = 0
  · obtain ⟨i, hi⟩ := hzero
    have h0 : T ω = 0 := by
      rcases isEmpty_or_nonempty E with hempty | hne
      · rw [show ω = ⟨0, isBoundedLip_zero, ω.π, ω.hπ⟩ from
          PaperLib.MeasureTheory.MetricForm.ext (funext fun x ↦ hempty.elim x) rfl, map_zero_left]
      · obtain ⟨x₀⟩ := hne; exact T.locality ω i (ω.π i x₀) fun x _ ↦ sub_eq_zero.mp
          (abs_nonpos_iff.mp ((abs_sub_le_lipConst_mul_dist (ω.hπ i) x x₀).trans_eq
            (by rw [hi, zero_mul])))
    rw [h0, abs_zero]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ lipConst_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _)
  · push Not at hzero
    have hpos (i : Fin k) : 0 < lipConst (ω.π i) :=
      lt_of_le_of_ne (lipConst_nonneg _) (hzero i).symm
    let ω' : MetricForm E k :=
      ⟨ω.f, ω.hf, fun i x ↦ (lipConst (ω.π i))⁻¹ * ω.π i x, fun i ↦ (ω.hπ i).smul _⟩
    have hπ1' (i : Fin k) : lipConst (ω'.π i) ≤ 1 := lipConst_le zero_le_one fun x y ↦ by
      dsimp [ω']; rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (hpos i)), one_mul]
      exact (mul_le_mul_of_nonneg_left (abs_sub_le_lipConst_mul_dist (ω.hπ i) x y)
        (inv_nonneg.mpr (hpos i).le)).trans_eq (by field_simp [(hpos i).ne'])
    have hscale := map_smul_right_finset T Finset.univ (fun i ↦ lipConst (ω.π i)) ω'
    rw [show scaleForm Finset.univ (fun i ↦ lipConst (ω.π i)) ω' = ω from
      PaperLib.MeasureTheory.MetricForm.ext rfl (by
        ext i x; simp [scaleForm, ω']; field_simp [(hpos i).ne'])] at hscale
    rw [hscale, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hpos i).le)]
    exact mul_le_mul_of_nonneg_left (hunit ω' hπ1') (Finset.prod_nonneg fun i _ ↦ (hpos i).le)
end DualMeasure
section MassAPI
variable {k : ℕ}
private lemma massMeasure_eq_dualMassMeasure [BorelSpace E] (T : MetricCurrent E k) :
    T.massMeasure = dualMassMeasure T :=
  le_antisymm
    (T.massMeasure_le_of_isMassDominatingMeasure (isMassDominatingMeasure_dualMassMeasure T))
    (le_sInf fun _ hμ ↦ dualMassMeasure_le_of_isMassDominatingMeasure T hμ)
/-- The minimal mass measure `T.massMeasure` of any $k$-dimensional metric current $T$ on a
Borel space itself dominates $T$. -/
theorem massMeasure_isMassDominatingMeasure [BorelSpace E] (T : MetricCurrent E k) :
    IsMassDominatingMeasure T T.massMeasure :=
  massMeasure_eq_dualMassMeasure T ▸ isMassDominatingMeasure_dualMassMeasure T
/-- Extended-real total mass $\mathbb{M}(T) = \|T\|(E) \in \mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def eTotalMass (T : MetricCurrent E k) : ℝ≥0∞ := T.massMeasure univ
/-- Real-valued total mass $\mathbb{M}(T) = \|T\|(E) \in \mathbb{R}$. -/
noncomputable def totalMass (T : MetricCurrent E k) : ℝ := (eTotalMass T).toReal
lemma totalMass_def (T : MetricCurrent E k) : totalMass T = (eTotalMass T).toReal := by rfl
lemma eTotalMass_ne_top (T : MetricCurrent E k) : eTotalMass T ≠ ⊤ := measure_ne_top _ univ
lemma totalMass_nonneg (T : MetricCurrent E k) : 0 ≤ totalMass T := ENNReal.toReal_nonneg
@[simp] lemma massMeasure_zero (k : ℕ) : (zero k : MetricCurrent E k).massMeasure = 0 :=
  le_antisymm (PaperLib.MeasureTheory.MetricCurrent.massMeasure_le_of_isMassDominatingMeasure _
    (isMassDominatingMeasure_zero k)) (Measure.zero_le _)
@[simp] lemma eTotalMass_zero (k : ℕ) : eTotalMass (zero k : MetricCurrent E k) = 0 := by
  simp [eTotalMass]
@[simp] lemma totalMass_zero (k : ℕ) : totalMass (zero k : MetricCurrent E k) = 0 := by
  simp [totalMass]
lemma eTotalMass_le_measure (T : MetricCurrent E k) {μ : Measure E}
    (hμ : IsMassDominatingMeasure T μ) : eTotalMass T ≤ μ univ :=
  T.massMeasure_le_of_isMassDominatingMeasure hμ univ
theorem totalMass_le_of_isMassDominatingMeasure (T : MetricCurrent E k) {μ : Measure E}
    (hμ : IsMassDominatingMeasure T μ) : totalMass T ≤ μ.real univ := by
  have := hμ.1; exact ENNReal.toReal_mono (measure_ne_top μ univ) (eTotalMass_le_measure T hμ)
variable [BorelSpace E]
/-- Scaling law for the mass measure of a general $k$-current: $\|c \cdot T\| = |c| \cdot \|T\|$. -/
theorem massMeasure_smul (c : ℝ) (T : MetricCurrent E k) :
    (smul c T).massMeasure = ENNReal.ofReal |c| • T.massMeasure := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul]; simp
  · have hle_dir (a : ℝ) (S : MetricCurrent E k) :
        (smul a S).massMeasure ≤ ENNReal.ofReal |a| • S.massMeasure :=
      PaperLib.MeasureTheory.MetricCurrent.massMeasure_le_of_isMassDominatingMeasure _
        (isMassDominatingMeasure_smul a (massMeasure_isMassDominatingMeasure S))
    refine le_antisymm (hle_dir c T) ?_
    have hmul : ENNReal.ofReal |c| * ENNReal.ofReal |c⁻¹| = 1 := by
      rw [← ENNReal.ofReal_mul (abs_nonneg c), ← abs_mul, mul_inv_cancel₀ hc, abs_one,
        ENNReal.ofReal_one]
    have hinv : T = smul c⁻¹ (smul c T) := mc_ext fun _ ↦ by simp [inv_mul_cancel_left₀ hc]
    calc ENNReal.ofReal |c| • T.massMeasure
        = ENNReal.ofReal |c| • (smul c⁻¹ (smul c T)).massMeasure := by rw [← hinv]
      _ ≤ ENNReal.ofReal |c| • (ENNReal.ofReal |c⁻¹| • (smul c T).massMeasure) :=
          fun s ↦ mul_le_mul_right (hle_dir c⁻¹ (smul c T) s) _
      _ = (smul c T).massMeasure := by rw [smul_smul, hmul, _root_.one_smul]
lemma eTotalMass_smul (c : ℝ) (T : MetricCurrent E k) :
    eTotalMass (smul c T) = ENNReal.ofReal |c| * eTotalMass T := by
      simp [eTotalMass, massMeasure_smul]
@[simp] lemma totalMass_smul (c : ℝ) (T : MetricCurrent E k) :
    totalMass (smul c T) = |c| * totalMass T := by
  rw [totalMass, eTotalMass_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c),
    totalMass]
@[simp] lemma totalMass_neg (T : MetricCurrent E k) : totalMass (neg T) = totalMass T := by
  simp [neg]
theorem massMeasure_add_le (T₁ T₂ : MetricCurrent E k) :
    (add T₁ T₂).massMeasure ≤ T₁.massMeasure + T₂.massMeasure :=
  PaperLib.MeasureTheory.MetricCurrent.massMeasure_le_of_isMassDominatingMeasure _
    (isMassDominatingMeasure_add (massMeasure_isMassDominatingMeasure T₁)
      (massMeasure_isMassDominatingMeasure T₂))
theorem totalMass_add_le (T₁ T₂ : MetricCurrent E k) :
    totalMass (add T₁ T₂) ≤ totalMass T₁ + totalMass T₂ := by
  rw [totalMass, totalMass, totalMass,
    ← ENNReal.toReal_add (eTotalMass_ne_top T₁) (eTotalMass_ne_top T₂)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨eTotalMass_ne_top T₁, eTotalMass_ne_top T₂⟩)
    (massMeasure_add_le T₁ T₂ univ)
theorem totalMass_sub_le (T₁ T₂ : MetricCurrent E k) :
    totalMass (sub T₁ T₂) ≤ totalMass T₁ + totalMass T₂ := by
  simpa [sub] using totalMass_add_le T₁ (neg T₂)
/-- Evaluation bound: $|T(f, \pi)| \le \|f\|_\infty (\prod_i \mathrm{Lip}(\pi_i)) \mathbb{M}(T)$. -/
theorem abs_eval_le_totalMass (T : MetricCurrent E k) (ω : MetricForm E k) :
    |T ω| ≤ supNorm ω.f * (∏ i : Fin k, lipConst (ω.π i)) * totalMass T := by
  have hint : ∫ x, |ω.f x| ∂T.massMeasure ≤ supNorm ω.f * totalMass T :=
    (integral_mono (integrable_abs_of_isBoundedLip _ ω.hf) (integrable_const _)
      (fun x ↦ ω.hf.abs_le_supNorm x)).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]; rfl)
  exact ((massMeasure_isMassDominatingMeasure T).2 ω).trans
    ((mul_le_mul_of_nonneg_left hint (Finset.prod_nonneg fun i _ ↦ lipConst_nonneg _)).trans_eq
      (by ring))
/-- Definiteness of total mass: $\mathbb{M}(T) = 0 \iff T = 0$. -/
theorem totalMass_eq_zero_iff (T : MetricCurrent E k) : totalMass T = 0 ↔ T = zero k :=
  ⟨fun h0 ↦ PaperLib.MeasureTheory.MetricCurrent.ext fun ω ↦ by
    have hle := abs_eval_le_totalMass T ω; rw [h0, mul_zero, abs_nonpos_iff] at hle; exact hle,
   fun h ↦ h ▸ totalMass_zero k⟩
/-- Ambrosio-Kirchheim dual supremum characterization of total mass for general $k$-currents. -/
theorem eTotalMass_eq_iSup_admissible (T : MetricCurrent E k) :
    eTotalMass T = ⨆ (ωs : ℕ → MetricForm E k) (_ : IsAdmissibleMassSeqK ωs),
      ∑' p : ℕ, ENNReal.ofReal |T (ωs p)| := by
  rw [eTotalMass, massMeasure_eq_dualMassMeasure T, dualMassMeasure_apply_isOpen T isOpen_univ,
    openDualMass]
  exact le_antisymm (iSup₂_le fun ωs hω ↦ le_iSup₂_of_le ωs hω.1 le_rfl)
    (iSup₂_le fun ωs hω ↦ le_iSup₂_of_le ωs ⟨hω, fun _ _ hx ↦ absurd (mem_univ _) hx⟩ le_rfl)
theorem tsum_ofReal_abs_eval_le_eTotalMass (T : MetricCurrent E k) {ωs : ℕ → MetricForm E k}
    (hω : IsAdmissibleMassSeqK ωs) : (∑' p : ℕ, ENNReal.ofReal |T (ωs p)|) ≤ eTotalMass T :=
  (eTotalMass_eq_iSup_admissible T).symm ▸ le_iSup₂_of_le ωs hω le_rfl
/-- **Weak* lower semicontinuity of extended total mass** for general $k$-currents. -/
theorem eTotalMass_le_liminf_of_tendsto (Tn : ℕ → MetricCurrent E k) (T : MetricCurrent E k)
    (hconv : ∀ ω : MetricForm E k, Filter.Tendsto (fun n ↦ Tn n ω) Filter.atTop (nhds (T ω))) :
    eTotalMass T ≤ Filter.liminf (fun n ↦ eTotalMass (Tn n)) Filter.atTop := by
  rw [eTotalMass_eq_iSup_admissible T]; refine iSup₂_le fun ωs hω ↦ ?_
  rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
  have htend : Filter.Tendsto (fun n ↦ ∑ p ∈ Finset.range N, ENNReal.ofReal |Tn n (ωs p)|)
      Filter.atTop (nhds (∑ p ∈ Finset.range N, ENNReal.ofReal |T (ωs p)|)) :=
    tendsto_sum_aux _ _ _ fun p _ ↦
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hconv (ωs p)).abs
  rw [← htend.liminf_eq]
  exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦
    (sum_le_tsum _).trans (tsum_ofReal_abs_eval_le_eTotalMass (Tn n) hω))
/-- **Weak* lower semicontinuity of real total mass** for general $k$-currents. -/
theorem totalMass_le_liminf_of_tendsto (Tn : ℕ → MetricCurrent E k) (T : MetricCurrent E k)
    (hconv : ∀ ω : MetricForm E k, Filter.Tendsto (fun n ↦ Tn n ω) Filter.atTop (nhds (T ω)))
    (hbd : ∃ C : ℝ, ∀ n : ℕ, totalMass (Tn n) ≤ C) :
    totalMass T ≤ Filter.liminf (fun n ↦ totalMass (Tn n)) Filter.atTop := by
  rcases hbd with ⟨C, hC⟩
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ totalMass (Tn n)) :=
    ⟨C, fun a ha ↦ let ⟨n, hn⟩ := (Filter.eventually_map.mp ha).exists; hn.trans (hC n)⟩
  have hle := eTotalMass_le_liminf_of_tendsto Tn T hconv
  simp_rw [show ∀ n, eTotalMass (Tn n) = ENNReal.ofReal (totalMass (Tn n)) from
    fun n ↦ (ENNReal.ofReal_toReal (eTotalMass_ne_top (Tn n))).symm] at hle
  have hlim_nn : 0 ≤ Filter.liminf (fun n ↦ totalMass (Tn n)) Filter.atTop :=
    Filter.le_liminf_of_le hcob (Filter.Eventually.of_forall fun n ↦ totalMass_nonneg (Tn n))
  have htoReal : Filter.liminf (fun n ↦ ENNReal.ofReal (totalMass (Tn n))) Filter.atTop ≤
      ENNReal.ofReal (Filter.liminf (fun n ↦ totalMass (Tn n)) Filter.atTop) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ Filter.liminf_le_of_frequently_le'
      ((Filter.frequently_lt_of_liminf_lt hcob (by linarith [NNReal.coe_pos.mpr hε] :
        Filter.liminf (fun n ↦ totalMass (Tn n)) Filter.atTop <
          Filter.liminf (fun n ↦ totalMass (Tn n)) Filter.atTop + (ε : ℝ))).mono fun n hn ↦ ?_)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hlim_nn (NNReal.coe_pos.mpr hε).le]
    exact ENNReal.ofReal_le_ofReal hn.le
  rw [← ENNReal.ofReal_toReal (eTotalMass_ne_top T)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hlim_nn).mp (hle.trans htoReal)
end MassAPI
end MinimalMassAndDuality

section BoundaryOperator
variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {k : ℕ}
/-- The Ambrosio-Kirchheim boundary functional $\partial T(\omega) := T(d\omega)$. -/
def boundary (T : MetricCurrent E (k + 1)) (ω : MetricForm E k) : ℝ := T ω.extDeriv
@[simp] lemma boundary_apply (T : MetricCurrent E (k + 1)) (ω : MetricForm E k) :
    boundary T ω = T ω.extDeriv := by rfl
/-- Boundary of a boundary vanishes: $\partial(\partial T)(\omega) = T(d(d\omega)) = 0$. -/
theorem boundary_boundary_zero (T : MetricCurrent E (k + 2)) (ω : MetricForm E k) :
    boundary T ω.extDeriv = 0 := T.locality ω.extDeriv.extDeriv 0 1 fun _ _ ↦ rfl
lemma boundary_zero (ω : MetricForm E k) :
    boundary (zero (k + 1) : MetricCurrent E (k + 1)) ω = 0 := by simp [boundary]
lemma boundary_add [BorelSpace E] (T₁ T₂ : MetricCurrent E (k + 1)) (ω : MetricForm E k) :
    boundary (add T₁ T₂) ω = boundary T₁ ω + boundary T₂ ω := by simp [boundary]
lemma boundary_smul (c : ℝ) (T : MetricCurrent E (k + 1)) (ω : MetricForm E k) :
    boundary (smul c T) ω = c * boundary T ω := by simp [boundary]
lemma boundary_neg (T : MetricCurrent E (k + 1)) (ω : MetricForm E k) :
    boundary (neg T) ω = -boundary T ω := by simp [boundary]
lemma boundary_sub [BorelSpace E] (T₁ T₂ : MetricCurrent E (k + 1)) (ω : MetricForm E k) :
    boundary (sub T₁ T₂) ω = boundary T₁ ω - boundary T₂ ω := by simp [boundary]
/-- Locality: if $\pi_i$ is constant on $\{f \ne 0\}$, then $\partial T(\omega) = 0$. -/
theorem boundary_locality {k : ℕ} (T : MetricCurrent E (k + 1)) (ω : MetricForm E k)
    (i : Fin k) (c : ℝ) (hloc : ∀ x : E, ω.f x ≠ 0 → ω.π i x = c) : boundary T ω = 0 := by
  let shrink (δ t : ℝ) : ℝ := max (t - δ) 0 + min (t + δ) 0
  have hshrink (δ : ℝ) (hδ : 0 ≤ δ) (a b : ℝ) : |shrink δ a - shrink δ b| ≤ |a - b| := by
    rw [abs_le]; constructor <;> simp only [shrink, max_def, min_def] <;> split_ifs <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  let fn (n : ℕ) (x : E) : ℝ := shrink ((n : ℝ) + 1)⁻¹ (ω.f x)
  have hfn_bd (n : ℕ) (x y : E) : |fn n x - fn n y| ≤ lipConst ω.f * dist x y :=
    (hshrink _ (by positivity) _ _).trans (abs_sub_le_lipConst_mul_dist ω.hf.isLip x y)
  let πs (n : ℕ) : Fin (k + 1) → E → ℝ := Fin.cons (fn n) ω.π
  have hπs (n : ℕ) : ∀ j : Fin (k + 1), IsLip (πs n j) :=
    Fin.cases ⟨lipConst ω.f, lipConst_nonneg ω.f, hfn_bd n⟩ ω.hπ
  have htend := T.continuous_of_tendsto (fun _ ↦ 1) (isBoundedLip_const 1) πs hπs ω.extDeriv.π
    ω.extDeriv.hπ (max (lipConst ω.f) (Finset.univ.sup' Finset.univ_nonempty
      fun r : Fin (k + 1) ↦ lipConst (ω.extDeriv.π r)))
    (fun n ↦ Fin.cases ((lipConst_le (lipConst_nonneg _) (hfn_bd n)).trans (le_max_left _ _))
      fun r ↦ (Finset.le_sup' (fun s : Fin (k + 1) ↦ lipConst (ω.extDeriv.π s))
        (Finset.mem_univ r.succ)).trans (le_max_right _ _))
    (fun j x ↦ Fin.cases (by
      have hinv := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have heq : max (ω.f x - 0) 0 + min (ω.f x + 0) 0 = ω.f x := by
        rcases le_total (ω.f x) 0 with h | h <;> simp [h]
      simpa [πs, fn, shrink, heq] using
        (((tendsto_const_nhds (x := ω.f x)).sub hinv).max (tendsto_const_nhds (x := (0 : ℝ)))).add
          (((tendsto_const_nhds (x := ω.f x)).add hinv).min (tendsto_const_nhds (x := (0 : ℝ)))))
      (fun _ ↦ tendsto_const_nhds) j)
  have hzero (n : ℕ) : T ⟨fun _ ↦ 1, isBoundedLip_const 1, πs n, hπs n⟩ = 0 := by
    let ψ (x : E) : ℝ := min 1 (((n : ℝ) + 1) * |ω.f x|)
    have hψ : IsBoundedLip ψ := (isBoundedLip_const 1).min (ω.hf.abs.smul ((n : ℝ) + 1))
    have h1ψ : IsBoundedLip (fun x ↦ 1 - ψ x) := (isBoundedLip_const 1).sub hψ
    rw [show (⟨fun _ ↦ 1, isBoundedLip_const 1, πs n, hπs n⟩ : MetricForm E (k + 1)) =
        ⟨fun x ↦ ψ x + (1 - ψ x), hψ.add h1ψ, πs n, hπs n⟩ from
        PaperLib.MeasureTheory.MetricForm.ext (funext fun _ ↦ by ring) rfl,
      T.map_add_left _ _ hψ h1ψ (πs n) (hπs n),
      T.locality _ i.succ c fun x hx ↦ hloc x fun h0 ↦ hx (by simp [ψ, h0]),
      T.locality _ 0 0 fun x hx ↦ by
        have hlt : ψ x < 1 := lt_of_le_of_ne (min_le_left 1 _) fun heq ↦ hx (by simp [heq])
        have hmul : ((n : ℝ) + 1) * |ω.f x| < 1 := by
          by_contra hge; push Not at hge; exact (min_eq_left hge ▸ hlt).false
        have habs : |ω.f x| < ((n : ℝ) + 1)⁻¹ := by
          rw [← one_div, lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
        rw [abs_lt] at habs
        change max (ω.f x - ((n : ℝ) + 1)⁻¹) 0 + min (ω.f x + ((n : ℝ) + 1)⁻¹) 0 = 0
        rw [max_eq_right (by linarith), min_eq_right (by linarith), _root_.add_zero],
          _root_.add_zero]
  rw [show (fun n ↦ T ⟨fun _ ↦ 1, isBoundedLip_const 1, πs n, hπs n⟩) = fun _ ↦ 0 from
    funext hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds
end BoundaryOperator

section LipschitzPushforward
variable {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G] {k : ℕ}
lemma isLip_comp {φ : E → F} {K : ℝ≥0} (hφ : LipschitzWith K φ) {π : F → ℝ} (hπ : IsLip π) :
    IsLip (π ∘ φ) :=
  ⟨(K : ℝ) * lipConst π, mul_nonneg K.coe_nonneg (lipConst_nonneg π), fun x y ↦
    (abs_sub_le_lipConst_mul_dist hπ _ _).trans ((mul_le_mul_of_nonneg_left (hφ.dist_le_mul x y)
      (lipConst_nonneg π)).trans_eq (by ring))⟩
/-- Optimal Lipschitz constant bound under precomposition with a $K$-Lipschitz map. -/
theorem lipConst_comp_le {φ : E → F} {K : ℝ≥0} (hφ : LipschitzWith K φ) {π : F → ℝ}
    (hπ : IsLip π) : lipConst (π ∘ φ) ≤ (K : ℝ) * lipConst π :=
  lipConst_le (mul_nonneg K.coe_nonneg (lipConst_nonneg π)) fun x y ↦
    (abs_sub_le_lipConst_mul_dist hπ _ _).trans ((mul_le_mul_of_nonneg_left (hφ.dist_le_mul x y)
      (lipConst_nonneg π)).trans_eq (by ring))
lemma isBoundedLip_comp {φ : E → F} {K : ℝ≥0} (hφ : LipschitzWith K φ) {f : F → ℝ}
    (hf : IsBoundedLip f) : IsBoundedLip (f ∘ φ) :=
  ⟨isLip_comp hφ hf.isLip, supNorm f, supNorm_nonneg f, fun x ↦ hf.abs_le_supNorm (φ x)⟩
/-- Pullback $\varphi^* \omega$ of a metric differential form along a Lipschitz map $\varphi$. -/
def pullbackForm (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ) (ω : MetricForm F k) :
    MetricForm E k :=
  ⟨ω.f ∘ φ, isBoundedLip_comp hφ ω.hf, fun i ↦ ω.π i ∘ φ, fun i ↦ isLip_comp hφ (ω.hπ i)⟩
@[simp] lemma pullbackForm_f (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ) (ω : MetricForm F k) :
    (pullbackForm φ hφ ω).f = ω.f ∘ φ := by rfl
@[simp] lemma pullbackForm_π (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ) (ω : MetricForm F k)
    (i : Fin k) : (pullbackForm φ hφ ω).π i = ω.π i ∘ φ := by rfl
lemma pullbackForm_extDeriv (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ) (ω : MetricForm F k) :
    pullbackForm φ hφ ω.extDeriv = (pullbackForm φ hφ ω).extDeriv :=
  PaperLib.MeasureTheory.MetricForm.ext rfl (by ext i x; exact Fin.cases rfl (fun _ ↦ rfl) i)
private lemma pullbackForm_update (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (ω : MetricForm F k) (i : Fin k) (g : F → ℝ) (hg : IsLip g) :
    pullbackForm φ hφ ⟨ω.f, ω.hf, Function.update ω.π i g, isLip_update ω.hπ i hg⟩ =
      ⟨(pullbackForm φ hφ ω).f, (pullbackForm φ hφ ω).hf,
        Function.update (pullbackForm φ hφ ω).π i (g ∘ φ),
        isLip_update (pullbackForm φ hφ ω).hπ i (isLip_comp hφ hg)⟩ :=
  PaperLib.MeasureTheory.MetricForm.ext rfl (by
    ext j x; simp only [pullbackForm_π, Function.comp_apply,
      Function.update_apply]; split_ifs <;> rfl)
variable [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
  [BorelSpace E] [BorelSpace F] [BorelSpace G]
private lemma isMassDominatingMeasure_pushforward (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (T : MetricCurrent E k) {μ : Measure E} (hμ : IsMassDominatingMeasure T μ) :
    IsMassDominatingMeasure (fun ω : MetricForm F k ↦ T (pullbackForm φ hφ ω))
      ((K : ℝ≥0∞) ^ k • Measure.map φ μ) := by
  have := hμ.1; refine ⟨⟨by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hφ.continuous.measurable MeasurableSet.univ, preimage_univ]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (measure_lt_top μ univ)⟩,
    fun ω ↦ ?_⟩
  have hprod : (∏ i : Fin k, lipConst (ω.π i ∘ φ)) ≤ (K : ℝ) ^ k * ∏ i : Fin k, lipConst (ω.π i) :=
    (prod_le_prod_nonneg Finset.univ (fun j _ ↦ lipConst_nonneg _)
      (fun j _ ↦ lipConst_comp_le hφ (ω.hπ j))).trans_eq (by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [integral_smul_measure, ENNReal.toReal_pow, ENNReal.coe_toReal, smul_eq_mul,
    integral_map hφ.continuous.measurable.aemeasurable ω.hf.continuous.abs.aestronglyMeasurable]
  have h1 := hμ.2 (pullbackForm φ hφ ω)
  simp only [pullbackForm_f, pullbackForm_π, Function.comp_apply] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_right hprod
    (integral_nonneg fun _ ↦ abs_nonneg _)).trans_eq (by ring))
/-- Pushforward $\varphi_\# T \in \mathcal{M}_k(F)$ along a $K$-Lipschitz map $\varphi$. -/
def pushforward (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ) (T : MetricCurrent E k) :
    MetricCurrent F k := ⟨fun ω ↦ T (pullbackForm φ hφ ω),
  fun f₁ f₂ hf₁ hf₂ π hπ ↦ T.map_add_left (f₁ ∘ φ) (f₂ ∘ φ) (isBoundedLip_comp hφ hf₁)
    (isBoundedLip_comp hφ hf₂) (fun i ↦ π i ∘ φ) (fun i ↦ isLip_comp hφ (hπ i)),
  fun c ω ↦ T.map_smul_left c (pullbackForm φ hφ ω),
  fun ω i π' hπ' ↦ by
    rw [pullbackForm_update φ hφ ω i (fun x ↦ ω.π i x + π' x) ((ω.hπ i).add hπ'),
      pullbackForm_update φ hφ ω i π' hπ']
    exact T.map_add_right (pullbackForm φ hφ ω) i (π' ∘ φ) (isLip_comp hφ hπ'),
  fun c ω i ↦ by
    rw [pullbackForm_update φ hφ ω i (fun x ↦ c * ω.π i x) ((ω.hπ i).smul c)]
    exact T.map_smul_right c (pullbackForm φ hφ ω) i,
  fun f hf πs hπs π hπ C hC ht ↦ T.continuous_of_tendsto (f ∘ φ) (isBoundedLip_comp hφ hf)
    (fun n i ↦ πs n i ∘ φ) (fun n i ↦ isLip_comp hφ (hπs n i)) (fun i ↦ π i ∘ φ)
    (fun i ↦ isLip_comp hφ (hπ i)) ((K : ℝ) * C) (fun n i ↦ (lipConst_comp_le hφ (hπs n i)).trans
      (mul_le_mul_of_nonneg_left (hC n i) K.coe_nonneg)) (fun i x ↦ ht i (φ x)),
  fun ω i c hloc ↦ T.locality (pullbackForm φ hφ ω) i c fun x hx ↦ hloc (φ x) hx,
  let ⟨_, hμ⟩ := T.exists_massDominatingMeasure; ⟨_, isMassDominatingMeasure_pushforward φ hφ T hμ⟩⟩
@[simp] lemma pushforward_apply (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (T : MetricCurrent E k) (ω : MetricForm F k) :
    pushforward φ hφ T ω = T (pullbackForm φ hφ ω) := by rfl
lemma pushforward_id (T : MetricCurrent E k) :
    pushforward (id : E → E) LipschitzWith.id T = T := mc_ext fun _ ↦ rfl
lemma pushforward_comp {φ : E → F} {K₁ : ℝ≥0} (hφ : LipschitzWith K₁ φ)
    {ψ : F → G} {K₂ : ℝ≥0} (hψ : LipschitzWith K₂ ψ) (T : MetricCurrent E k) :
    pushforward (ψ ∘ φ) (hψ.comp hφ) T = pushforward ψ hψ (pushforward φ hφ T) := mc_ext fun _ ↦ rfl
@[simp] lemma pushforward_zero (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    pushforward φ hφ (zero k : MetricCurrent E k) = zero k := mc_ext fun _ ↦ rfl
lemma pushforward_add (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ) (T₁ T₂ : MetricCurrent E k) :
    pushforward φ hφ (add T₁ T₂) = add (pushforward φ hφ T₁) (pushforward φ hφ T₂) :=
  mc_ext fun _ ↦ rfl
lemma pushforward_smul (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ) (c : ℝ)
    (T : MetricCurrent E k) : pushforward φ hφ (smul c T) = smul c (pushforward φ hφ T) :=
  mc_ext fun _ ↦ rfl
/-- Sharp mass bound under pushforward: $\|\varphi_\# T\| \le K^k \, \varphi_\# \|T\|$. -/
theorem massMeasure_pushforward_le (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (T : MetricCurrent E k) :
    (pushforward φ hφ T).massMeasure ≤ (K : ℝ≥0∞) ^ k • Measure.map φ T.massMeasure :=
  PaperLib.MeasureTheory.MetricCurrent.massMeasure_le_of_isMassDominatingMeasure _
    (isMassDominatingMeasure_pushforward φ hφ T (massMeasure_isMassDominatingMeasure T))
/-- Total mass bound under pushforward: $\mathbb{M}(\varphi_\# T) \le K^k \mathbb{M}(T)$. -/
theorem totalMass_pushforward_le (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (T : MetricCurrent E k) : totalMass (pushforward φ hφ T) ≤ (K : ℝ) ^ k * totalMass T := by
  have hle := massMeasure_pushforward_le φ hφ T univ
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply hφ.continuous.measurable MeasurableSet.univ, preimage_univ] at hle
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (eTotalMass_ne_top T)) hle).trans_eq (by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]; rfl)
/-- Boundary naturality: $\partial(\varphi_\# T)(\omega) = \partial T(\varphi^* \omega)$. -/
theorem boundary_pushforward (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (T : MetricCurrent E (k + 1)) (ω : MetricForm F k) :
    boundary (pushforward φ hφ T) ω = boundary T (pullbackForm φ hφ ω) := by
  rw [boundary_apply, pushforward_apply, pullbackForm_extDeriv, boundary_apply]
end LipschitzPushforward

section NormalCurrentsAndFlatNorm
variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {k : ℕ}
private lemma extDeriv_update_zero (ω : MetricForm E k) (g : E → ℝ) (hg : IsBoundedLip g) :
    (⟨ω.extDeriv.f, ω.extDeriv.hf, Function.update ω.extDeriv.π 0 g,
      isLip_update ω.extDeriv.hπ 0 hg.isLip⟩ : MetricForm E (k + 1)) =
      (⟨g, hg, ω.π, ω.hπ⟩ : MetricForm E k).extDeriv :=
  PaperLib.MeasureTheory.MetricForm.ext rfl (by
    ext j x; exact Fin.cases (by simp) (fun _ ↦ by simp) j)
private lemma extDeriv_update_succ (ω : MetricForm E k) (i : Fin k) (g : E → ℝ) (hg : IsLip g) :
    (⟨ω.extDeriv.f, ω.extDeriv.hf, Function.update ω.extDeriv.π i.succ g,
      isLip_update ω.extDeriv.hπ i.succ hg⟩ : MetricForm E (k + 1)) =
      (⟨ω.f, ω.hf, Function.update ω.π i g, isLip_update ω.hπ i hg⟩ : MetricForm E k).extDeriv :=
  PaperLib.MeasureTheory.MetricForm.ext rfl (by
    ext j x; exact Fin.cases (by simp [eq_comm]) (fun _ ↦ by
      simp [Function.update_apply, Fin.succ_inj]) j)
variable [MeasurableSpace E] [MeasurableSpace F]
/-- A $(k+1)$-dimensional metric current $T \in \mathcal{M}_{k+1}(E)$ is normal if its boundary
$\partial T$ is dominated by a finite Borel measure on $E$. -/
def IsNormal (T : MetricCurrent E (k + 1)) : Prop :=
  ∃ μ : Measure E, IsMassDominatingMeasure (boundary T) μ
/-- The boundary $\partial T \in \mathcal{M}_k(E)$ of a normal $(k+1)$-dimensional metric
current, verifying all seven Ambrosio-Kirchheim current axioms. -/
def boundaryCurrent (T : MetricCurrent E (k + 1)) (hT : IsNormal T) : MetricCurrent E k :=
  ⟨boundary T,
    fun f₁ f₂ hf₁ hf₂ π hπ ↦ let ω₁ : MetricForm E k := ⟨f₁, hf₁, π, hπ⟩
      (congrArg T (extDeriv_update_zero ω₁ (fun x ↦ ω₁.extDeriv.π 0 x + f₂ x)
        (hf₁.add hf₂)).symm).trans ((T.map_add_right ω₁.extDeriv 0 f₂ hf₂.isLip).trans
          (congrArg (T ω₁.extDeriv + T ·) (extDeriv_update_zero ω₁ f₂ hf₂))),
    fun c ω ↦ (congrArg T (extDeriv_update_zero ω (fun x ↦ c * ω.extDeriv.π 0 x)
      (ω.hf.smul c)).symm).trans (T.map_smul_right c ω.extDeriv 0),
    fun ω i π' hπ' ↦ (congrArg T (extDeriv_update_succ ω i (fun x ↦ ω.extDeriv.π i.succ x + π' x)
      ((ω.hπ i).add hπ')).symm).trans ((T.map_add_right ω.extDeriv i.succ π' hπ').trans
        (congrArg (T ω.extDeriv + T ·) (extDeriv_update_succ ω i π' hπ'))),
    fun c ω i ↦ (congrArg T (extDeriv_update_succ ω i (fun x ↦ c * ω.extDeriv.π i.succ x)
      ((ω.hπ i).smul c)).symm).trans (T.map_smul_right c ω.extDeriv i.succ),
    fun f hf πs hπs π hπ C hC htend ↦ T.continuous_of_tendsto (fun _ ↦ 1) (isBoundedLip_const 1)
      (fun n ↦ Fin.cons f (πs n)) (fun n ↦ Fin.cases hf.isLip (hπs n)) (Fin.cons f π)
      (Fin.cases hf.isLip hπ) (max (lipConst f) C)
      (fun n ↦ Fin.cases (le_max_left _ _) (fun r ↦ (hC n r).trans (le_max_right _ _)))
      (Fin.cases (fun _ ↦ tendsto_const_nhds) htend),
    fun ω i c hloc ↦ boundary_locality T ω i c hloc, hT⟩
@[simp] lemma boundaryCurrent_apply (T : MetricCurrent E (k + 1)) (hT : IsNormal T)
    (ω : MetricForm E k) : boundaryCurrent T hT ω = boundary T ω := by rfl
theorem boundary_boundaryCurrent_zero (T : MetricCurrent E (k + 2)) (hT : IsNormal T)
    (ω : MetricForm E k) : boundary (boundaryCurrent T hT) ω = 0 := boundary_boundary_zero T ω
theorem isNormal_zero (k : ℕ) : IsNormal (zero (k + 1) : MetricCurrent E (k + 1)) :=
  ⟨0, isMassDominatingMeasure_zero k⟩
theorem isNormal_smul (c : ℝ) {T : MetricCurrent E (k + 1)} (hT : IsNormal T) :
    IsNormal (smul c T) := let ⟨_, hμ⟩ := hT; ⟨_, isMassDominatingMeasure_smul c hμ⟩
theorem isNormal_neg {T : MetricCurrent E (k + 1)} (hT : IsNormal T) : IsNormal (neg T) :=
  isNormal_smul (-1) hT
/-- The normal mass $\mathbf{N}(T) = \mathbb{M}(T) + \mathbb{M}(\partial T)$. -/
noncomputable def normalMass (T : MetricCurrent E (k + 1)) (hT : IsNormal T) : ℝ :=
  totalMass T + totalMass (boundaryCurrent T hT)
section FlatNorm
variable [BorelSpace E]
theorem isNormal_add {T₁ T₂ : MetricCurrent E (k + 1)} (h₁ : IsNormal T₁) (h₂ : IsNormal T₂) :
    IsNormal (add T₁ T₂) :=
  let ⟨μ₁, hμ₁⟩ := h₁; let ⟨μ₂, hμ₂⟩ := h₂; ⟨μ₁ + μ₂, isMassDominatingMeasure_add hμ₁ hμ₂⟩
theorem isNormal_sub {T₁ T₂ : MetricCurrent E (k + 1)} (h₁ : IsNormal T₁) (h₂ : IsNormal T₂) :
    IsNormal (sub T₁ T₂) := isNormal_add h₁ (isNormal_neg h₂)
theorem isNormal_pushforward [BorelSpace F] (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {T : MetricCurrent E (k + 1)} (hT : IsNormal T) : IsNormal (pushforward φ hφ T) := by
  rcases hT with ⟨μ, hμ⟩
  have hdom := isMassDominatingMeasure_pushforward φ hφ (boundaryCurrent T ⟨μ, hμ⟩) hμ
  exact ⟨_, hdom.1, fun ω ↦ by rw [boundary_pushforward]; exact hdom.2 ω⟩
theorem boundaryCurrent_pushforward [BorelSpace F] (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {T : MetricCurrent E (k + 1)} (hT : IsNormal T) :
    boundaryCurrent (pushforward φ hφ T) (isNormal_pushforward φ hφ hT) =
      pushforward φ hφ (boundaryCurrent T hT) := mc_ext fun ω ↦ boundary_pushforward φ hφ T ω
private def flatNormSet (T : MetricCurrent E k) : Set ℝ :=
  {c : ℝ | ∃ (R : MetricCurrent E k) (S : MetricCurrent E (k + 1)) (hS : IsNormal S),
    T = add R (boundaryCurrent S hS) ∧ c = totalMass R + totalMass S}
/-- Whitney flat norm $\mathbb{F}(T) = \inf \{ \mathbb{M}(R) + \mathbb{M}(S) \}$. -/
noncomputable def flatNorm (T : MetricCurrent E k) : ℝ := sInf (flatNormSet T)
/-- The flat semi-metric $\mathbf{F}(T_1, T_2) := \mathbb{F}(T_1 - T_2)$. -/
noncomputable def flatDist (T₁ T₂ : MetricCurrent E k) : ℝ := flatNorm (sub T₁ T₂)
private lemma flatNorm_set_nonempty (T : MetricCurrent E k) : (flatNormSet T).Nonempty :=
  ⟨totalMass T, T, zero (k + 1), isNormal_zero k, mc_ext fun _ ↦ by simp, by simp⟩
private lemma flatNorm_set_bddBelow (T : MetricCurrent E k) : BddBelow (flatNormSet T) :=
  ⟨0, by rintro _ ⟨R, S, _, _, rfl⟩; exact add_nonneg (totalMass_nonneg R) (totalMass_nonneg S)⟩
theorem flatNorm_nonneg (T : MetricCurrent E k) : 0 ≤ flatNorm T :=
  le_csInf (flatNorm_set_nonempty T) fun _ ⟨R, S, _, _, hc⟩ ↦
    hc ▸ add_nonneg (totalMass_nonneg R) (totalMass_nonneg S)
theorem flatNorm_le_of_decomp {T R : MetricCurrent E k} {S : MetricCurrent E (k + 1)}
    (hS : IsNormal S) (hT : T = add R (boundaryCurrent S hS)) :
    flatNorm T ≤ totalMass R + totalMass S := csInf_le (flatNorm_set_bddBelow T) ⟨R, S, hS, hT, rfl⟩
theorem flatNorm_le_totalMass (T : MetricCurrent E k) : flatNorm T ≤ totalMass T := by
  simpa using flatNorm_le_of_decomp (isNormal_zero k)
    (mc_ext fun _ ↦ by simp : T = add T (boundaryCurrent (zero (k + 1)) (isNormal_zero k)))
@[simp] theorem flatNorm_zero (k : ℕ) : flatNorm (zero k : MetricCurrent E k) = 0 :=
  le_antisymm ((flatNorm_le_totalMass _).trans_eq (totalMass_zero k)) (flatNorm_nonneg _)
theorem flatNorm_boundaryCurrent_le (S : MetricCurrent E (k + 1)) (hS : IsNormal S) :
    flatNorm (boundaryCurrent S hS) ≤ totalMass S := by
  simpa using flatNorm_le_of_decomp hS (zero_add (boundaryCurrent S hS)).symm
theorem flatNorm_smul (c : ℝ) (T : MetricCurrent E k) : flatNorm (smul c T) = |c| * flatNorm T := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, abs_zero, zero_mul, flatNorm_zero]
  · have hle_dir (a : ℝ) (U : MetricCurrent E k) : flatNorm (smul a U) ≤ |a| * flatNorm U := by
      have ha1 : 0 < |a| + 1 := by linarith [abs_nonneg a]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨R, S, hS, hU, rfl⟩, hc₀⟩ := exists_lt_of_csInf_lt (flatNorm_set_nonempty U)
        (by linarith [div_pos hε ha1] : flatNorm U < flatNorm U + ε / (|a| + 1))
      have h1 := flatNorm_le_of_decomp (isNormal_smul a hS)
        (mc_ext fun _ ↦ by rw [hU]; simp [mul_add] :
        smul a U = add (smul a R) (boundaryCurrent (smul a S) (isNormal_smul a hS)))
      rw [totalMass_smul, totalMass_smul, ← mul_add] at h1
      have h2 : |a| * (ε / (|a| + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ ha1]; nlinarith
      nlinarith [abs_nonneg a]
    refine le_antisymm (hle_dir c T) ?_; have h1 := hle_dir c⁻¹ (smul c T)
    rw [show smul c⁻¹ (smul c T) = T from mc_ext fun _ ↦ by simp [inv_mul_cancel_left₀ hc],
      abs_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    rwa [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul] at h2
@[simp] theorem flatNorm_neg (T : MetricCurrent E k) : flatNorm (neg T) = flatNorm T := by
  simpa [neg] using flatNorm_smul (-1) T
theorem flatNorm_add_le (T₁ T₂ : MetricCurrent E k) :
    flatNorm (add T₁ T₂) ≤ flatNorm T₁ + flatNorm T₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨R₁, S₁, hS₁, hT₁, rfl⟩, hc₁⟩ := exists_lt_of_csInf_lt (flatNorm_set_nonempty T₁)
    (by linarith : flatNorm T₁ < flatNorm T₁ + ε / 2)
  obtain ⟨_, ⟨R₂, S₂, hS₂, hT₂, rfl⟩, hc₂⟩ := exists_lt_of_csInf_lt (flatNorm_set_nonempty T₂)
    (by linarith : flatNorm T₂ < flatNorm T₂ + ε / 2)
  have h1 := flatNorm_le_of_decomp (isNormal_add hS₁ hS₂) (mc_ext fun _ ↦ by
    rw [hT₁, hT₂]; simp only [add_apply, boundaryCurrent_apply, boundary_add]; ring :
    add T₁ T₂ = add (add R₁ R₂) (boundaryCurrent (add S₁ S₂) (isNormal_add hS₁ hS₂)))
  linarith [totalMass_add_le R₁ R₂, totalMass_add_le S₁ S₂]
/-- The flat distance $\mathbf{F}(T_1, T_2) = \mathbb{F}(T_1 - T_2)$ satisfies all semi-metric
axioms on $k$-dimensional metric currents and is bounded above by mass on differences and
boundaries of normal currents. -/
theorem isNormal_flatNorm_semiMetric :
    (∀ T₁ T₂ : MetricCurrent E k, 0 ≤ flatDist T₁ T₂) ∧
    (∀ T : MetricCurrent E k, flatDist T T = 0) ∧
    (∀ T₁ T₂ : MetricCurrent E k, flatDist T₁ T₂ = flatDist T₂ T₁) ∧
    (∀ T₁ T₂ T₃ : MetricCurrent E k, flatDist T₁ T₃ ≤ flatDist T₁ T₂ + flatDist T₂ T₃) ∧
    (∀ T₁ T₂ : MetricCurrent E k, flatDist T₁ T₂ ≤ totalMass (sub T₁ T₂)) ∧
    (∀ (S : MetricCurrent E (k + 1)) (hS : IsNormal S),
      flatNorm (boundaryCurrent S hS) ≤ totalMass S) :=
  ⟨fun T₁ T₂ ↦ flatNorm_nonneg (sub T₁ T₂), fun T ↦ by simp [flatDist],
   fun T₁ T₂ ↦ by rw [flatDist, flatDist, ← neg_sub, flatNorm_neg],
   fun T₁ T₂ T₃ ↦ by rw [flatDist, ← sub_add_sub T₁ T₂ T₃]; exact flatNorm_add_le _ _,
   fun T₁ T₂ ↦ flatNorm_le_totalMass (sub T₁ T₂), fun S hS ↦ flatNorm_boundaryCurrent_le S hS⟩
end FlatNorm
end NormalCurrentsAndFlatNorm

section DiracIntervalStokesAndHomotopy
variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
/-- The Dirac $0$-current $\delta_x \in \mathcal{M}_0(E)$ supported at $x \in E$. -/
noncomputable def diracCurrent (x : E) : MetricCurrent E 0 :=
  ⟨fun ω ↦ ω.f x, fun _ _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ i _ _ ↦ Fin.elim0 i,
    fun _ _ i ↦ Fin.elim0 i, fun _ _ _ _ _ _ _ _ _ ↦ tendsto_const_nhds, fun _ i _ _ ↦ Fin.elim0 i,
    ⟨Measure.dirac x, inferInstance, fun ω ↦ by
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        integral_dirac' _ x ω.hf.continuous.abs.measurable.stronglyMeasurable]⟩⟩
@[simp] lemma diracCurrent_apply (x : E) (ω : MetricForm E 0) : diracCurrent x ω = ω.f x := by rfl
theorem totalMass_diracCurrent (x : E) : totalMass (diracCurrent x) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa [Measure.real] using totalMass_le_of_isMassDominatingMeasure (diracCurrent x)
      (⟨inferInstance, fun ω ↦ by
        rw [diracCurrent_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
          integral_dirac' _ x ω.hf.continuous.abs.measurable.stronglyMeasurable]⟩ :
        IsMassDominatingMeasure (diracCurrent x) (Measure.dirac x))
  · let ω₁ : MetricForm E 0 := ⟨fun _ ↦ 1, isBoundedLip_const 1, Fin.elim0, fun i ↦ i.elim0⟩
    have := Nonempty.intro x; simpa [ω₁] using abs_eval_le_totalMass (diracCurrent x) ω₁
theorem diracCurrent_ne_zero (x : E) : diracCurrent x ≠ zero 0 := fun h ↦ by
  have h1 := totalMass_diracCurrent x; rw [h, totalMass_zero] at h1; norm_num at h1
theorem pushforward_diracCurrent [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (φ : E → F) {K : ℝ≥0} (hφ : LipschitzWith K φ) (x : E) :
    pushforward φ hφ (diracCurrent x) = diracCurrent (φ x) := mc_ext fun _ ↦ rfl
theorem flatNorm_diracCurrent (x : E) : flatNorm (diracCurrent x) = 1 := by
  refine le_antisymm ((flatNorm_le_totalMass _).trans_eq (totalMass_diracCurrent x))
    (le_csInf (flatNorm_set_nonempty _) ?_)
  rintro _ ⟨R, S, hS, hEq, rfl⟩
  let ω₁ : MetricForm E 0 := ⟨fun _ ↦ 1, isBoundedLip_const 1, Fin.elim0, fun i ↦ i.elim0⟩
  have h1 : (1 : ℝ) = R ω₁ := by
    have hS0 : S ω₁.extDeriv = 0 := S.locality ω₁.extDeriv 0 1 fun _ _ ↦ rfl
    simpa [ω₁, hS0] using congrArg (fun T : MetricCurrent E 0 ↦ T ω₁) hEq
  have := Nonempty.intro x
  have hR : (1 : ℝ) ≤ totalMass R := by
    have h := abs_eval_le_totalMass R ω₁; rw [← h1, abs_one] at h; simpa [ω₁] using h
  linarith [totalMass_nonneg S]
private lemma boundary_pushforward_unitInterval {γ : ℝ → E} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (ω : MetricForm E 0) :
    boundary (pushforward γ hγ unitIntervalCurrent.toMetricCurrent) ω = ω.f (γ 1) - ω.f (γ 0) := by
  rw [boundary_pushforward]; exact unitIntervalCurrent_boundary (ω.f ∘ γ)
    (isBoundedLip_comp hγ ω.hf)
private lemma isNormal_pushforward_unitInterval {γ : ℝ → E} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    IsNormal (pushforward γ hγ unitIntervalCurrent.toMetricCurrent) := by
  refine ⟨Measure.dirac (γ 1) + Measure.dirac (γ 0), inferInstance, fun ω ↦ ?_⟩
  rw [boundary_pushforward_unitInterval hγ, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    integral_add_measure (integrable_abs_of_isBoundedLip _ ω.hf)
      (integrable_abs_of_isBoundedLip _ ω.hf),
    integral_dirac' _ (γ 1) ω.hf.continuous.abs.measurable.stronglyMeasurable,
    integral_dirac' _ (γ 0) ω.hf.continuous.abs.measurable.stronglyMeasurable]; exact abs_sub _ _
private lemma totalMass_pushforward_unitInterval_le {γ : ℝ → E} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    totalMass (pushforward γ hγ unitIntervalCurrent.toMetricCurrent) ≤ (K : ℝ) := by
  have h1 : totalMass unitIntervalCurrent.toMetricCurrent ≤ 1 := by
    simpa [Measure.real] using totalMass_le_of_isMassDominatingMeasure
      unitIntervalCurrent.toMetricCurrent (⟨isMassDominatingMeasure1_unitInterval.1, fun ω ↦ by
        rw [Fin.prod_univ_one]; exact isMassDominatingMeasure1_unitInterval.2 ω.toMetricForm1⟩ :
        IsMassDominatingMeasure _ (volume.restrict (Ioc (0 : ℝ) 1)))
  have hpush := totalMass_pushforward_le γ hγ unitIntervalCurrent.toMetricCurrent
  rw [pow_one] at hpush; nlinarith [K.coe_nonneg]
private lemma lipschitzWith_affine_interval (a b : ℝ) (hab : a ≤ b) :
    LipschitzWith (Real.toNNReal (b - a)) (fun t : ℝ ↦ a + (b - a) * t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (sub_nonneg.mpr hab),
      show (a + (b - a) * x) - (a + (b - a) * y) = (b - a) * (x - y) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hab)]
/-- The oriented interval $1$-current $\llbracket a, b \rrbracket \in \mathcal{M}_1(\mathbb{R})$. -/
noncomputable def intervalCurrent (a b : ℝ) (hab : a ≤ b) : MetricCurrent ℝ 1 :=
  pushforward (fun t : ℝ ↦ a + (b - a) * t) (lipschitzWith_affine_interval a b hab)
    unitIntervalCurrent.toMetricCurrent
/-- **Stokes' theorem on $[a, b]$**: $\partial \llbracket a, b \rrbracket(f) = f(b) - f(a)$. -/
theorem boundary_intervalCurrent (a b : ℝ) (hab : a ≤ b) (ω : MetricForm ℝ 0) :
    boundary (intervalCurrent a b hab) ω = ω.f b - ω.f a := by
  simpa [intervalCurrent] using
    boundary_pushforward_unitInterval (lipschitzWith_affine_interval a b hab) ω
theorem isNormal_intervalCurrent (a b : ℝ) (hab : a ≤ b) : IsNormal (intervalCurrent a b hab) :=
  isNormal_pushforward_unitInterval (lipschitzWith_affine_interval a b hab)
theorem boundaryCurrent_intervalCurrent (a b : ℝ) (hab : a ≤ b) :
    boundaryCurrent (intervalCurrent a b hab) (isNormal_intervalCurrent a b hab) =
      sub (diracCurrent b) (diracCurrent a) :=
  mc_ext fun _ ↦ by rw [boundaryCurrent_apply, boundary_intervalCurrent]; simp
theorem totalMass_intervalCurrent (a b : ℝ) (hab : a ≤ b) :
    totalMass (intervalCurrent a b hab) = b - a := by
  refine le_antisymm (by simpa [intervalCurrent, Real.coe_toNNReal _ (sub_nonneg.mpr hab)] using
    totalMass_pushforward_unitInterval_le (lipschitzWith_affine_interval a b hab)) ?_
  let ω₁ : MetricForm ℝ 1 := ⟨fun _ ↦ 1, isBoundedLip_const 1, fun _ ↦ id, fun _ ↦ isLip_id_real⟩
  have hbd := abs_eval_le_totalMass (intervalCurrent a b hab) ω₁
  have heval : intervalCurrent a b hab ω₁ = b - a := by
    change unitIntervalCurrent ⟨fun _ ↦ 1, _, fun t ↦ a + (b - a) * t, _⟩ = b - a
    rw [unitIntervalCurrent_apply]
    simp [(fun t ↦ (by simpa using ((hasDerivAt_id t).const_mul (b - a)).const_add a :
      HasDerivAt (fun s : ℝ ↦ a + (b - a) * s) (b - a) t).deriv)]
  rw [heval, abs_of_nonneg (sub_nonneg.mpr hab), Fin.prod_univ_one,
    show supNorm (fun _ : ℝ ↦ (1 : ℝ)) = 1 by simp, one_mul] at hbd
  exact hbd.trans (mul_le_of_le_one_left (totalMass_nonneg _)
    (lipConst_le zero_le_one fun _ _ ↦ by dsimp [ω₁]; rw [Real.dist_eq, one_mul]))
private lemma lipschitzWith_segment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ x₁ : V) : LipschitzWith (Real.toNNReal ‖x₁ - x₀‖) (fun t : ℝ ↦ (1 - t) • x₀ + t • x₁) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (norm_nonneg _),
      show ((1 - s) • x₀ + s • x₁) - ((1 - t) • x₀ + t • x₁) = (s - t) • (x₁ - x₀) by module,
      norm_smul, Real.norm_eq_abs, mul_comm]
section SegmentHomotopy
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- The linear segment $1$-current $\llbracket x_0, x_1 \rrbracket \in \mathcal{M}_1(V)$. -/
noncomputable def segmentCurrent (x₀ x₁ : V) : MetricCurrent V 1 :=
  pushforward (fun t : ℝ ↦ (1 - t) • x₀ + t • x₁) (lipschitzWith_segment x₀ x₁)
    unitIntervalCurrent.toMetricCurrent
/-- **Segment Stokes**: $\partial \llbracket x_0, x_1 \rrbracket = \delta_{x_1} - \delta_{x_0}$. -/
theorem boundary_segmentCurrent (x₀ x₁ : V) (ω : MetricForm V 0) :
    boundary (segmentCurrent x₀ x₁) ω = ω.f x₁ - ω.f x₀ := by
  simpa [segmentCurrent] using boundary_pushforward_unitInterval (lipschitzWith_segment x₀ x₁) ω
theorem isNormal_segmentCurrent (x₀ x₁ : V) : IsNormal (segmentCurrent x₀ x₁) :=
  isNormal_pushforward_unitInterval (lipschitzWith_segment x₀ x₁)
theorem boundaryCurrent_segmentCurrent (x₀ x₁ : V) :
    boundaryCurrent (segmentCurrent x₀ x₁) (isNormal_segmentCurrent x₀ x₁) =
      sub (diracCurrent x₁) (diracCurrent x₀) :=
  mc_ext fun _ ↦ by rw [boundaryCurrent_apply, boundary_segmentCurrent]; simp
theorem totalMass_segmentCurrent_le (x₀ x₁ : V) :
    totalMass (segmentCurrent x₀ x₁) ≤ ‖x₁ - x₀‖ := by
  simpa [segmentCurrent, Real.coe_toNNReal _ (norm_nonneg _)] using
    totalMass_pushforward_unitInterval_le (lipschitzWith_segment x₀ x₁)
/-- **Linear homotopy bound**: $\mathbf{F}(\delta_{x_1}, \delta_{x_0}) \le \|x_1 - x_0\|$. -/
theorem flatDist_diracCurrent_le (x₀ x₁ : V) :
    flatDist (diracCurrent x₁) (diracCurrent x₀) ≤ ‖x₁ - x₀‖ := by
  rw [flatDist, ← boundaryCurrent_segmentCurrent x₀ x₁]
  exact (flatNorm_boundaryCurrent_le _ _).trans (totalMass_segmentCurrent_le x₀ x₁)
/-- Linear homotopy flat-norm bound for pushforwards of finite linear combinations of Dirac
$0$-currents along Lipschitz maps $f, g : E \to V$. -/
theorem flatDist_pushforward_finset_dirac_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → E)
    {f g : E → V} {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    flatDist (finsetSum s fun i ↦ smul (w i) (pushforward g hg (diracCurrent (p i))))
      (finsetSum s fun i ↦ smul (w i) (pushforward f hf (diracCurrent (p i)))) ≤
      ∑ i ∈ s, |w i| * ‖g (p i) - f (p i)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [flatDist]
  | @insert a s ha ih =>
    rw [finsetSum_insert ha, finsetSum_insert ha, Finset.sum_insert ha, flatDist,
      show sub (add (smul (w a) (pushforward g hg (diracCurrent (p a)))) _)
        (add (smul (w a) (pushforward f hf (diracCurrent (p a)))) _) =
        add (smul (w a) (sub (diracCurrent (g (p a))) (diracCurrent (f (p a)))))
          (sub (finsetSum s fun i ↦ smul (w i) (pushforward g hg (diracCurrent (p i))))
            (finsetSum s fun i ↦ smul (w i) (pushforward f hf (diracCurrent (p i))))) from
      mc_ext fun _ ↦ by simp; ring]
    exact (flatNorm_add_le _ _).trans (by
      rw [flatNorm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (flatDist_diracCurrent_le _ _) (abs_nonneg _)) ih)
end SegmentHomotopy
private lemma isBoundedLip_clamp (b : ℝ) (hb : 0 ≤ b) :
    IsBoundedLip (fun x : ℝ ↦ max 0 (min x b)) :=
  ⟨(isLip_const 0).max (isLip_id_real.min (isLip_const b)), b, hb, fun x ↦ by
    rw [abs_of_nonneg (le_max_left 0 _)]; exact max_le hb (min_le_right x b)⟩
/-- Non-degenerate witness: $\llbracket 0, 2 \rrbracket$ is normal, nonzero, has total mass $2$,
and has nonzero boundary $\delta_2 - \delta_0$. -/
private theorem witness_intervalCurrent_zero_two : IsNormal (intervalCurrent 0 2 (by norm_num)) ∧
    intervalCurrent 0 2 (by norm_num) ≠ zero 1 ∧ totalMass (intervalCurrent 0 2 (by norm_num)) = 2 ∧
    boundaryCurrent (intervalCurrent 0 2 (by norm_num))
      (isNormal_intervalCurrent 0 2 (by norm_num)) ≠ zero 0 := by
  have hm : totalMass (intervalCurrent 0 2 (by norm_num)) = 2 := by
    rw [totalMass_intervalCurrent]; norm_num
  refine ⟨isNormal_intervalCurrent 0 2 (by norm_num), fun h0 ↦ by
    rw [h0, totalMass_zero] at hm; norm_num at hm, hm, fun hb ↦ by
      have h1 := congrArg (fun T : MetricCurrent ℝ 0 ↦ T ⟨fun x ↦ max 0 (min x 2),
        isBoundedLip_clamp 2 (by norm_num), Fin.elim0, fun i ↦ i.elim0⟩) hb
      rw [boundaryCurrent_apply, boundary_intervalCurrent] at h1; norm_num at h1⟩
/-- Non-degenerate witness: `diracCurrent 0 ≠ diracCurrent 1` and positive flat norm. -/
private theorem witness_diracCurrent_sep_and_flatNorm_pos :
    diracCurrent (0 : ℝ) ≠ diracCurrent (1 : ℝ) ∧ 0 < flatNorm (diracCurrent (0 : ℝ)) :=
  ⟨fun h ↦ by
    have h1 := congrArg (fun T : MetricCurrent ℝ 0 ↦ T ⟨fun x ↦ max 0 (min x 1),
      isBoundedLip_clamp 1 zero_le_one, Fin.elim0, fun i ↦ i.elim0⟩) h
    norm_num at h1, by rw [flatNorm_diracCurrent]; exact zero_lt_one⟩
end DiracIntervalStokesAndHomotopy
end MetricCurrent
end
end PaperLib.Geometry.FlowCurrentManifold
