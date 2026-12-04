module

public import PaperLib.Analysis.MetricGraph.MorseHopf
public import Mathlib.Topology.Instances.ENat

/-!
# Variational Morse Index Limit, Projection, and Cutoff-Invariance Theorems

This module develops four general variational principles for the extended $\mathbb{N}_\infty$-valued
Morse index `Submodule.enatMorseIndex` of real quadratic forms and functionals on arbitrary real
vector spaces:

1. **Order monotonicity and positive scaling**:
   pointwise comparison $Q_1 \le Q_2$ reverses negative definiteness
   (`PaperLib.CalculusOfVariations.isNegDefOn_of_le`) and the extended Morse index
   (`PaperLib.CalculusOfVariations.enatMorseIndex_anti`), while positive scalar multiplication
   preserves both (`PaperLib.CalculusOfVariations.isNegDefOn_pos_mul_iff`,
   `PaperLib.CalculusOfVariations.enatMorseIndex_pos_mul`).
2. **Finite-dimensional continuity, uniform sphere convergence, lower semicontinuity, and antitone
   convergence**:
   every `Q : QuadraticForm ℝ V` restricts continuously to finite-dimensional subspaces in basis
   coordinates (`PaperLib.CalculusOfVariations.continuous_quadraticForm_basis_equivFun_symm`).
   Pointwise convergence $Q_t \to Q$ of quadratic forms implies uniform convergence on the
   coordinate unit sphere
   (`PaperLib.CalculusOfVariations.tendstoUniformlyOn_quadraticForm_basis_sphere`), persistence of
   finite-dimensional negative-definite subspaces
   (`PaperLib.CalculusOfVariations.eventually_isNegDefOn_of_tendsto`), and lower semicontinuity of
   `enatMorseIndex` (`PaperLib.CalculusOfVariations.eventually_le_enatMorseIndex_of_tendsto`). When
   combined with a pointwise lower bound $Q \le Q_t$—in particular for antitone families on
   $(0, \infty)$ converging pointwise to $Q$ as $t \to \infty$—the Morse index converges in
   $\mathbb{N}_\infty$ (`PaperLib.CalculusOfVariations.tendsto_enatMorseIndex_of_antitone`),
   stabilizes eventually when finite
   (`PaperLib.CalculusOfVariations.eventually_enatMorseIndex_eq_of_antitone`), and satisfies the
   positive-index equivalence
   (`PaperLib.CalculusOfVariations.one_le_enatMorseIndex_iff_eventually`,
   `PaperLib.CalculusOfVariations.one_le_enatMorseIndex_iff_exists_pos`).
3. **Product-space projection and Schur-complement / minimizing-lift index identity**:
   for any functional $L : V_1 \times V_2 \to \mathbb{R}$ that is positive semidefinite on
   $\{0\} \times V_2$, the first projection is injective on every $L$-negative-definite subspace
   (`PaperLib.CalculusOfVariations.injOn_fst_of_isNegDefOn_prod`), preserves its dimension
   (`PaperLib.CalculusOfVariations.finrank_map_fst_of_isNegDefOn_prod`), and yields the upper bounds
   `PaperLib.CalculusOfVariations.enatMorseIndex_prod_le_rank_fst` and
   `PaperLib.CalculusOfVariations.enatMorseIndex_prod_le_of_le`. Whenever
   $Q_1(v_1) \le L(v_1, v_2)$ admits linear minimizing lifts on finite-dimensional
   $Q_1$-negative-definite subspaces (or a global linear lift $T : V_1 \to_{\mathbb{R}} V_2$),
   exact equality $\mathrm{Ind}_{\mathbb{N}_\infty}(L) = \mathrm{Ind}_{\mathbb{N}_\infty}(Q_1)$
   holds (`PaperLib.CalculusOfVariations.enatMorseIndex_prod_eq_of_subspace_lift`,
   `PaperLib.CalculusOfVariations.enatMorseIndex_prod_eq_of_linear_lift`).
4. **Linear-approximation / cutoff invariance**:
   if a net of linear maps $T_i : V \to_{\mathbb{R}} W$ into a subspace $W \le V$ along a nontrivial
   filter satisfies $Q(T_i v) \to Q(v)$ for every $v \in V$, then
   $\mathrm{Ind}_{\mathbb{N}_\infty}(Q|_W) = \mathrm{Ind}_{\mathbb{N}_\infty}(Q)$ with no ambient
   topology required
   (`PaperLib.CalculusOfVariations.enatMorseIndex_comp_subtype_eq_of_tendsto_linearMap`).

## Main declarations

- `PaperLib.CalculusOfVariations.isNegDefOn_of_le`,
  `PaperLib.CalculusOfVariations.isNegDefOn_pos_mul_iff`,
  `PaperLib.CalculusOfVariations.enatMorseIndex_anti`,
  `PaperLib.CalculusOfVariations.enatMorseIndex_pos_mul`: order monotonicity and positive-scaling
  invariance.
- `PaperLib.CalculusOfVariations.continuous_quadraticForm_basis_equivFun_symm`,
  `PaperLib.CalculusOfVariations.tendstoUniformlyOn_quadraticForm_basis_sphere`,
  `PaperLib.CalculusOfVariations.eventually_isNegDefOn_of_tendsto`,
  `PaperLib.CalculusOfVariations.eventually_finrank_le_enatMorseIndex_of_tendsto`,
  `PaperLib.CalculusOfVariations.eventually_le_enatMorseIndex_of_tendsto`: continuity, uniform
  sphere convergence, and lower semicontinuity for pointwise limits of quadratic forms.
- `PaperLib.CalculusOfVariations.tendsto_enatMorseIndex_of_le_of_tendsto`,
  `PaperLib.CalculusOfVariations.eventually_enatMorseIndex_eq_of_le_of_tendsto`,
  `PaperLib.CalculusOfVariations.enatMorseIndex_mono_of_antitone`,
  `PaperLib.CalculusOfVariations.tendsto_enatMorseIndex_of_antitone`,
  `PaperLib.CalculusOfVariations.eventually_enatMorseIndex_eq_of_antitone`,
  `PaperLib.CalculusOfVariations.one_le_enatMorseIndex_iff_eventually`,
  `PaperLib.CalculusOfVariations.one_le_enatMorseIndex_iff_exists_pos`: general and antitone
  Morse-index convergence.
- `PaperLib.CalculusOfVariations.injOn_fst_of_isNegDefOn_prod`,
  `PaperLib.CalculusOfVariations.finrank_map_fst_of_isNegDefOn_prod`,
  `PaperLib.CalculusOfVariations.enatMorseIndex_prod_le_rank_fst`,
  `PaperLib.CalculusOfVariations.enatMorseIndex_prod_le_of_le`,
  `PaperLib.CalculusOfVariations.enatMorseIndex_prod_eq_of_subspace_lift`,
  `PaperLib.CalculusOfVariations.enatMorseIndex_prod_eq_of_linear_lift`: product-space projection
  and Schur-complement index identity.
- `PaperLib.CalculusOfVariations.enatMorseIndex_comp_subtype_eq_of_tendsto_linearMap`:
  linear-approximation / cutoff invariance of the extended Morse index.
- `PaperLib.CalculusOfVariations.exists_euclideanSpace_fin_two_antitone_morseIndex_jump`,
  `PaperLib.CalculusOfVariations.exists_euclideanSpace_fin_two_prod_schur_and_sharpness`: concrete
  `[Nontrivial]` witnesses for strict index jumps, Schur-complement equality, and projection
  sharpness.
-/

public section

namespace PaperLib.CalculusOfVariations

open Filter Submodule
open scoped Topology

/-! ### Order monotonicity and positive scaling -/

section AddCommMonoid

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- If $Q_1(v) \le Q_2(v)$ for all $v \in V$ and $Y$ is $Q_2$-negative-definite, then $Y$ is
$Q_1$-negative-definite. -/
theorem isNegDefOn_of_le {Q₁ Q₂ : V → ℝ} {Y : Submodule ℝ V}
    (hle : ∀ v, Q₁ v ≤ Q₂ v) (hY : Y.IsNegDefOn Q₂) : Y.IsNegDefOn Q₁ :=
  fun y hy hne ↦ (hle y).trans_lt (hY y hy hne)

/-- Positive scalar multiplication $Q \mapsto c \cdot Q$ ($c > 0$) preserves negative definiteness
on any submodule $Y \le V$. -/
@[simp]
theorem isNegDefOn_pos_mul_iff {Q : V → ℝ} {Y : Submodule ℝ V} {c : ℝ} (hc : 0 < c) :
    Y.IsNegDefOn (fun v ↦ c * Q v) ↔ Y.IsNegDefOn Q := by
  rw [isNegDefOn_iff, isNegDefOn_iff]
  exact forall₃_congr fun y _ _ ↦
    ⟨fun h ↦ neg_of_mul_neg_right h hc.le, fun h ↦ mul_neg_of_pos_of_neg hc h⟩

end AddCommMonoid

section AddCommGroup

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Anti-monotonicity of `Submodule.enatMorseIndex`: if $Q_1(v) \le Q_2(v)$ for all $v \in V$,
then $\mathrm{Ind}_{\mathbb{N}_\infty}(Q_2) \le \mathrm{Ind}_{\mathbb{N}_\infty}(Q_1)$. -/
theorem enatMorseIndex_anti {Q₁ Q₂ : V → ℝ} (hle : ∀ v, Q₁ v ≤ Q₂ v) :
    enatMorseIndex Q₂ ≤ enatMorseIndex Q₁ := by
  rw [enatMorseIndex_le_iff]
  intro Y _ hY
  exact finrank_le_enatMorseIndex_of_isNegDefOn (isNegDefOn_of_le hle hY)

/-- Invariance of `Submodule.enatMorseIndex` under positive scalar multiplication $Q \mapsto c Q$
($c > 0$). -/
@[simp]
theorem enatMorseIndex_pos_mul (Q : V → ℝ) {c : ℝ} (hc : 0 < c) :
    enatMorseIndex (fun v ↦ c * Q v) = enatMorseIndex Q := by
  apply le_antisymm <;> rw [enatMorseIndex_le_iff] <;> intro Y _ hY
  · exact finrank_le_enatMorseIndex_of_isNegDefOn ((isNegDefOn_pos_mul_iff hc).mp hY)
  · exact finrank_le_enatMorseIndex_of_isNegDefOn ((isNegDefOn_pos_mul_iff hc).mpr hY)

end AddCommGroup

/-! ### Continuity, uniform sphere convergence, and lower semicontinuity for quadratic forms -/

section QuadraticFormLimit

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma quadraticForm_sum_smul {k : ℕ} (Q : QuadraticForm ℝ V) (v : Fin k → V)
    (a : Fin k → ℝ) :
    Q (∑ i : Fin k, a i • v i) =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, a i * a j * Q.polarBilin (v i) (v j) := by
  have hself : ∀ x : V, Q x = (1 / 2 : ℝ) * Q.polarBilin x x := fun x ↦ by
    have hp : Q.polarBilin x x = 2 * Q x := by
      simp [QuadraticMap.polarBilin_apply_apply, Q.polar_self, nsmul_eq_mul]
    linarith
  rw [hself]
  congr 1
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma quadraticForm_basis_equivFun_symm_eq {k : ℕ} (Q : QuadraticForm ℝ V)
    {Y : Submodule ℝ V} (b : Module.Basis (Fin k) ℝ Y) (a : Fin k → ℝ) :
    Q (b.equivFun.symm a : V) =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, a i * a j * Q.polarBilin (b i : V) (b j : V) := by
  have hcoe : (b.equivFun.symm a : V) = ∑ i : Fin k, a i • (b i : V) := by
    simp [Module.Basis.equivFun_symm_apply]
  rw [hcoe]
  exact quadraticForm_sum_smul Q (fun i ↦ (b i : V)) a

/-- Any real quadratic form `Q : QuadraticForm ℝ V` is continuous in the coordinates of a finite
basis `b : Module.Basis (Fin k) ℝ Y` on a submodule `Y : Submodule ℝ V`. -/
theorem continuous_quadraticForm_basis_equivFun_symm {k : ℕ} (Q : QuadraticForm ℝ V)
    {Y : Submodule ℝ V} (b : Module.Basis (Fin k) ℝ Y) :
    Continuous (fun a : Fin k → ℝ ↦ Q (b.equivFun.symm a : V)) := by
  have heq : (fun a : Fin k → ℝ ↦ Q (b.equivFun.symm a : V)) =
      fun a ↦ (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k,
        a i * a j * Q.polarBilin (b i : V) (b j : V) :=
    funext (quadraticForm_basis_equivFun_symm_eq Q b)
  rw [heq]
  fun_prop

private lemma tendsto_sum_zero {ι α : Type*} {l : Filter ι} (s : Finset α) (f : α → ι → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 0)) :
    Tendsto (fun t ↦ ∑ a ∈ s, f a t) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have hfa : Tendsto (f a) l (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have hfs : Tendsto (fun t ↦ ∑ x ∈ s, f x t) l (𝓝 0) :=
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    simpa [Finset.sum_insert ha] using hfa.add hfs

/-- Pointwise convergence $Q_t \to Q$ of real quadratic forms along a filter $l$ implies uniform
convergence on the unit sphere `Metric.sphere 0 1` in the coordinates of any finite basis
`b : Module.Basis (Fin k) ℝ Y`. -/
theorem tendstoUniformlyOn_quadraticForm_basis_sphere {ι : Type*} {l : Filter ι} {k : ℕ}
    {Q_t : ι → QuadraticForm ℝ V} {Q : QuadraticForm ℝ V}
    (hlim : ∀ v : V, Tendsto (fun t ↦ Q_t t v) l (𝓝 (Q v)))
    {Y : Submodule ℝ V} (b : Module.Basis (Fin k) ℝ Y) :
    TendstoUniformlyOn (fun t (a : Fin k → ℝ) ↦ Q_t t (b.equivFun.symm a : V))
      (fun a : Fin k → ℝ ↦ Q (b.equivFun.symm a : V)) l (Metric.sphere 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hpolar : ∀ i j : Fin k,
      Tendsto (fun t ↦ |(Q_t t).polarBilin (b i : V) (b j : V) - Q.polarBilin (b i : V) (b j : V)|)
        l (𝓝 0) := fun i j ↦ by
    have h1 : Tendsto (fun t ↦ (Q_t t).polarBilin (b i : V) (b j : V)) l
        (𝓝 (Q.polarBilin (b i : V) (b j : V))) := by
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      exact ((hlim ((b i : V) + (b j : V))).sub (hlim (b i : V))).sub (hlim (b j : V))
    simpa [sub_self] using (h1.sub_const (Q.polarBilin (b i : V) (b j : V))).abs
  have hsum : Tendsto
      (fun t ↦ (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k,
        |(Q_t t).polarBilin (b i : V) (b j : V) - Q.polarBilin (b i : V) (b j : V)|)
      l (𝓝 0) := by
    have hdouble : Tendsto
        (fun t ↦ ∑ i : Fin k, ∑ j : Fin k,
          |(Q_t t).polarBilin (b i : V) (b j : V) - Q.polarBilin (b i : V) (b j : V)|)
        l (𝓝 0) :=
      tendsto_sum_zero Finset.univ _ fun i _ ↦
        tendsto_sum_zero Finset.univ _ fun j _ ↦ hpolar i j
    simpa using hdouble.const_mul (1 / 2 : ℝ)
  filter_upwards [hsum (Iio_mem_nhds hε)] with t ht a ha
  rw [Metric.mem_sphere, dist_zero_right] at ha
  rw [Real.dist_eq, abs_sub_comm, quadraticForm_basis_equivFun_symm_eq (Q_t t) b a,
    quadraticForm_basis_equivFun_symm_eq Q b a]
  let d : Fin k → Fin k → ℝ := fun i j ↦
    (Q_t t).polarBilin (b i : V) (b j : V) - Q.polarBilin (b i : V) (b j : V)
  have hdiff :
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, a i * a j * (Q_t t).polarBilin (b i : V) (b j : V) -
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, a i * a j * Q.polarBilin (b i : V) (b j : V) =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, a i * a j * d i j := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [d]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht
  calc
    |∑ i : Fin k, ∑ j : Fin k, a i * a j * d i j|
      ≤ ∑ i : Fin k, |∑ j : Fin k, a i * a j * d i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, |a i * a j * d i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, |d i j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hi : |a i| ≤ 1 := by simpa [Real.norm_eq_abs, ha] using norm_le_pi_norm a i
        have hj : |a j| ≤ 1 := by simpa [Real.norm_eq_abs, ha] using norm_le_pi_norm a j
        have hij : |a i| * |a j| ≤ 1 := by nlinarith [abs_nonneg (a i), abs_nonneg (a j)]
        simpa using mul_le_mul_of_nonneg_right hij (abs_nonneg (d i j))

/-- Persistence of finite-dimensional negative-definite subspaces under pointwise convergence of
real quadratic forms: if $Q_t(v) \to Q(v)$ along a filter $l$ for every $v \in V$ and $Y \le V$ is
finite-dimensional and $Q$-negative-definite, then $Y$ is eventually $Q_t$-negative-definite along
$l$. -/
theorem eventually_isNegDefOn_of_tendsto {ι : Type*} {l : Filter ι}
    {Q_t : ι → QuadraticForm ℝ V} {Q : QuadraticForm ℝ V}
    (hlim : ∀ v : V, Tendsto (fun t ↦ Q_t t v) l (𝓝 (Q v)))
    {Y : Submodule ℝ V} [FiniteDimensional ℝ Y] (hY : Y.IsNegDefOn Q) :
    ∀ᶠ t in l, Y.IsNegDefOn (Q_t t) := by
  set k := Module.finrank ℝ Y with hk_def
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hbot : Y = ⊥ := Submodule.finrank_eq_zero.mp hk0
    subst hbot
    exact Eventually.of_forall fun t ↦ isNegDefOn_bot (Q_t t)
  · let b : Module.Basis (Fin k) ℝ Y := (Module.finBasis ℝ Y).reindex (finCongr hk_def.symm)
    let S : Set (Fin k → ℝ) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨Pi.single ⟨0, hk_pos⟩ (1 : ℝ), ?_⟩
      simp [S, Pi.norm_single]
    have hcont : Continuous (fun a : Fin k → ℝ ↦ Q (b.equivFun.symm a : V)) :=
      continuous_quadraticForm_basis_equivFun_symm Q b
    obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont.continuousOn
    have ha₀_ne : a₀ ≠ 0 := by
      intro h0
      simp [S, h0] at ha₀_mem
    have hba₀_ne : (b.equivFun.symm a₀ : V) ≠ 0 := by
      intro h0
      exact ha₀_ne (b.equivFun.symm.injective ((Subtype.ext h0).trans (map_zero _).symm))
    have hmax_neg : Q (b.equivFun.symm a₀ : V) < 0 := hY _ (b.equivFun.symm a₀).2 hba₀_ne
    have hε_pos : 0 < -Q (b.equivFun.symm a₀ : V) := neg_pos.mpr hmax_neg
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_quadraticForm_basis_sphere hlim b) (-Q (b.equivFun.symm a₀ : V)) hε_pos
    filter_upwards [hunif] with t ht
    rw [isNegDefOn_iff]
    intro y hy hy_ne
    let a : Fin k → ℝ := b.equivFun ⟨y, hy⟩
    have ha_ne : a ≠ 0 := by
      intro h0
      have hy0 : (⟨y, hy⟩ : Y) = 0 := b.equivFun.injective (h0.trans (map_zero _).symm)
      exact hy_ne (congrArg Subtype.val hy0)
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    let u : Fin k → ℝ := ‖a‖⁻¹ • a
    have hu_mem : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ ha_pos.ne']
    have hdist := ht u hu_mem
    rw [Real.dist_eq] at hdist
    have hQu_le : Q (b.equivFun.symm u : V) ≤ Q (b.equivFun.symm a₀ : V) := ha₀_max hu_mem
    have hQtu_neg : Q_t t (b.equivFun.symm u : V) < 0 := by
      have hsub : Q_t t (b.equivFun.symm u : V) - Q (b.equivFun.symm u : V) <
          -Q (b.equivFun.symm a₀ : V) := by
        rw [abs_sub_comm] at hdist
        exact (le_abs_self _).trans_lt hdist
      linarith
    have hy_eq : y = ‖a‖ • (b.equivFun.symm u : V) := by
      have h1 : (⟨y, hy⟩ : Y) = ‖a‖ • b.equivFun.symm u := by
        rw [show b.equivFun.symm u = ‖a‖⁻¹ • b.equivFun.symm a from map_smul _ _ _,
          smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
        exact (b.equivFun.symm_apply_apply ⟨y, hy⟩).symm
      exact congrArg Subtype.val h1
    rw [hy_eq, (Q_t t).map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (mul_pos ha_pos ha_pos) hQtu_neg

/-- Under pointwise convergence $Q_t \to Q$ of real quadratic forms along a filter $l$, the
`Module.finrank` of any finite-dimensional $Q$-negative-definite subspace $Y \le V$ eventually
bounds `enatMorseIndex (Q_t t)` from below. -/
theorem eventually_finrank_le_enatMorseIndex_of_tendsto {ι : Type*} {l : Filter ι}
    {Q_t : ι → QuadraticForm ℝ V} {Q : QuadraticForm ℝ V}
    (hlim : ∀ v : V, Tendsto (fun t ↦ Q_t t v) l (𝓝 (Q v)))
    {Y : Submodule ℝ V} [FiniteDimensional ℝ Y] (hY : Y.IsNegDefOn Q) :
    ∀ᶠ t in l, (Module.finrank ℝ Y : ℕ∞) ≤ enatMorseIndex (Q_t t) :=
  (eventually_isNegDefOn_of_tendsto hlim hY).mono fun _ h ↦
    finrank_le_enatMorseIndex_of_isNegDefOn h

/-- Lower semicontinuity of `Submodule.enatMorseIndex` under pointwise convergence of real
quadratic forms: for every finite $n \in \mathbb{N}$ with
$n \le \mathrm{Ind}_{\mathbb{N}_\infty}(Q)$, eventually along $l$ one has
$n \le \mathrm{Ind}_{\mathbb{N}_\infty}(Q_t)$. -/
theorem eventually_le_enatMorseIndex_of_tendsto {ι : Type*} {l : Filter ι}
    {Q_t : ι → QuadraticForm ℝ V} {Q : QuadraticForm ℝ V}
    (hlim : ∀ v : V, Tendsto (fun t ↦ Q_t t v) l (𝓝 (Q v)))
    {n : ℕ} (hn : (n : ℕ∞) ≤ enatMorseIndex Q) :
    ∀ᶠ t in l, (n : ℕ∞) ≤ enatMorseIndex (Q_t t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Eventually.of_forall fun _ ↦ bot_le
  · have hlt : ((n - 1 : ℕ) : ℕ∞) < enatMorseIndex Q :=
      lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.sub_lt hn_pos Nat.one_pos)) hn
    have hex : ∃ (Y : Submodule ℝ V) (_ : FiniteDimensional ℝ Y),
        Y.IsNegDefOn Q ∧ n ≤ Module.finrank ℝ Y := by
      by_contra! hall
      have hle : enatMorseIndex Q ≤ ((n - 1 : ℕ) : ℕ∞) := by
        rw [enatMorseIndex_le_iff]
        intro Y _ hY
        exact ENat.natCast_le_natCast.mpr (Nat.le_sub_one_of_lt (hall Y ‹_› hY))
      exact not_lt_of_ge hle hlt
    obtain ⟨Y, _, hY, hY_rank⟩ := hex
    exact (eventually_finrank_le_enatMorseIndex_of_tendsto hlim hY).mono fun t ht ↦
      (ENat.natCast_le_natCast.mpr hY_rank).trans ht

/-- General one-sided convergence of `Submodule.enatMorseIndex`: if real quadratic forms $Q_t$
converge pointwise along a filter $l$ to $Q$ and eventually satisfy $Q \le Q_t$ pointwise, then
`enatMorseIndex (Q_t t)` converges along $l$ to `enatMorseIndex Q` in `ℕ∞` with the order
topology. -/
theorem tendsto_enatMorseIndex_of_le_of_tendsto {ι : Type*} {l : Filter ι}
    {Q_t : ι → QuadraticForm ℝ V} {Q : QuadraticForm ℝ V}
    (hge : ∀ᶠ t in l, ∀ v : V, Q v ≤ Q_t t v)
    (hlim : ∀ v : V, Tendsto (fun t ↦ Q_t t v) l (𝓝 (Q v))) :
    Tendsto (fun t ↦ enatMorseIndex (Q_t t)) l (𝓝 (enatMorseIndex Q)) := by
  by_cases htop : enatMorseIndex Q = ⊤
  · rw [htop, ENat.tendsto_nhds_top_iff_natCast_lt]
    intro n
    have hn : ((n + 1 : ℕ) : ℕ∞) ≤ enatMorseIndex Q := by rw [htop]; exact le_top
    exact (eventually_le_enatMorseIndex_of_tendsto hlim hn).mono fun t ht ↦
      lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)) ht
  · rw [ENat.nhds_eq_pure htop, tendsto_pure]
    lift enatMorseIndex Q to ℕ using htop with m hm
    have hlow := eventually_le_enatMorseIndex_of_tendsto hlim hm.le
    have hup : ∀ᶠ t in l, enatMorseIndex (Q_t t) ≤ (m : ℕ∞) :=
      hge.mono fun t ht ↦ (enatMorseIndex_anti ht).trans_eq hm.symm
    filter_upwards [hlow, hup] with t hlt hgt
    exact le_antisymm hgt hlt

/-- Eventual stabilization of `Submodule.enatMorseIndex`: if real quadratic forms $Q_t$ converge
pointwise along a filter $l$ to $Q$, eventually satisfy $Q \le Q_t$, and
`enatMorseIndex Q ≠ ⊤`, then eventually `enatMorseIndex (Q_t t) = enatMorseIndex Q`. -/
theorem eventually_enatMorseIndex_eq_of_le_of_tendsto {ι : Type*} {l : Filter ι}
    {Q_t : ι → QuadraticForm ℝ V} {Q : QuadraticForm ℝ V}
    (hge : ∀ᶠ t in l, ∀ v : V, Q v ≤ Q_t t v)
    (hlim : ∀ v : V, Tendsto (fun t ↦ Q_t t v) l (𝓝 (Q v)))
    (hfin : enatMorseIndex Q ≠ ⊤) :
    ∀ᶠ t in l, enatMorseIndex (Q_t t) = enatMorseIndex Q := by
  have ht := tendsto_enatMorseIndex_of_le_of_tendsto hge hlim
  rwa [ENat.nhds_eq_pure hfin, tendsto_pure] at ht

private lemma le_of_antitone_of_tendsto {Q_t : ℝ → QuadraticForm ℝ V} {Q : QuadraticForm ℝ V}
    (hanti : ∀ t s, 0 < t → t ≤ s → ∀ v, Q_t s v ≤ Q_t t v)
    (hlim : ∀ v, Tendsto (fun t ↦ Q_t t v) atTop (𝓝 (Q v))) :
    ∀ t, 0 < t → ∀ v, Q v ≤ Q_t t v := by
  intro t ht v
  refine le_of_tendsto (hlim v) ?_
  filter_upwards [eventually_ge_atTop t] with s hts
  exact hanti t s ht hts v

/-- Monotonicity of `Submodule.enatMorseIndex` for an antitone family of functionals $Q_t$ on
$(0, \infty)$ bounded below by $Q$: `enatMorseIndex (Q_t t)` is monotone in $t > 0$ and bounded
above by `enatMorseIndex Q`. -/
theorem enatMorseIndex_mono_of_antitone {Q_t : ℝ → V → ℝ} {Q : V → ℝ}
    (hanti : ∀ t s, 0 < t → t ≤ s → ∀ v, Q_t s v ≤ Q_t t v)
    (hge : ∀ t, 0 < t → ∀ v, Q v ≤ Q_t t v) :
    (∀ t s, 0 < t → t ≤ s → enatMorseIndex (Q_t t) ≤ enatMorseIndex (Q_t s)) ∧
      (∀ t, 0 < t → enatMorseIndex (Q_t t) ≤ enatMorseIndex Q) :=
  ⟨fun t s ht hts ↦ enatMorseIndex_anti (hanti t s ht hts),
    fun t ht ↦ enatMorseIndex_anti (hge t ht)⟩

/-- Antitone convergence theorem for `Submodule.enatMorseIndex`: if $Q_t : \mathbb{R} \to
\mathrm{QuadraticForm}\,\mathbb{R}\,V$ is antitone on $(0, \infty)$ and converges pointwise to $Q$
as $t \to \infty$, then `enatMorseIndex (Q_t t)` converges to `enatMorseIndex Q` in `ℕ∞`. -/
theorem tendsto_enatMorseIndex_of_antitone {Q_t : ℝ → QuadraticForm ℝ V} {Q : QuadraticForm ℝ V}
    (hanti : ∀ t s, 0 < t → t ≤ s → ∀ v, Q_t s v ≤ Q_t t v)
    (hlim : ∀ v, Tendsto (fun t ↦ Q_t t v) atTop (𝓝 (Q v))) :
    Tendsto (fun t ↦ enatMorseIndex (Q_t t)) atTop (𝓝 (enatMorseIndex Q)) := by
  have hge : ∀ᶠ t in atTop, ∀ v : V, Q v ≤ Q_t t v := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact le_of_antitone_of_tendsto hanti hlim t ht
  exact tendsto_enatMorseIndex_of_le_of_tendsto hge hlim

/-- Eventual stabilization of `Submodule.enatMorseIndex` for an antitone family of real quadratic
forms $Q_t$ on $(0, \infty)$ converging pointwise to a quadratic form $Q$ with finite Morse
index. -/
theorem eventually_enatMorseIndex_eq_of_antitone {Q_t : ℝ → QuadraticForm ℝ V}
    {Q : QuadraticForm ℝ V}
    (hanti : ∀ t s, 0 < t → t ≤ s → ∀ v, Q_t s v ≤ Q_t t v)
    (hlim : ∀ v, Tendsto (fun t ↦ Q_t t v) atTop (𝓝 (Q v)))
    (hfin : enatMorseIndex Q ≠ ⊤) :
    ∀ᶠ t in atTop, enatMorseIndex (Q_t t) = enatMorseIndex Q := by
  have hge : ∀ᶠ t in atTop, ∀ v : V, Q v ≤ Q_t t v := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact le_of_antitone_of_tendsto hanti hlim t ht
  exact eventually_enatMorseIndex_eq_of_le_of_tendsto hge hlim hfin

/-- Positive-index equivalence for an antitone family of real quadratic forms $Q_t$ on $(0, \infty)$
converging pointwise to $Q$: $1 \le \mathrm{Ind}_{\mathbb{N}_\infty}(Q)$ holds if and only if
$1 \le \mathrm{Ind}_{\mathbb{N}_\infty}(Q_t)$ eventually as $t \to \infty$. -/
theorem one_le_enatMorseIndex_iff_eventually {Q_t : ℝ → QuadraticForm ℝ V} {Q : QuadraticForm ℝ V}
    (hanti : ∀ t s, 0 < t → t ≤ s → ∀ v, Q_t s v ≤ Q_t t v)
    (hlim : ∀ v, Tendsto (fun t ↦ Q_t t v) atTop (𝓝 (Q v))) :
    1 ≤ enatMorseIndex Q ↔ ∀ᶠ t in atTop, 1 ≤ enatMorseIndex (Q_t t) := by
  constructor
  · intro h1
    simpa only [Nat.cast_one] using
      eventually_le_enatMorseIndex_of_tendsto hlim (n := 1) (by simpa using h1)
  · intro hev
    obtain ⟨t, ht_pos, ht1⟩ := (eventually_gt_atTop (0 : ℝ) |>.and hev).exists
    exact ht1.trans (enatMorseIndex_anti (le_of_antitone_of_tendsto hanti hlim t ht_pos))

/-- Positive-index existential equivalence for an antitone family of real quadratic forms $Q_t$ on
$(0, \infty)$ converging pointwise to $Q$: $1 \le \mathrm{Ind}_{\mathbb{N}_\infty}(Q)$ holds if and
only if there exists $t > 0$ with $1 \le \mathrm{Ind}_{\mathbb{N}_\infty}(Q_t)$. -/
theorem one_le_enatMorseIndex_iff_exists_pos {Q_t : ℝ → QuadraticForm ℝ V} {Q : QuadraticForm ℝ V}
    (hanti : ∀ t s, 0 < t → t ≤ s → ∀ v, Q_t s v ≤ Q_t t v)
    (hlim : ∀ v, Tendsto (fun t ↦ Q_t t v) atTop (𝓝 (Q v))) :
    1 ≤ enatMorseIndex Q ↔ ∃ t > 0, 1 ≤ enatMorseIndex (Q_t t) := by
  rw [one_le_enatMorseIndex_iff_eventually hanti hlim]
  constructor
  · intro hev
    exact (eventually_gt_atTop (0 : ℝ) |>.and hev).exists
  · rintro ⟨t, ht_pos, ht1⟩
    filter_upwards [eventually_ge_atTop t] with s hts
    exact ht1.trans (enatMorseIndex_anti (hanti t s ht_pos hts))

end QuadraticFormLimit

/-! ### Product-space projection and Schur-complement / minimizing-lift index identity -/

section ProductSpace

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

/-- If $L : V_1 \times V_2 \to \mathbb{R}$ is nonnegative on $\{0\} \times V_2$, then the first
coordinate projection `LinearMap.fst ℝ V₁ V₂` is injective on every $L$-negative-definite submodule
$U \le V_1 \times V_2$. -/
theorem injOn_fst_of_isNegDefOn_prod {L : V₁ × V₂ → ℝ} (h2 : ∀ v₂ : V₂, 0 ≤ L (0, v₂))
    {U : Submodule ℝ (V₁ × V₂)} (hU : U.IsNegDefOn L) :
    Set.InjOn (LinearMap.fst ℝ V₁ V₂) (U : Set (V₁ × V₂)) := by
  intro u₁ hu₁ u₂ hu₂ heq
  by_contra hne
  have hsub_mem : u₁ - u₂ ∈ U := U.sub_mem hu₁ hu₂
  have hsub_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have hneg : L (u₁ - u₂) < 0 := hU (u₁ - u₂) hsub_mem hsub_ne
  have hfst : (u₁ - u₂).1 = 0 := sub_eq_zero.mpr heq
  have hpair : u₁ - u₂ = (0, (u₁ - u₂).2) := Prod.ext hfst rfl
  rw [hpair] at hneg
  exact not_lt_of_ge (h2 (u₁ - u₂).2) hneg

/-- If $L : V_1 \times V_2 \to \mathbb{R}$ is nonnegative on $\{0\} \times V_2$ and $U \le
V_1 \times V_2$ is $L$-negative-definite, then projecting $U$ to $V_1$ preserves `Module.finrank`.
-/
theorem finrank_map_fst_of_isNegDefOn_prod {L : V₁ × V₂ → ℝ} (h2 : ∀ v₂ : V₂, 0 ≤ L (0, v₂))
    {U : Submodule ℝ (V₁ × V₂)} (hU : U.IsNegDefOn L) :
    Module.finrank ℝ (U.map (LinearMap.fst ℝ V₁ V₂)) = Module.finrank ℝ U := by
  let f : U →ₗ[ℝ] V₁ := (LinearMap.fst ℝ V₁ V₂).comp U.subtype
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (injOn_fst_of_isNegDefOn_prod h2 hU x.2 y.2 hxy)
  have hrange : LinearMap.range f = U.map (LinearMap.fst ℝ V₁ V₂) := by
    ext v₁
    simp [f, Submodule.mem_map]
  rw [← hrange]
  exact (LinearEquiv.ofInjective f hf_inj).symm.finrank_eq

/-- If $L : V_1 \times V_2 \to \mathbb{R}$ is nonnegative on $\{0\} \times V_2$, then
`enatMorseIndex L` is bounded above by `(Module.rank ℝ V₁).toENat`. -/
theorem enatMorseIndex_prod_le_rank_fst {L : V₁ × V₂ → ℝ} (h2 : ∀ v₂ : V₂, 0 ≤ L (0, v₂)) :
    enatMorseIndex L ≤ (Module.rank ℝ V₁).toENat := by
  rw [enatMorseIndex_le_iff]
  intro U _ hU
  let Y : Submodule ℝ V₁ := U.map (LinearMap.fst ℝ V₁ V₂)
  have hY_fd : FiniteDimensional ℝ Y := Module.Finite.map U (LinearMap.fst ℝ V₁ V₂)
  rw [← finrank_map_fst_of_isNegDefOn_prod h2 hU, ← Cardinal.toENat_nat,
    Module.finrank_eq_rank ℝ Y]
  exact OrderHomClass.mono Cardinal.toENat (Submodule.rank_le Y)

/-- Product-space Morse-index upper bound: if $Q_1(v_1) \le L(v_1, v_2)$ for all $(v_1, v_2)$ and
$0 \le L(0, v_2)$ for all $v_2$, then `enatMorseIndex L ≤ enatMorseIndex Q₁`. -/
theorem enatMorseIndex_prod_le_of_le {L : V₁ × V₂ → ℝ} {Q₁ : V₁ → ℝ}
    (hle : ∀ v₁ v₂, Q₁ v₁ ≤ L (v₁, v₂)) (h2 : ∀ v₂ : V₂, 0 ≤ L (0, v₂)) :
    enatMorseIndex L ≤ enatMorseIndex Q₁ := by
  rw [enatMorseIndex_le_iff]
  intro U _ hU
  let Y : Submodule ℝ V₁ := U.map (LinearMap.fst ℝ V₁ V₂)
  have hY_fd : FiniteDimensional ℝ Y := Module.Finite.map U (LinearMap.fst ℝ V₁ V₂)
  have hY_neg : Y.IsNegDefOn Q₁ := by
    rw [isNegDefOn_iff]
    rintro _ ⟨⟨v₁, v₂⟩, hu, rfl⟩ hv₁_ne
    have hu_ne : (v₁, v₂) ≠ 0 := fun h0 ↦ hv₁_ne (congrArg Prod.fst h0)
    exact (hle v₁ v₂).trans_lt (hU (v₁, v₂) hu hu_ne)
  rw [← finrank_map_fst_of_isNegDefOn_prod h2 hU]
  exact finrank_le_enatMorseIndex_of_isNegDefOn hY_neg

/-- Schur-complement / subspace minimizing-lift index identity: if $Q_1(v_1) \le L(v_1, v_2)$ for
all $(v_1, v_2)$, $0 \le L(0, v_2)$ for all $v_2$, and every finite-dimensional $Q_1$-negative-
definite subspace $Y \le V_1$ admits a linear lift $T : Y \to_{\mathbb{R}} V_2$ with
$L(y, T y) \le Q_1(y)$, then `enatMorseIndex L = enatMorseIndex Q₁`. -/
theorem enatMorseIndex_prod_eq_of_subspace_lift {L : V₁ × V₂ → ℝ} {Q₁ : V₁ → ℝ}
    (hle : ∀ v₁ v₂, Q₁ v₁ ≤ L (v₁, v₂)) (h2 : ∀ v₂ : V₂, 0 ≤ L (0, v₂))
    (hlift : ∀ (Y : Submodule ℝ V₁) [FiniteDimensional ℝ Y], Y.IsNegDefOn Q₁ →
      ∃ T : Y →ₗ[ℝ] V₂, ∀ y : Y, L (y.1, T y) ≤ Q₁ y.1) :
    enatMorseIndex L = enatMorseIndex Q₁ := by
  apply le_antisymm (enatMorseIndex_prod_le_of_le hle h2)
  rw [enatMorseIndex_le_iff]
  intro Y _ hY
  obtain ⟨T, hT⟩ := hlift Y hY
  let G : Y →ₗ[ℝ] V₁ × V₂ := Y.subtype.prod T
  have hG_inj : Function.Injective G := fun y₁ y₂ h ↦
    Subtype.ext (congrArg Prod.fst h)
  let U : Submodule ℝ (V₁ × V₂) := LinearMap.range G
  have hU_fd : FiniteDimensional ℝ U := LinearMap.finiteDimensional_range G
  have hU_rank : Module.finrank ℝ U = Module.finrank ℝ Y :=
    (LinearEquiv.ofInjective G hG_inj).symm.finrank_eq
  have hU_neg : U.IsNegDefOn L := by
    rw [isNegDefOn_iff]
    rintro _ ⟨y, rfl⟩ hu_ne
    have hy_ne : (y : V₁) ≠ 0 := fun h0 ↦ by
      have hy0 : y = 0 := Subtype.ext h0
      exact hu_ne (by rw [hy0, map_zero])
    exact (hT y).trans_lt (hY y.1 y.2 hy_ne)
  rw [← hU_rank]
  exact finrank_le_enatMorseIndex_of_isNegDefOn hU_neg

/-- Global linear minimizing-lift corollary of
`PaperLib.CalculusOfVariations.enatMorseIndex_prod_eq_of_subspace_lift`: if
$Q_1(v_1) \le L(v_1, v_2)$ for all $(v_1, v_2)$, $0 \le L(0, v_2)$ for all $v_2$, and
$T : V_1 \to_{\mathbb{R}} V_2$ satisfies $L(v_1, T v_1) \le Q_1(v_1)$ for all $v_1$, then
`enatMorseIndex L = enatMorseIndex Q₁`. -/
theorem enatMorseIndex_prod_eq_of_linear_lift {L : V₁ × V₂ → ℝ} {Q₁ : V₁ → ℝ}
    (T : V₁ →ₗ[ℝ] V₂) (hle : ∀ v₁ v₂, Q₁ v₁ ≤ L (v₁, v₂)) (h2 : ∀ v₂ : V₂, 0 ≤ L (0, v₂))
    (hT : ∀ v₁ : V₁, L (v₁, T v₁) ≤ Q₁ v₁) :
    enatMorseIndex L = enatMorseIndex Q₁ :=
  enatMorseIndex_prod_eq_of_subspace_lift hle h2 fun Y _ _ ↦ ⟨T.comp Y.subtype, fun y ↦ hT y.1⟩

end ProductSpace

/-! ### Linear-approximation / cutoff invariance -/

section LinearApproximation

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Linear-approximation / cutoff invariance of `Submodule.enatMorseIndex`: if $Q$ is a real
quadratic form on $V$, $W \le V$ is a subspace, and $T : \iota \to (V \to_{\mathbb{R}} W)$ is a
family of linear maps along a nontrivial filter $l$ such that $Q(T_i v) \to Q(v)$ for every
$v \in V$, then $\mathrm{Ind}_{\mathbb{N}_\infty}(Q|_W) = \mathrm{Ind}_{\mathbb{N}_\infty}(Q)$. -/
theorem enatMorseIndex_comp_subtype_eq_of_tendsto_linearMap {ι : Type*} {l : Filter ι} [l.NeBot]
    (Q : QuadraticForm ℝ V) (W : Submodule ℝ V) (T : ι → V →ₗ[ℝ] W)
    (hlim : ∀ v : V, Tendsto (fun i ↦ Q (T i v)) l (𝓝 (Q v))) :
    enatMorseIndex (Q ∘ W.subtype) = enatMorseIndex Q := by
  apply le_antisymm (enatMorseIndex_comp_subtype_le Q W)
  rw [enatMorseIndex_le_iff]
  intro Y _ hY
  let Q_i : ι → QuadraticForm ℝ V := fun i ↦ Q.comp (W.subtype.comp (T i))
  have hQ_lim : ∀ v : V, Tendsto (fun i ↦ Q_i i v) l (𝓝 (Q v)) := hlim
  obtain ⟨i, hi⟩ := (eventually_isNegDefOn_of_tendsto hQ_lim hY).exists
  let f : Y →ₗ[ℝ] W := (T i).comp Y.subtype
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    by_contra hy_ne
    have hy1_ne : (y : V) ≠ 0 := fun h0 ↦ hy_ne (Subtype.ext h0)
    have hneg : Q_i i y.1 < 0 := hi y.1 y.2 hy1_ne
    have hzero : Q_i i y.1 = 0 := by
      change Q (W.subtype (f y)) = 0
      rw [LinearMap.mem_ker.mp hy, map_zero, map_zero]
    linarith
  let Z : Submodule ℝ W := LinearMap.range f
  have hZ_fd : FiniteDimensional ℝ Z := LinearMap.finiteDimensional_range f
  have hZ_rank : Module.finrank ℝ Z = Module.finrank ℝ Y :=
    (LinearEquiv.ofInjective f hf_inj).symm.finrank_eq
  have hZ_neg : Z.IsNegDefOn (Q ∘ W.subtype) := by
    rw [isNegDefOn_iff]
    rintro _ ⟨y, rfl⟩ hz_ne
    have hy1_ne : (y : V) ≠ 0 := fun h0 ↦ by
      have hy0 : y = 0 := Subtype.ext h0
      exact hz_ne (by rw [hy0, map_zero])
    exact hi y.1 y.2 hy1_ne
  rw [← hZ_rank]
  exact finrank_le_enatMorseIndex_of_isNegDefOn hZ_neg

end LinearApproximation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private def finTwoCoord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finTwoCoord_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    finTwoCoord i x = x i := rfl

private def finTwoDiagQF (c₀ c₁ : ℝ) : QuadraticForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  c₀ • QuadraticMap.sq.comp (finTwoCoord 0) + c₁ • QuadraticMap.sq.comp (finTwoCoord 1)

private lemma finTwoDiagQF_apply (c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    finTwoDiagQF c₀ c₁ x = c₀ * x 0 ^ 2 + c₁ * x 1 ^ 2 := by
  simp [finTwoDiagQF, finTwoCoord_apply, QuadraticMap.sq_apply, sq]

private lemma enatMorseIndex_finTwoDiagQF_neg_one_one :
    enatMorseIndex (finTwoDiagQF (-1) 1) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by have h0 := he₀_0; rw [h] at h0; simp at h0
  have hQe₀ : finTwoDiagQF (-1) 1 e₀ < 0 := by
    rw [finTwoDiagQF_apply, he₀_0, he₀_1]; norm_num
  refine enatMorseIndex_eq_one_of_neg_and_nonneg_on_ker
    (fun r _ ↦ by rw [(finTwoDiagQF (-1) 1).map_smul, smul_eq_mul, sq]) he₀_ne hQe₀
    (finTwoCoord 0) ?_
  intro ψ hψ _
  have hψ0 : ψ 0 = 0 := hψ
  rw [finTwoDiagQF_apply, hψ0]
  positivity

/-- Non-vacuity witness on the `[Nontrivial]` carrier `EuclideanSpace ℝ (Fin 2)` exhibiting an
antitone family of quadratic forms $Q_t$ converging pointwise to $Q$ as $t \to \infty$ whose
extended Morse index jumps strictly from `0` (at $t = 1$) to `1` (eventually and in the limit). -/
theorem exists_euclideanSpace_fin_two_antitone_morseIndex_jump :
    ∃ (Q_t : ℝ → QuadraticForm ℝ (EuclideanSpace ℝ (Fin 2)))
      (Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ t s, 0 < t → t ≤ s → ∀ x, Q_t s x ≤ Q_t t x) ∧
      (∀ x, Tendsto (fun t ↦ Q_t t x) atTop (𝓝 (Q x))) ∧
      enatMorseIndex (Q_t 1) = 0 ∧
      enatMorseIndex Q = 1 ∧
      (∀ᶠ t in atTop, enatMorseIndex (Q_t t) = 1) ∧
      Tendsto (fun t ↦ enatMorseIndex (Q_t t)) atTop (𝓝 1) := by
  let Q_t : ℝ → QuadraticForm ℝ (EuclideanSpace ℝ (Fin 2)) := fun t ↦ finTwoDiagQF (1 / t - 1) 1
  let Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin 2)) := finTwoDiagQF (-1) 1
  have hanti : ∀ t s, 0 < t → t ≤ s → ∀ x, Q_t s x ≤ Q_t t x := by
    intro t s ht hts x
    simp only [Q_t, finTwoDiagQF_apply]
    have hinv : 1 / s ≤ 1 / t := one_div_le_one_div_of_le ht hts
    nlinarith [sq_nonneg (x 0)]
  have hlim : ∀ x, Tendsto (fun t ↦ Q_t t x) atTop (𝓝 (Q x)) := by
    intro x
    simp only [Q_t, Q, finTwoDiagQF_apply]
    have h0 : Tendsto (fun t : ℝ ↦ (1 / t - 1) * x 0 ^ 2 + 1 * x 1 ^ 2) atTop
        (𝓝 ((0 - 1) * x 0 ^ 2 + 1 * x 1 ^ 2)) :=
      (((tendsto_const_nhds.div_atTop tendsto_id).sub_const 1).mul_const _).add_const _
    simpa using h0
  have hind1 : enatMorseIndex (Q_t 1) = 0 := by
    refine enatMorseIndex_eq_zero_of_nonneg fun x _ ↦ ?_
    simp only [Q_t, finTwoDiagQF_apply]
    nlinarith [sq_nonneg (x 1)]
  have hindQ : enatMorseIndex Q = 1 := enatMorseIndex_finTwoDiagQF_neg_one_one
  have hev : ∀ᶠ t in atTop, enatMorseIndex (Q_t t) = 1 := by
    simpa only [hindQ] using
      eventually_enatMorseIndex_eq_of_antitone hanti hlim (by rw [hindQ]; exact ENat.one_ne_top)
  have htend : Tendsto (fun t ↦ enatMorseIndex (Q_t t)) atTop (𝓝 1) := by
    simpa only [hindQ] using tendsto_enatMorseIndex_of_antitone hanti hlim
  exact ⟨Q_t, Q, hanti, hlim, hind1, hindQ, hev, htend⟩

/-- Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`
demonstrating (1) Schur-complement Morse-index equality with a nontrivial off-diagonal coupling and
(2) sharpness of the positive-semidefiniteness hypothesis on $\{0\} \times V_2$: dropping it breaks
projection injectivity and strictly violates the rank bound `(Module.rank ℝ V₁).toENat`. -/
theorem exists_euclideanSpace_fin_two_prod_schur_and_sharpness :
    let E := EuclideanSpace ℝ (Fin 2)
    (∃ (L : QuadraticForm ℝ (E × E)) (Q₁ : QuadraticForm ℝ E),
      (∀ y : E, 0 ≤ L (0, y)) ∧
      (∀ x y : E, Q₁ x ≤ L (x, y)) ∧
      enatMorseIndex L = 1 ∧
      enatMorseIndex Q₁ = 1) ∧
    (∃ L_bad : QuadraticForm ℝ (E × E),
      ¬ (∀ y : E, 0 ≤ L_bad (0, y)) ∧
      (⊤ : Submodule ℝ (E × E)).IsNegDefOn L_bad ∧
      ¬ Set.InjOn (LinearMap.fst ℝ E E) (⊤ : Submodule ℝ (E × E)) ∧
      (Module.rank ℝ E).toENat < enatMorseIndex L_bad) := by
  intro E
  let fst : E × E →ₗ[ℝ] E := LinearMap.fst ℝ E E
  let snd : E × E →ₗ[ℝ] E := LinearMap.snd ℝ E E
  let Q₁ : QuadraticForm ℝ E := finTwoDiagQF (-1) 1
  let L : QuadraticForm ℝ (E × E) :=
    Q₁.comp fst +
      QuadraticMap.sq.comp ((finTwoCoord 0).comp (snd - fst)) +
      QuadraticMap.sq.comp ((finTwoCoord 1).comp (snd - fst))
  have hL_apply : ∀ x y : E,
      L (x, y) = Q₁ x + (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := fun x y ↦ by
    simp [L, fst, snd, finTwoCoord_apply, QuadraticMap.sq_apply, sq]; rfl
  have hQ₁_ind : enatMorseIndex Q₁ = 1 := enatMorseIndex_finTwoDiagQF_neg_one_one
  have hL_h2 : ∀ y : E, 0 ≤ L (0, y) := fun y ↦ by rw [hL_apply, map_zero]; positivity
  have hL_hle : ∀ x y : E, Q₁ x ≤ L (x, y) := fun x y ↦ by
    rw [hL_apply]; nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
  have hL_eq : enatMorseIndex L = enatMorseIndex Q₁ :=
    enatMorseIndex_prod_eq_of_linear_lift (LinearMap.id : E →ₗ[ℝ] E) hL_hle hL_h2 fun x ↦ by
      rw [LinearMap.id_apply, hL_apply]; simp
  let L_bad : QuadraticForm ℝ (E × E) :=
    (finTwoDiagQF (-1) (-1)).comp fst + (finTwoDiagQF (-1) (-1)).comp snd
  have hL_bad_apply : ∀ x y : E,
      L_bad (x, y) = -(x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2) := fun x y ↦ by
    simp only [L_bad, add_apply, QuadraticMap.comp_apply, fst, snd,
      LinearMap.fst_apply, LinearMap.snd_apply, finTwoDiagQF_apply]; ring
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by have h0 := he₀_0; rw [h] at h0; simp at h0
  have hnot_h2 : ¬ (∀ y : E, 0 ≤ L_bad (0, y)) := fun h ↦ by
    have h0 := h e₀; rw [hL_bad_apply] at h0
    simp only [PiLp.zero_apply, he₀_0, he₀_1] at h0; norm_num at h0
  have htop_neg : (⊤ : Submodule ℝ (E × E)).IsNegDefOn L_bad := by
    rw [isNegDefOn_iff]
    rintro ⟨x, y⟩ _ hne
    rw [hL_bad_apply]
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2 := by
      by_contra! hle
      have h0 : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (y 0), sq_nonneg (y 1)]
      apply hne; ext i
      · fin_cases i <;> simp [h0.1, h0.2.1]
      · fin_cases i <;> simp [h0.2.2.1, h0.2.2.2]
    linarith
  have hnot_inj : ¬ Set.InjOn (LinearMap.fst ℝ E E) (⊤ : Submodule ℝ (E × E)) := fun hinj ↦
    he₀_ne (congrArg Prod.snd (hinj (x₁ := (0, e₀)) (x₂ := (0, 0))
      Submodule.mem_top Submodule.mem_top rfl))
  have hrank_lt : (Module.rank ℝ E).toENat < enatMorseIndex L_bad := by
    have hE_rank : (Module.rank ℝ E).toENat = 2 := by
      rw [← Module.finrank_eq_rank ℝ E, Cardinal.toENat_nat, finrank_euclideanSpace_fin]; rfl
    have h4_le : (4 : ℕ∞) ≤ enatMorseIndex L_bad := by
      have hle := finrank_le_enatMorseIndex_of_isNegDefOn htop_neg
      rw [finrank_top, Module.finrank_prod, finrank_euclideanSpace_fin] at hle
      simpa using hle
    rw [hE_rank]
    exact lt_of_lt_of_le (by decide : (2 : ℕ∞) < 4) h4_le
  exact ⟨⟨L, Q₁, hL_h2, hL_hle, hL_eq.trans hQ₁_ind, hQ₁_ind⟩,
    ⟨L_bad, hnot_h2, htop_neg, hnot_inj, hrank_lt⟩⟩

end Witnesses

end PaperLib.CalculusOfVariations
