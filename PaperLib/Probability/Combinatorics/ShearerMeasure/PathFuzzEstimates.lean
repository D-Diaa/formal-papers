module

public import PaperLib.Probability.Combinatorics.ShearerMeasure.PathFuzz
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Conditional Estimates and Critical-Function Asymptotics on the $k$-Fuzz of $\mathbb{Z}$

Explicit conditional minoration fraction $\mathfrak{f}_k$, path-fuzz ratio convergence,
exponential and logarithmic critical-function asymptotics, two-sided conditional minorations, and
universal $k$-independent random-field lower bounds on $\mathbb{Z}^{(k)}$, $\mathbb{N}^{(k)}$,
and $[n]_{(k)}$.

## Main declarations

- `shearerCondFrac`, `shearerCondFrac_denom_pos`, `shearerCondFrac_nonneg`,
  `shearerCondFrac_pos_of_lt`, `shearerCondFrac_pos_of_gt`, `shearerCondFrac_strictAntiOn`,
  `shearerCondFrac_antitoneOn`, `prod_range_shearerCondFrac`, `prod_Icc_one_shearerCondFrac`.
- `shearerFunction_pathGraph_fuzz_pos`, `shearerFunction_intLineGraph_fuzz_pos`,
  `shearerRoot_pow_le_shearerFunction_pathGraph_fuzz`,
  `tendsto_shearerFunction_pathGraph_fuzz_ratio`,
  `shearerRoot_le_shearerFunction_pathGraph_fuzz_ratio`,
  `exists_shearerFunction_pathGraph_fuzz_le_mul_pow`,
  `tendsto_log_shearerFunction_pathGraph_fuzz_div`.
- `shearerFuzzGap`, `shearerTwoSidedGap`, `shearerCondFrac_twoSidedGap_mul_le_intLineGraph`,
  `shearerCondFrac_le_cond_zero_intLineGraph`, `shearerCondFrac_le_cond_intLineGraph`,
  `shearerCondFrac_le_cond_shearerMeasure_intLineGraph`,
  `shearerRoot_le_cond_shearerMeasure_intLineGraph_Ico`, universal $k$-independent lower bounds on
  `intLineGraph`/`natLineGraph`, and the $k = 1, p = 3 / 4$ witness.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory

/-! ### Explicit conditional fraction function `shearerCondFrac` -/

section ShearerCondFrac

/-- Explicit conditional minoration fraction
$\mathfrak{f}_k(g) = \frac{(g + 1)\xi - g}{g\xi - (g - 1)}$ for $k \ge 1$ and
$\mathfrak{f}_0(g) = \xi$, where $\xi = \mathrm{shearerRoot}\ k\ p$. -/
noncomputable def shearerCondFrac (k : ℕ) (p : ℝ) (g : ℕ) : ℝ :=
  if k = 0 then shearerRoot 0 p
  else (((g + 1 : ℕ) : ℝ) * shearerRoot k p - (g : ℝ)) /
    ((g : ℝ) * shearerRoot k p - ((g : ℝ) - 1))

theorem shearerCondFrac_def (k : ℕ) (p : ℝ) (g : ℕ) :
    shearerCondFrac k p g =
      if k = 0 then shearerRoot 0 p
      else (((g + 1 : ℕ) : ℝ) * shearerRoot k p - (g : ℝ)) /
        ((g : ℝ) * shearerRoot k p - ((g : ℝ) - 1)) := rfl

@[simp] theorem shearerCondFrac_zero_right (k : ℕ) (p : ℝ) :
    shearerCondFrac k p 0 = shearerRoot k p := by
  by_cases hk : k = 0 <;> simp [shearerCondFrac_def, hk]

theorem shearerCondFrac_zero_left {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (g : ℕ) :
    shearerCondFrac 0 p g = p := by simp [shearerCondFrac_def, shearerRoot_zero hp]

@[simp] theorem shearerCondFrac_one (k g : ℕ) : shearerCondFrac k 1 g = 1 := by
  by_cases hk : k = 0
  · subst hk; simp [shearerCondFrac_def]
  · simp only [shearerCondFrac_def, hk, ↓reduceIte, shearerRoot_one, mul_one, Nat.cast_add,
      Nat.cast_one]
    rw [show (g : ℝ) + 1 - g = 1 by ring, show (g : ℝ) - (g - 1) = 1 by ring, div_one]

/-- Positivity of $g\xi - (g - 1) > 0$ for $g \le k$ and $p \in [p_{\mathrm{Sh}}, 1]$. -/
theorem shearerCondFrac_denom_pos {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1)
    {g : ℕ} (hg : g ≤ k) : 0 < (g : ℝ) * shearerRoot k p - ((g : ℝ) - 1) := by
  have hξ := shearerRoot_mem_Icc hp
  have := (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp hξ.1
  have : (g : ℝ) ≤ k := by exact_mod_cast hg
  nlinarith [hξ.2]

/-- Nonnegativity `0 ≤ shearerCondFrac k p g` for $g \le k$ and $p \in [p_{\mathrm{Sh}}, 1]$. -/
theorem shearerCondFrac_nonneg {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1)
    {g : ℕ} (hg : g ≤ k) : 0 ≤ shearerCondFrac k p g := by
  rw [shearerCondFrac_def]; split_ifs with hk
  · subst hk; exact (shearerRoot_mem_unitInterval hp).1
  · have hξ := shearerRoot_mem_Icc hp
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp hξ.1
    have : (g : ℝ) ≤ k := by exact_mod_cast hg
    exact div_nonneg (by push_cast; nlinarith [hξ.2]) (shearerCondFrac_denom_pos hp hg).le

/-- Strict positivity `0 < shearerCondFrac k p g` for $g < k$ and $p \in [p_{\mathrm{Sh}}, 1]$. -/
theorem shearerCondFrac_pos_of_lt {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1)
    {g : ℕ} (hg : g < k) : 0 < shearerCondFrac k p g := by
  rw [shearerCondFrac_def, ite_eq_right (by omega : k ≠ 0)]
  have hnum := shearerCondFrac_denom_pos hp (g := g + 1) hg; push_cast at hnum
  exact div_pos (by push_cast; linarith) (shearerCondFrac_denom_pos hp hg.le)

/-- Strict positivity `0 < shearerCondFrac k p g` for $g \le k$ and $p \in (p_{\mathrm{Sh}}, 1]$. -/
theorem shearerCondFrac_pos_of_gt {k : ℕ} {p : ℝ} (hp : p ∈ Set.Ioc (pShearerKFuzz k) 1)
    {g : ℕ} (hg : g ≤ k) : 0 < shearerCondFrac k p g := by
  have hpIcc : p ∈ Set.Icc (pShearerKFuzz k) 1 := ⟨hp.1.le, hp.2⟩
  rw [shearerCondFrac_def]; split_ifs with hk
  · subst hk; exact shearerRoot_pos hpIcc (Or.inr (by simpa using hp.1))
  · have hlt : (k : ℝ) / (k + 1) < shearerRoot k p := shearerRoot_pShearerKFuzz k ▸
      shearerRoot_strictMono k ⟨le_rfl, (pShearerKFuzz_mem_Ico k).2.le⟩ hpIcc hp.1
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp hlt
    have : (g : ℝ) ≤ k := by exact_mod_cast hg
    exact div_pos (by push_cast; nlinarith [(shearerRoot_mem_Icc hpIcc).2])
      (shearerCondFrac_denom_pos hpIcc hg)

/-- Upper bound `shearerCondFrac k p g ≤ shearerRoot k p` for $g \le k$. -/
theorem shearerCondFrac_le_shearerRoot {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1)
    {g : ℕ} (hg : g ≤ k) : shearerCondFrac k p g ≤ shearerRoot k p := by
  rw [shearerCondFrac_def]; split_ifs with hk
  · subst hk; exact le_rfl
  · rw [div_le_iff₀ (shearerCondFrac_denom_pos hp hg)]
    push_cast; nlinarith [(shearerRoot_mem_unitInterval hp).2, sq_nonneg (1 - shearerRoot k p)]

/-- Upper bound `shearerCondFrac k p g ≤ 1` for $g \le k$. -/
theorem shearerCondFrac_le_one {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1)
    {g : ℕ} (hg : g ≤ k) : shearerCondFrac k p g ≤ 1 :=
  (shearerCondFrac_le_shearerRoot hp hg).trans (shearerRoot_mem_Icc hp).2

/-- Strict antitonicity of $g \mapsto \mathfrak{f}_k(g)$ on $\{0, \dots, k\}$ for $k \ge 1$ and
$p \in [p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1)$. -/
theorem shearerCondFrac_strictAntiOn {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Ico (pShearerKFuzz k) 1) : StrictAntiOn (shearerCondFrac k p) (Set.Iic k) := by
  have hpIcc : p ∈ Set.Icc (pShearerKFuzz k) 1 := ⟨hp.1, hp.2.le⟩
  have hξ1 : shearerRoot k p < 1 := shearerRoot_one k ▸
    shearerRoot_strictMono k hpIcc ⟨(pShearerKFuzz_mem_Ico k).2.le, le_rfl⟩ hp.2
  intro g₁ hg₁ g₂ hg₂ hlt
  rw [shearerCondFrac_def, shearerCondFrac_def, ite_eq_right (by omega : k ≠ 0),
    ite_eq_right (by omega : k ≠ 0),
    div_lt_div_iff₀ (shearerCondFrac_denom_pos hpIcc hg₂) (shearerCondFrac_denom_pos hpIcc hg₁)]
  have : (g₁ : ℝ) < g₂ := by exact_mod_cast hlt
  push_cast; nlinarith [sq_pos_of_pos (sub_pos.mpr hξ1)]

/-- Antitonicity of $g \mapsto \mathfrak{f}_k(g)$ on $\{0, \dots, k\}$. -/
theorem shearerCondFrac_antitoneOn {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    AntitoneOn (shearerCondFrac k p) (Set.Iic k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro _ _ _ _ _; simp [shearerCondFrac_def]
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · intro _ _ _ _ _; simp
    · exact (shearerCondFrac_strictAntiOn hk ⟨hp.1, hp1⟩).antitoneOn

/-- Identity $1 - \frac{1 - \xi}{g\xi - (g - 1)} = \mathfrak{f}_k(g)$ for $k \ge 1, g \le k$. -/
theorem one_sub_div_shearerCondFrac_denom {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {g : ℕ} (hg : g ≤ k) :
    1 - (1 - shearerRoot k p) / ((g : ℝ) * shearerRoot k p - ((g : ℝ) - 1)) =
      shearerCondFrac k p g := by
  rw [shearerCondFrac_def, ite_eq_right (by omega : k ≠ 0),
    one_sub_div (shearerCondFrac_denom_pos hp hg).ne']
  congr 1; push_cast; ring

/-- Telescoping product $\prod_{i = 0}^g \mathfrak{f}_k(i) = (g + 1)\xi - g$
for $k \ge 1$ and $g \le k$. -/
theorem prod_range_shearerCondFrac {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {g : ℕ} (hg : g ≤ k) :
    (∏ i ∈ Finset.range (g + 1), shearerCondFrac k p i) =
      ((g + 1 : ℕ) : ℝ) * shearerRoot k p - (g : ℝ) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hpos := shearerCondFrac_denom_pos hp (g := g + 1) hg
    have heq : ((g + 1 : ℕ) : ℝ) * shearerRoot k p - (((g + 1 : ℕ) : ℝ) - 1) =
        ((g + 1 : ℕ) : ℝ) * shearerRoot k p - (g : ℝ) := by push_cast; ring
    rw [Finset.prod_range_succ, ih (by omega), shearerCondFrac_def,
      ite_eq_right (by omega : k ≠ 0), heq, mul_div_cancel₀ _ (heq ▸ hpos.ne')]

/-- Telescoping product $\prod_{i = 1}^g \mathfrak{f}_k(i) = ((g + 1)\xi - g) / \xi$
for $k \ge 1$ and $g \le k$. -/
theorem prod_Icc_one_shearerCondFrac {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {g : ℕ} (hg : g ≤ k) :
    (∏ i ∈ Finset.Icc 1 g, shearerCondFrac k p i) =
      (((g + 1 : ℕ) : ℝ) * shearerRoot k p - (g : ℝ)) / shearerRoot k p := by
  have hprod := prod_range_shearerCondFrac hk hp hg
  rw [show Finset.range (g + 1) = insert 0 (Finset.Icc 1 g) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.prod_insert (by simp), shearerCondFrac_zero_right] at hprod
  rw [eq_div_iff (shearerRoot_pos hp (Or.inl hk)).ne', mul_comm, hprod]

end ShearerCondFrac

/-! ### Graph embeddings, positivity, ratio convergence, and path-fuzz asymptotics -/

section PathFuzzAsymptotics

/-- Translation automorphism $y \mapsto y + x$ of `SimpleGraph.intLineGraph.graphPower k`. -/
def intFuzzShiftEmbedding (k : ℕ) (x : ℤ) :
    SimpleGraph.intLineGraph.graphPower k ↪g SimpleGraph.intLineGraph.graphPower k where
  toFun y := y + x
  inj' _ _ h := add_right_cancel h
  map_rel_iff' := fun {u v} ↦ by
    change (SimpleGraph.intLineGraph.graphPower k).Adj (u + x) (v + x) ↔ _; simp

/-- Shifted path-fuzz embedding $i \mapsto x + i$ into `SimpleGraph.intLineGraph.graphPower k`. -/
def pathGraphFuzzShiftEmbedding (n k : ℕ) (x : ℤ) :
    (SimpleGraph.pathGraph n).graphPower k ↪g SimpleGraph.intLineGraph.graphPower k :=
  (intFuzzShiftEmbedding k x).comp (pathGraphFuzzToIntFuzzEmbedding n k)

/-- Strict positivity $\Xi_{[n]_{(k)}}(p) > 0$ for $p \in [p_{\mathrm{Sh}}, 1]$ and
$k \ge 1 \lor p > 0$. -/
theorem shearerFunction_pathGraph_fuzz_pos {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (hkp : 0 < k ∨ 0 < p) (n : ℕ) :
    0 < shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [SimpleGraph.graphPower_zero, shearerFunction_bot]
    exact pow_pos (hkp.resolve_left (by omega)) _
  · exact shearerFunction_pos_of_shearerFinThreshold_lt _
      ((shearerFinThreshold_graphPower_pathGraph_lt_pShearerKFuzz hk n).trans_le hp.1) hp.2 _

/-- Strict positivity $\Xi_B(p) > 0$ on $\mathbb{Z}^{(k)}$ for finite $B \subseteq \mathbb{Z}$
when $p \in [p_{\mathrm{Sh}}, 1]$ and $k \ge 1 \lor p > 0$. -/
theorem shearerFunction_intLineGraph_fuzz_pos {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (hkp : 0 < k ∨ 0 < p) (B : Finset ℤ) :
    0 < shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · let m := B.min' hB; let N := (B.max' hB - m).toNat + 1
    let e := pathGraphFuzzShiftEmbedding N k m
    have hsub : B ⊆ Finset.univ.map e.toEmbedding := fun b hb ↦ by
      have := Finset.min'_le B b hb; have := Finset.le_max' B b hb
      exact Finset.mem_map.mpr ⟨⟨(b - m).toNat, by dsimp [N]; omega⟩, Finset.mem_univ _,
        by change ((b - m).toNat : ℤ) + m = b; omega⟩
    have hle := shearerFunction_anti_subset (SimpleGraph.intLineGraph.graphPower k) hp.2
      (fun U _ ↦ shearerFunction_nonneg_of_shearerThreshold_le _
        (shearerThreshold_graphPower_intLineGraph k ▸ hp.1) hp.2 U) hsub Finset.Subset.rfl
    rw [shearerFunction_map_embedding e Finset.univ p] at hle
    exact (shearerFunction_pathGraph_fuzz_pos hp hkp N).trans_le hle

private lemma prod_Ico_div_succ {b : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hb : ∀ t, m ≤ t → t ≤ n → b t ≠ 0) :
    (∏ t ∈ Finset.Ico m n, b (t + 1) / b t) = b n / b m := by
  induction n with
  | zero => rw [show m = 0 by omega]; simp [hb 0 hmn le_rfl]
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | _
    · simp [hb _ le_rfl le_rfl]
    · rw [Finset.prod_Ico_succ_top (by omega), ih (by omega) fun t h1 _ ↦ hb t h1 (by omega)]
      field_simp [hb m (by omega) (by omega), hb n (by omega) (by omega)]

private lemma prod_Ico_div_succ_rev {f : ℕ → ℝ} {a c : ℕ} (hac : a ≤ c)
    (hf : ∀ t, a ≤ t → t ≤ c → f t ≠ 0) :
    (∏ t ∈ Finset.Ico a c, f t / f (t + 1)) = f a / f c := by
  simpa [div_eq_mul_inv, mul_comm] using
    prod_Ico_div_succ (b := fun t ↦ (f t)⁻¹) hac fun t h1 h2 ↦ inv_ne_zero (hf t h1 h2)

private lemma shearerFunction_pathGraph_fuzz_ratio_antitone {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (hp1 : p < 1) :
    Antitone fun m : ℕ ↦
      shearerFunction ((SimpleGraph.pathGraph (m + 1)).graphPower k) Finset.univ p /
        shearerFunction ((SimpleGraph.pathGraph m).graphPower k) Finset.univ p :=
  (strictAnti_nat_of_succ_lt fun n ↦ shearerFunction_pathGraph_fuzz_ratio_strictAnti hk hp1
    (fun m _ ↦ shearerFunction_pathGraph_fuzz_pos hp (Or.inl hk) m) n le_rfl).antitone

/-- Exponential lower bound $\xi^n \le \Xi_{[n]_{(k)}}(p)$ for all $n \in \mathbb{N}$ and
$p \in [p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1]$. -/
theorem shearerRoot_pow_le_shearerFunction_pathGraph_fuzz {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (n : ℕ) :
    (shearerRoot k p) ^ n ≤
      shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p := by
  let ξI : unitInterval := ⟨shearerRoot k p, shearerRoot_mem_unitInterval hp⟩
  let W : Finset ℤ := Finset.univ.map (pathGraphFuzzToIntFuzzEmbedding n k).toEmbedding
  have hS : {σ : ℤ → Bool | ∀ v ∈ W, σ v = true} =
      ⋂ v ∈ W, (fun σ : ℤ → Bool ↦ σ v) ⁻¹' ({true} : Set Bool) := by ext σ; simp
  rw [← shearerFunction_map_embedding (pathGraphFuzzToIntFuzzEmbedding n k) Finset.univ p,
    ← (isShearerMeasure_map_zeroOneSwitch k hp).measureReal_allTrue_eq_shearerFunction W,
    measureReal_def, Measure.map_apply (measurable_zeroOneSwitch k) (hS ▸
      Finset.measurableSet_biInter W fun v _ ↦ (measurableSet_singleton true).preimage
        (measurable_pi_apply v)), ← measureReal_def]
  have hber : (bernoulliHomMeasure ℤ ξI).real {x : ℤ → Bool | ∀ v ∈ W, x v = true} =
      (shearerRoot k p) ^ n := by
    rw [bernoulliHomMeasure_def, measureReal_def, hS,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_eval_bernoulliProdMeasure _))
        W (fun _ _ ↦ .of_discrete), ENNReal.toReal_prod,
      Finset.prod_congr rfl fun v _ ↦ by
        change (bernoulliProdMeasure (fun _ : ℤ ↦ ξI)).real {ω | ω v = true} = (ξI : ℝ)
        exact bernoulliProdMeasure_real_eval_true (fun _ ↦ ξI) v]
    simp [W, ξI]
  exact hber.symm.trans_le (measureReal_mono fun x hx v hv ↦ by simp [zeroOneSwitch_def, hx v hv])

/-- Convergence of consecutive path-fuzz ratios $\Xi_{[n+1]_{(k)}}(p) / \Xi_{[n]_{(k)}}(p) \to \xi$
as $n \to \infty$ for every $p \in [p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1]$. -/
theorem tendsto_shearerFunction_pathGraph_fuzz_ratio {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        shearerFunction ((SimpleGraph.pathGraph (n + 1)).graphPower k) Finset.univ p /
          shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p)
      Filter.atTop (nhds (shearerRoot k p)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [shearerRoot_zero (by simpa using hp)]
    suffices (fun n : ℕ ↦
        shearerFunction ((SimpleGraph.pathGraph (n + 1)).graphPower 0) Finset.univ p /
          shearerFunction ((SimpleGraph.pathGraph n).graphPower 0) Finset.univ p) = fun _ ↦ p by
      rw [this]; exact tendsto_const_nhds
    ext n; simp only [SimpleGraph.graphPower_zero, shearerFunction_bot, Finset.card_univ,
      Fintype.card_fin, pow_succ]
    by_cases hp0 : p = 0
    · subst hp0; simp
    · exact mul_div_cancel_left₀ p (pow_ne_zero n hp0)
  rcases eq_or_lt_of_le hp.2 with rfl | hp1; · simp
  let b (m : ℕ) := shearerFunction ((SimpleGraph.pathGraph m).graphPower k) Finset.univ p
  let β (m : ℕ) := b (m + 1) / b m
  have hpos := shearerFunction_pathGraph_fuzz_pos hp (Or.inl hk)
  have hβ : ∀ n, 0 < β n := fun n ↦ div_pos (hpos (n + 1)) (hpos n)
  have hanti : Antitone β := shearerFunction_pathGraph_fuzz_ratio_antitone hk hp hp1
  have hbdd : BddBelow (Set.range β) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hβ n).le⟩
  let L := ⨅ n, β n
  have hlim : Filter.Tendsto β Filter.atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
  have hL1 : L ≤ 1 := (ciInf_le hbdd 0).trans (by
    dsimp only [β, b]; rw [shearerFunction_pathGraph_fuzz_zero,
      shearerFunction_pathGraph_fuzz_of_le (by omega)]; push_cast; linarith)
  have hprod_div : ∀ m j, b (m + j) / b m = ∏ i ∈ Finset.range j, β (m + i) := fun m j ↦ by
    rw [← prod_Ico_div_succ (Nat.le_add_right m j) fun t _ _ ↦ (hpos t).ne',
      Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  have hid : ∀ m, 1 - p = (∏ i ∈ Finset.range k, β (m + i)) * (1 - β (m + k)) := fun m ↦ by
    have hdiv : b (m + k + 1) / b m = b (m + k) / b m - (1 - p) := by
      rw [show b (m + k + 1) = b (m + k) - (1 - p) * b m by
        dsimp only [b]; rw [shearerFunction_pathGraph_fuzz_succ, Nat.add_sub_cancel],
        sub_div, mul_div_cancel_right₀ _ (hpos m).ne']
    rw [show m + k + 1 = m + (k + 1) by omega, hprod_div m (k + 1), Finset.prod_range_succ,
      hprod_div m k] at hdiv; linarith
  have hprod_lim : ∀ j, Filter.Tendsto (fun m ↦ ∏ i ∈ Finset.range j, β (m + i))
      Filter.atTop (nhds (L ^ j)) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      simp_rw [Finset.prod_range_succ, pow_succ]
      exact ih.mul (hlim.comp (Filter.tendsto_add_atTop_nat j))
  have hpoly : shearerPoly k L = 1 - p := (tendsto_nhds_unique (show Filter.Tendsto
      (fun m ↦ (∏ i ∈ Finset.range k, β (m + i)) * (1 - β (m + k))) Filter.atTop (nhds (1 - p)) by
        simp_rw [← hid]; exact tendsto_const_nhds)
    ((hprod_lim k).mul (tendsto_const_nhds.sub (hlim.comp (Filter.tendsto_add_atTop_nat k))))).symm
  have hξ_pos := shearerRoot_pos hp (Or.inl hk)
  have hξ_le_L : shearerRoot k p ≤ L := by
    by_contra hlt; push Not at hlt
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
    obtain ⟨r, hr⟩ := ((by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (hβ N).le hξ_pos.le) ((div_lt_one hξ_pos).mpr hN)) : Filter.Tendsto
      (fun r ↦ b N * (β N / shearerRoot k p) ^ r) Filter.atTop (nhds 0)).eventually
      (gt_mem_nhds (pow_pos hξ_pos N))).exists
    have hbound : b (N + r) ≤ b N * β N ^ r := by
      have hle_prod : (∏ i ∈ Finset.range r, β (N + i)) ≤ β N ^ r := by
        conv_rhs => rw [← Finset.card_range r, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ (hβ _).le) fun i _ ↦ hanti (Nat.le_add_right N i)
      rw [← hprod_div N r, div_le_iff₀ (hpos N)] at hle_prod; linarith
    have : shearerRoot k p ^ N ≤ b N * (β N / shearerRoot k p) ^ r := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hξ_pos r), ← pow_add]
      exact (shearerRoot_pow_le_shearerFunction_pathGraph_fuzz hp (N + r)).trans hbound
    linarith
  rwa [← shearerRoot_unique ⟨(shearerRoot_mem_Icc hp).1.trans hξ_le_L, hL1⟩ hpoly]

/-- Escaping conditional lower bound $\xi \le \Xi_{[n+1]_{(k)}}(p) / \Xi_{[n]_{(k)}}(p)$ for all
$n \in \mathbb{N}$ and $p \in [p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1]$. -/
theorem shearerRoot_le_shearerFunction_pathGraph_fuzz_ratio {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (n : ℕ) :
    shearerRoot k p ≤
      shearerFunction ((SimpleGraph.pathGraph (n + 1)).graphPower k) Finset.univ p /
        shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [shearerRoot_zero (by simpa using hp)]
    simp only [SimpleGraph.graphPower_zero, shearerFunction_bot, Finset.card_univ,
      Fintype.card_fin, pow_succ]
    by_cases hp0 : p = 0
    · subst hp0; simp
    · rw [mul_div_cancel_left₀ p (pow_ne_zero n hp0)]
  rcases eq_or_lt_of_le hp.2 with rfl | hp1; · simp
  exact le_of_tendsto (tendsto_shearerFunction_pathGraph_fuzz_ratio hp)
    (Filter.eventually_atTop.mpr ⟨n, fun _ hm ↦
      shearerFunction_pathGraph_fuzz_ratio_antitone hk hp hp1 hm⟩)

/-- Uniform exponential upper bound: for every $p \in [p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1]$ and
$\varepsilon > 0$, there exists $C > 0$ such that
$\Xi_{[n]_{(k)}}(p) \le C\,((1 + \varepsilon)\xi)^n$ for all $n \in \mathbb{N}$. -/
theorem exists_shearerFunction_pathGraph_fuzz_le_mul_pow {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ,
      shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p ≤
        C * ((1 + ε) * shearerRoot k p) ^ n := by
  by_cases hkp : 0 < k ∨ 0 < p
  · let b (m : ℕ) := shearerFunction ((SimpleGraph.pathGraph m).graphPower k) Finset.univ p
    let r := (1 + ε) * shearerRoot k p
    have hξ_pos := shearerRoot_pos hp hkp; have hr_pos : 0 < r := mul_pos (by linarith) hξ_pos
    have hpos := shearerFunction_pathGraph_fuzz_pos hp hkp
    have hb1 : ∀ m, b m ≤ 1 := fun m ↦ by
      simpa [b] using shearerFunction_anti_subset ((SimpleGraph.pathGraph m).graphPower k) hp.2
        (fun U _ ↦ shearerFunction_nonneg_of_shearerFinThreshold_le _
          ((shearerThreshold_eq_shearerFinThreshold _ ▸
            (shearerThreshold_mono_embedding (pathGraphFuzzToIntFuzzEmbedding m k)).trans_eq
              (shearerThreshold_graphPower_intLineGraph k)).trans hp.1) hp.2 U)
        (Finset.empty_subset Finset.univ) Finset.Subset.rfl
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_shearerFunction_pathGraph_fuzz_ratio hp).eventually
        (gt_mem_nhds (lt_mul_of_one_lt_left hξ_pos (by linarith) : shearerRoot k p < r)))
    refine ⟨max 1 (1 / r ^ N), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hnN : N ≤ n
    · have hprod : b n / b N ≤ r ^ (n - N) := by
        rw [← prod_Ico_div_succ hnN fun t _ _ ↦ (hpos t).ne', ← Nat.card_Ico N n,
          ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun t _ ↦ div_nonneg (hpos (t + 1)).le (hpos t).le)
          fun t ht ↦ (hN t (Finset.mem_Ico.mp ht).1).le
      have hbn : b n ≤ (1 / r ^ N) * r ^ n := (((div_le_iff₀ (hpos N)).mp hprod).trans
        (mul_le_of_le_one_right (by positivity) (hb1 N))).trans_eq <| by
          rw [one_div, inv_mul_eq_div, eq_div_iff (pow_pos hr_pos N).ne', ← pow_add,
            Nat.sub_add_cancel hnN]
      exact hbn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · rcases le_or_gt r 1 with hr1 | hr1
      · refine (hb1 n).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (by positivity)))
        rw [one_div, inv_mul_eq_div, one_le_div (pow_pos hr_pos N)]
        exact pow_le_pow_of_le_one hr_pos.le hr1 (by omega)
      · exact (hb1 n).trans ((by rw [one_mul]; exact one_le_pow₀ hr1.le : 1 ≤ 1 * r ^ n).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · obtain rfl : k = 0 := by omega
    obtain rfl : p = 0 := le_antisymm (not_lt.mp fun h ↦ hkp (Or.inr h)) (by simpa using hp.1)
    exact ⟨1, zero_lt_one, fun n ↦ by cases n <;> simp [shearerRoot_zero ⟨le_rfl, zero_le_one⟩]⟩

/-- Large-deviation logarithmic limit $\frac{1}{n}\log \Xi_{[n]_{(k)}}(p) \to \log \xi$ as
$n \to \infty$ for $p \in [p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1]$ and $k \ge 1 \lor p > 0$. -/
theorem tendsto_log_shearerFunction_pathGraph_fuzz_div {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (hkp : 0 < k ∨ 0 < p) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p) / n)
      Filter.atTop (nhds (Real.log (shearerRoot k p))) := by
  have hξ_pos := shearerRoot_pos hp hkp
  rw [Metric.tendsto_atTop]; intro δ hδ
  let ε := Real.exp (δ / 2) - 1
  have hε : 0 < ε := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  obtain ⟨C, hC, hCbound⟩ := exists_shearerFunction_pathGraph_fuzz_le_mul_pow hp hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).eventually
      (gt_mem_nhds (by linarith : 0 < δ / 2)))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_of_max_le_right hn))
  have hlow : Real.log (shearerRoot k p) ≤
      Real.log (shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p) / n := by
    rw [le_div_iff₀ hn_pos, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hξ_pos n)
      (shearerRoot_pow_le_shearerFunction_pathGraph_fuzz hp n)
  have h1 := Real.log_le_log (shearerFunction_pathGraph_fuzz_pos hp hkp n) (hCbound n)
  rw [Real.log_mul hC.ne' (pow_pos (mul_pos (by linarith) hξ_pos) n).ne', Real.log_pow,
    Real.log_mul (by linarith) hξ_pos.ne',
    show 1 + ε = Real.exp (δ / 2) by dsimp [ε]; ring, Real.log_exp] at h1
  have hdiv : Real.log (shearerFunction ((SimpleGraph.pathGraph n).graphPower k) Finset.univ p) /
      n ≤ Real.log C / n + (δ / 2 + Real.log (shearerRoot k p)) := by
    rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hN n (le_of_max_le_left hn)]⟩

end PathFuzzAsymptotics

/-! ### Gap indices and two-sided conditional minoration on $\mathbb{Z}^{(k)}$ -/

section TwoSidedConditionalMinoration

/-- One-sided gap index $g_B = 0 \vee (k + 1 - d_B) = \max_{n \in B} (k + 1 - |n|)$. -/
def shearerFuzzGap (k : ℕ) (B : Finset ℤ) : ℕ := B.sup fun n ↦ k + 1 - n.natAbs

theorem shearerFuzzGap_def (k : ℕ) (B : Finset ℤ) :
    shearerFuzzGap k B = B.sup fun n ↦ k + 1 - n.natAbs := rfl

@[simp] theorem shearerFuzzGap_empty (k : ℕ) : shearerFuzzGap k ∅ = 0 := Finset.sup_empty

@[simp] theorem shearerFuzzGap_singleton (k : ℕ) (n : ℤ) :
    shearerFuzzGap k {n} = k + 1 - n.natAbs := Finset.sup_singleton

@[simp] theorem shearerFuzzGap_insert (k : ℕ) (n : ℤ) (B : Finset ℤ) :
    shearerFuzzGap k (insert n B) = max (k + 1 - n.natAbs) (shearerFuzzGap k B) := Finset.sup_insert

/-- Equivalent `min'` expression for `shearerFuzzGap k B` via $d_B = \min_{n \in B} |n|$. -/
theorem shearerFuzzGap_eq_ite (k : ℕ) (B : Finset ℤ) :
    shearerFuzzGap k B =
      if h : B.Nonempty then k + 1 - (B.image Int.natAbs).min' (h.image _) else 0 := by
  split_ifs with h
  · refine le_antisymm (Finset.sup_le fun n hn ↦ ?_) ?_
    · have := Finset.min'_le _ _ (Finset.mem_image_of_mem Int.natAbs hn); omega
    · obtain ⟨n, hn, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem (B.image Int.natAbs) (h.image _))
      rw [← hmin]; exact Finset.le_sup (f := fun m : ℤ ↦ k + 1 - m.natAbs) hn
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, shearerFuzzGap_empty]

theorem shearerFuzzGap_le {k : ℕ} {B : Finset ℤ} (h0 : (0 : ℤ) ∉ B) : shearerFuzzGap k B ≤ k :=
  Finset.sup_le fun n hn ↦ by have : 0 < n.natAbs := Int.natAbs_pos.mpr fun h ↦ h0 (h ▸ hn); omega

theorem shearerFuzzGap_mono (k : ℕ) {B₁ B₂ : Finset ℤ} (h : B₁ ⊆ B₂) :
    shearerFuzzGap k B₁ ≤ shearerFuzzGap k B₂ := Finset.sup_mono h

/-- Two-sided gap $\max_{a \in B_-,\, b \in B_+} (k + 2 - (|a| + |b|)) \in \{0, \dots, k\}$. -/
def shearerTwoSidedGap (k : ℕ) (B : Finset ℤ) : ℕ :=
  ((B.filter (· < 0)) ×ˢ (B.filter (0 < ·))).sup fun q ↦ k + 2 - (q.1.natAbs + q.2.natAbs)

theorem shearerTwoSidedGap_def (k : ℕ) (B : Finset ℤ) :
    shearerTwoSidedGap k B =
      ((B.filter (· < 0)) ×ˢ (B.filter (0 < ·))).sup
        fun q ↦ k + 2 - (q.1.natAbs + q.2.natAbs) := rfl

@[simp] theorem shearerTwoSidedGap_empty (k : ℕ) : shearerTwoSidedGap k ∅ = 0 := rfl

theorem shearerTwoSidedGap_le (k : ℕ) (B : Finset ℤ) : shearerTwoSidedGap k B ≤ k :=
  Finset.sup_le fun q hq ↦ by
    rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
    have : 0 < q.1.natAbs := Int.natAbs_pos.mpr (Finset.mem_filter.mp h1).2.ne
    have : 0 < q.2.natAbs := Int.natAbs_pos.mpr (Finset.mem_filter.mp h2).2.ne'; omega

theorem shearerTwoSidedGap_le_shearerFuzzGap (k : ℕ) (B : Finset ℤ) :
    shearerTwoSidedGap k B ≤ shearerFuzzGap k B :=
  Finset.sup_le fun q hq ↦ by
    rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
    have : 0 < q.2.natAbs := Int.natAbs_pos.mpr (Finset.mem_filter.mp h2).2.ne'
    have : k + 1 - q.1.natAbs ≤ shearerFuzzGap k B :=
      Finset.le_sup (f := fun n : ℤ ↦ k + 1 - n.natAbs) (Finset.mem_filter.mp h1).1
    omega

private def sideMinDist (k : ℕ) (S : Finset ℤ) : ℕ :=
  if h : S.Nonempty then min (k + 1) ((S.image Int.natAbs).min' (h.image _)) else k + 1

private lemma sideMinDist_le (k : ℕ) (S : Finset ℤ) : sideMinDist k S ≤ k + 1 := by
  unfold sideMinDist; split_ifs <;> omega

private lemma sideMinDist_pos {k : ℕ} {S : Finset ℤ} (h0 : ∀ x ∈ S, x ≠ 0) :
    1 ≤ sideMinDist k S := by
  unfold sideMinDist; split_ifs with h
  · obtain ⟨a, ha, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image Int.natAbs) (h.image _))
    have : 0 < a.natAbs := Int.natAbs_pos.mpr (h0 a ha); exact le_min (by omega) (by omega)
  · omega

private lemma sideMinDist_le_natAbs (k : ℕ) {S : Finset ℤ} {x : ℤ} (hx : x ∈ S) :
    sideMinDist k S ≤ x.natAbs := by
  unfold sideMinDist; split_ifs with h
  · exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem Int.natAbs hx))
  · exact absurd ⟨x, hx⟩ h

private lemma shearerTwoSidedGap_eq_sub_sideMinDist (k : ℕ) (B : Finset ℤ) :
    shearerTwoSidedGap k B =
      k + 2 - (sideMinDist k (B.filter (· < 0)) + sideMinDist k (B.filter (0 < ·))) := by
  have hex : ∀ S : Finset ℤ, sideMinDist k S < k + 1 → ∃ x ∈ S, x.natAbs = sideMinDist k S := by
    intro S hlt; unfold sideMinDist at hlt ⊢; split_ifs at hlt ⊢ with hne
    · obtain ⟨x, hx, hm⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image Int.natAbs) (hne.image _))
      exact ⟨x, hx, by omega⟩
    · omega
  refine le_antisymm (Finset.sup_le fun q hq ↦ ?_) ?_
  · rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
    have := sideMinDist_le_natAbs k h1; have := sideMinDist_le_natAbs k h2; omega
  · by_cases hsum : k + 2 ≤ sideMinDist k (B.filter (· < 0)) + sideMinDist k (B.filter (0 < ·))
    · omega
    · have := sideMinDist_pos (k := k) (S := B.filter (· < 0))
        fun _ hx ↦ (Finset.mem_filter.mp hx).2.ne
      have := sideMinDist_pos (k := k) (S := B.filter (0 < ·))
        fun _ hx ↦ (Finset.mem_filter.mp hx).2.ne'
      obtain ⟨a, ha, ha_eq⟩ := hex (B.filter (· < 0)) (by omega)
      obtain ⟨b, hb, hb_eq⟩ := hex (B.filter (0 < ·)) (by omega)
      rw [← ha_eq, ← hb_eq]
      exact Finset.le_sup (f := fun q : ℤ × ℤ ↦ k + 2 - (q.1.natAbs + q.2.natAbs))
        ((Finset.mem_product (p := (a, b))).mpr ⟨ha, hb⟩)

private lemma shearerFunction_intFuzz_insert_shift (k : ℕ) (p : ℝ) (x : ℤ) (S : Finset ℤ) :
    shearerFunction (SimpleGraph.intLineGraph.graphPower k) (insert x S) p =
      shearerFunction (SimpleGraph.intLineGraph.graphPower k)
        (insert 0 (S.map (intFuzzShiftEmbedding k (-x)).toEmbedding)) p := by
  let e := intFuzzShiftEmbedding k (-x)
  rw [← shearerFunction_map_embedding e (insert x S) p]
  congr 1; ext z; simp only [Finset.mem_map, Finset.mem_insert]
  exact ⟨fun ⟨y, hy, h⟩ ↦ hy.elim (fun e' ↦ Or.inl (by rw [← h, e']; change x + -x = 0; ring))
      (fun hy' ↦ Or.inr ⟨y, hy', h⟩),
    fun hz ↦ hz.elim (fun e' ↦ ⟨x, Or.inl rfl, by rw [e']; change x + -x = 0; ring⟩)
      fun ⟨y, hy', h⟩ ↦ ⟨y, Or.inr hy', h⟩⟩

private lemma intFuzz_erase_step {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {B S₁ : Finset ℤ} (hS₁ : S₁ ⊆ B) (x₀ : ℤ)
    {c : ℕ} (hc : c ≤ k)
    (ih : ∀ m < B.card, ∀ T : Finset ℤ, T.card = m → (0 : ℤ) ∉ T →
      shearerCondFrac k p (shearerTwoSidedGap k T) *
          shearerFunction (SimpleGraph.intLineGraph.graphPower k) T p ≤
        shearerFunction (SimpleGraph.intLineGraph.graphPower k) (insert 0 T) p)
    (hgap : x₀ ∈ S₁ →
      shearerTwoSidedGap k ((S₁.erase x₀).map (intFuzzShiftEmbedding k (-x₀)).toEmbedding) ≤ c) :
    shearerCondFrac k p c ≤
      shearerFunction (SimpleGraph.intLineGraph.graphPower k) S₁ p /
        shearerFunction (SimpleGraph.intLineGraph.graphPower k) (S₁.erase x₀) p := by
  have hΞ_pos := shearerFunction_intLineGraph_fuzz_pos hp (Or.inl hk)
  by_cases hmem : x₀ ∈ S₁
  · let e := intFuzzShiftEmbedding k (-x₀); let T := (S₁.erase x₀).map e.toEmbedding
    have hT0 : (0 : ℤ) ∉ T := by
      simp only [T, Finset.mem_map, Finset.mem_erase, not_exists, not_and]
      intro y ⟨hne, _⟩ heq; exact hne (by change y + -x₀ = 0 at heq; omega)
    have hTcard : T.card < B.card := by
      dsimp only [T]; rw [Finset.card_map]
      exact (Finset.card_erase_lt_of_mem hmem).trans_le (Finset.card_le_card hS₁)
    have hnum : shearerFunction (SimpleGraph.intLineGraph.graphPower k) S₁ p =
        shearerFunction (SimpleGraph.intLineGraph.graphPower k) (insert 0 T) p := by
      conv_lhs => rw [← Finset.insert_erase hmem]
      exact shearerFunction_intFuzz_insert_shift k p x₀ (S₁.erase x₀)
    have hden := (shearerFunction_map_embedding e (S₁.erase x₀) p).symm
    rw [hnum, hden, le_div_iff₀ (hΞ_pos T)]
    exact (mul_le_mul_of_nonneg_right
      (shearerCondFrac_antitoneOn hp (shearerTwoSidedGap_le k T) hc (hgap hmem))
      (hΞ_pos T).le).trans (ih T.card hTcard T rfl hT0)
  · rw [Finset.erase_eq_of_notMem hmem, div_self (hΞ_pos S₁).ne']
    exact shearerCondFrac_le_one hp hc

private lemma prod_Ico_shearerCondFrac_rev {k dNeg dPos : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (hd1 : 1 ≤ dNeg) (hd2 : 1 ≤ dPos)
    (hsum : ¬ k + 2 ≤ dNeg + dPos) :
    (∏ r ∈ Finset.Ico (dNeg - 1) (k - dPos + 1), shearerCondFrac k p (k - dPos - r)) =
      (((k + 2 - (dNeg + dPos) : ℕ) : ℝ) * shearerRoot k p -
        (((k + 2 - (dNeg + dPos) : ℕ) : ℝ) - 1)) := by
  let g := k + 2 - (dNeg + dPos)
  have hbij : (∏ r ∈ Finset.Ico (dNeg - 1) (k - dPos + 1), shearerCondFrac k p (k - dPos - r)) =
      ∏ u ∈ Finset.range g, shearerCondFrac k p u :=
    Finset.prod_nbij (fun r ↦ k - dPos - r)
      (fun r hr ↦ by rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega)
      (fun _ hr₁ _ hr₂ h ↦ by
        rw [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂; dsimp only at h; omega)
      (fun u hu ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hu
        exact ⟨k - dPos - u, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩) (fun _ _ ↦ rfl)
  have h1 := prod_range_shearerCondFrac hk hp (g := g - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ g)] at h1
  rw [hbij, h1]; push_cast [Nat.cast_sub (by omega : 1 ≤ g)]; ring

/-- **Strengthened two-sided conditional minoration (multiplicative form)**: for every
$k \in \mathbb{N}$, $p \in [p_{\mathrm{Sh}}(\mathbb{Z}^{(k)}), 1]$, and finite
$B \subseteq \mathbb{Z} \setminus \{0\}$,
$\mathfrak{f}_k(g_2(B))\,\Xi_B(p) \le \Xi_{\{0\} \cup B}(p)$. -/
theorem shearerCondFrac_twoSidedGap_mul_le_intLineGraph {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {B : Finset ℤ} (h0 : (0 : ℤ) ∉ B) :
    shearerCondFrac k p (shearerTwoSidedGap k B) *
        shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p ≤
      shearerFunction (SimpleGraph.intLineGraph.graphPower k) (insert 0 B) p := by
  classical
  let G := SimpleGraph.intLineGraph.graphPower k; let Ξ (S : Finset ℤ) := shearerFunction G S p
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [shearerCondFrac_zero_left (by simpa using hp)]
    simp only [SimpleGraph.graphPower_zero, shearerFunction_bot,
      Finset.card_insert_of_notMem h0, pow_succ']; exact le_rfl
  have hξ_pos := shearerRoot_pos hp (Or.inl hk); have hξ_le1 := (shearerRoot_mem_Icc hp).2
  have hΞ_pos : ∀ S : Finset ℤ, 0 < Ξ S := shearerFunction_intLineGraph_fuzz_pos hp (Or.inl hk)
  suffices hmain : ∀ n, ∀ B : Finset ℤ, B.card = n → (0 : ℤ) ∉ B →
      shearerCondFrac k p (shearerTwoSidedGap k B) * Ξ B ≤ Ξ (insert 0 B) from
    hmain B.card B rfl h0
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hcard h0
    let dNeg := sideMinDist k (B.filter (· < 0)); let dPos := sideMinDist k (B.filter (0 < ·))
    have hg_eq : shearerTwoSidedGap k B = k + 2 - (dNeg + dPos) :=
      shearerTwoSidedGap_eq_sub_sideMinDist k B
    have hdNeg_pos : 1 ≤ dNeg := sideMinDist_pos (S := B.filter (· < 0))
      fun _ hx ↦ (Finset.mem_filter.mp hx).2.ne
    have hdPos_pos : 1 ≤ dPos := sideMinDist_pos (S := B.filter (0 < ·))
      fun _ hx ↦ (Finset.mem_filter.mp hx).2.ne'
    have hdNeg_le : dNeg ≤ k + 1 := sideMinDist_le k _
    have hdPos_le : dPos ≤ k + 1 := sideMinDist_le k _
    let Sneg (r : ℕ) := B.filter fun x ↦ x < -(r : ℤ) ∨ 0 < x
    let Spos (r : ℕ) := B.filter fun x ↦ x < -(k : ℤ) ∨ (r : ℤ) < x
    have hSneg_start : Sneg (dNeg - 1) = B := Finset.ext fun x ↦ by
      simp only [Sneg, Finset.mem_filter, and_iff_left_iff_imp]; intro hx
      rcases lt_or_gt_of_ne (show x ≠ 0 from fun e ↦ h0 (e ▸ hx)) with hlt | hgt
      · left; have : dNeg ≤ x.natAbs := sideMinDist_le_natAbs k (S := B.filter (· < 0))
          (Finset.mem_filter.mpr ⟨hx, hlt⟩); omega
      · exact Or.inr hgt
    have hSpos_start : Spos (dPos - 1) = Sneg k := Finset.ext fun x ↦ by
      simp only [Spos, Sneg, Finset.mem_filter]
      refine and_congr_right fun hx ↦ ⟨fun h ↦ h.elim Or.inl fun _ ↦ Or.inr (by omega),
        fun h ↦ h.elim Or.inl fun hgt ↦ Or.inr (by
          have : dPos ≤ x.natAbs := sideMinDist_le_natAbs k (S := B.filter (0 < ·))
            (Finset.mem_filter.mpr ⟨hx, hgt⟩); omega)⟩
    have hSpos_k : Spos k = B.filter (fun w ↦ ¬ G.Adj 0 w) := Finset.ext fun x ↦ by
      simp only [Spos, Finset.mem_filter]; refine and_congr_right fun hx ↦ ?_
      rw [show G.Adj 0 x ↔ (0 : ℤ) ≠ x ∧ (0 - x).natAbs ≤ k from adj_graphPower_intLineGraph_iff]
      have hx0 : x ≠ 0 := fun e ↦ h0 (e ▸ hx)
      exact ⟨fun h ⟨_, _⟩ ↦ by omega, fun h ↦ by
        have : k < (0 - x).natAbs := by by_contra; exact h ⟨hx0.symm, by omega⟩
        omega⟩
    have hstep_neg : ∀ r < k,
        shearerCondFrac k p (k - dPos - r) ≤ Ξ (Sneg r) / Ξ (Sneg (r + 1)) := fun r hr ↦ by
      have her : Sneg (r + 1) = (Sneg r).erase (-(r + 1 : ℤ)) := Finset.ext fun x ↦ by
        simp only [Sneg, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hx, h⟩ ↦ ⟨by omega, hx, by omega⟩, fun ⟨_, hx, h⟩ ↦ ⟨hx, by omega⟩⟩
      rw [her]; exact intFuzz_erase_step hk hp (Finset.filter_subset _ B) (-(r + 1 : ℤ))
        (Nat.sub_le_of_le_add (by omega)) (hcard ▸ ih) fun _ ↦ Finset.sup_le fun q hq ↦ by
          rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
          rcases Finset.mem_map.mp (Finset.mem_filter.mp h2).1 with ⟨y, hy, hyq⟩
          rw [← her] at hy; have hy' := Finset.mem_filter.mp hy
          have hq2 : y + -(-(r + 1 : ℤ)) = q.2 := hyq; have := (Finset.mem_filter.mp h2).2
          have : dPos ≤ y.natAbs := sideMinDist_le_natAbs k (S := B.filter (0 < ·))
            (Finset.mem_filter.mpr ⟨hy'.1, (by omega : 0 < y)⟩)
          have : 1 ≤ q.1.natAbs := Int.natAbs_pos.mpr (Finset.mem_filter.mp h1).2.ne; omega
    have hstep_pos : ∀ r < k, shearerRoot k p ≤ Ξ (Spos r) / Ξ (Spos (r + 1)) := fun r hr ↦ by
      have her : Spos (r + 1) = (Spos r).erase (r + 1 : ℤ) := Finset.ext fun x ↦ by
        simp only [Spos, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hx, h⟩ ↦ ⟨by omega, hx, by omega⟩, fun ⟨_, hx, h⟩ ↦ ⟨hx, by omega⟩⟩
      rw [← shearerCondFrac_zero_right k p, her]
      exact intFuzz_erase_step hk hp (Finset.filter_subset _ B) (r + 1 : ℤ) (Nat.zero_le k)
        (hcard ▸ ih) fun _ ↦ Finset.sup_le fun q hq ↦ by
          rcases Finset.mem_product.mp hq with ⟨h1, _⟩
          rcases Finset.mem_map.mp (Finset.mem_filter.mp h1).1 with ⟨y, hy, hyq⟩
          rw [← her] at hy; have hy' := Finset.mem_filter.mp hy
          have hq1 : y + -(r + 1 : ℤ) = q.1 := hyq; have := (Finset.mem_filter.mp h1).2; omega
    have htail : ∀ {a : ℕ}, k - dPos ≤ a → a ≤ k → shearerRoot k p ^ (k - a) ≤
        ∏ r ∈ Finset.Ico a k, Ξ (Sneg r) / Ξ (Sneg (r + 1)) := fun {a} ha1 ha2 ↦ by
      rw [← Nat.card_Ico a k, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hξ_pos.le) fun r hr ↦ by
        simpa [show k - dPos - r = 0 by rw [Finset.mem_Ico] at hr; omega] using
          hstep_neg r (Finset.mem_Ico.mp hr).2
    have hpos_prod : shearerRoot k p ^ (k + 1 - dPos) ≤ Ξ (Sneg k) / Ξ (Spos k) := by
      rw [← hSpos_start,
        ← prod_Ico_div_succ_rev (f := fun r ↦ Ξ (Spos r)) (by omega) fun _ _ _ ↦ (hΞ_pos _).ne',
        show k + 1 - dPos = (Finset.Ico (dPos - 1) k).card by rw [Nat.card_Ico]; omega,
        ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hξ_pos.le)
        fun r hr ↦ hstep_pos r (Finset.mem_Ico.mp hr).2
    let g := shearerTwoSidedGap k B; have hg_le : g ≤ k := shearerTwoSidedGap_le k B
    have hden_bound : ((g : ℝ) * shearerRoot k p - ((g : ℝ) - 1)) * shearerRoot k p ^ k ≤
        Ξ B / Ξ (Spos k) := by
      by_cases hsum : k + 2 ≤ dNeg + dPos
      · have hg0 : g = 0 := by omega
        rw [hg0]; simp only [Nat.cast_zero, zero_mul, zero_sub, neg_neg, one_mul]
        have hneg_prod := htail (a := dNeg - 1) (by omega) (by omega)
        rw [prod_Ico_div_succ_rev (f := fun r ↦ Ξ (Sneg r)) (by omega) fun _ _ _ ↦ (hΞ_pos _).ne',
          hSneg_start] at hneg_prod
        have hmul := mul_le_mul hneg_prod hpos_prod (by positivity)
          (div_nonneg (hΞ_pos _).le (hΞ_pos _).le)
        rw [← pow_add, div_mul_div_cancel₀ (hΞ_pos _).ne'] at hmul
        exact (pow_le_pow_of_le_one hξ_pos.le hξ_le1 (by omega)).trans hmul
      · have hpart1 : ((g : ℝ) * shearerRoot k p - ((g : ℝ) - 1)) ≤
            ∏ r ∈ Finset.Ico (dNeg - 1) (k - dPos + 1), Ξ (Sneg r) / Ξ (Sneg (r + 1)) := by
          rw [show g = k + 2 - (dNeg + dPos) from hg_eq,
            ← prod_Ico_shearerCondFrac_rev hk hp hdNeg_pos hdPos_pos hsum]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ shearerCondFrac_nonneg hp (by omega))
            fun r hr ↦ hstep_neg r (by rw [Finset.mem_Ico] at hr; omega)
        have hneg_prod := mul_le_mul hpart1 (htail (a := k - dPos + 1) (by omega) (by omega))
          (by positivity) (Finset.prod_nonneg fun _ _ ↦ div_nonneg (hΞ_pos _).le (hΞ_pos _).le)
        rw [Finset.prod_Ico_consecutive (f := fun r ↦ Ξ (Sneg r) / Ξ (Sneg (r + 1)))
            (m := dNeg - 1) (n := k - dPos + 1) (k := k) (by omega) (by omega),
          prod_Ico_div_succ_rev (f := fun r ↦ Ξ (Sneg r)) (by omega) fun _ _ _ ↦ (hΞ_pos _).ne',
          hSneg_start] at hneg_prod
        have hmul := mul_le_mul hneg_prod hpos_prod (by positivity)
          (div_nonneg (hΞ_pos _).le (hΞ_pos _).le)
        rwa [mul_assoc, ← pow_add, show k - (k - dPos + 1) + (k + 1 - dPos) = k by omega,
          div_mul_div_cancel₀ (hΞ_pos _).ne'] at hmul
    have hdg_pos := shearerCondFrac_denom_pos hp hg_le
    have hinv : Ξ (Spos k) / Ξ B ≤
        1 / (((g : ℝ) * shearerRoot k p - ((g : ℝ) - 1)) * shearerRoot k p ^ k) := by
      rw [div_le_div_iff₀ (hΞ_pos B) (mul_pos hdg_pos (pow_pos hξ_pos k)), one_mul, mul_comm]
      exact (le_div_iff₀ (hΞ_pos (Spos k))).mp hden_bound
    have hterm : (1 - p) * (Ξ (Spos k) / Ξ B) ≤
        (1 - shearerRoot k p) / ((g : ℝ) * shearerRoot k p - ((g : ℝ) - 1)) := by
      refine (mul_le_mul_of_nonneg_left hinv (sub_nonneg.mpr hp.2)).trans_eq ?_
      rw [← shearerPoly_shearerRoot hp, shearerPoly_def]
      field_simp [hdg_pos.ne', (pow_pos hξ_pos k).ne']
    have hrec : Ξ (insert 0 B) / Ξ B = 1 - (1 - p) * (Ξ (Spos k) / Ξ B) := by
      dsimp only [Ξ]; rw [shearerFunction_insert_of_notMem G h0 p, ← hSpos_k, sub_div,
        div_self (hΞ_pos B).ne', mul_div_assoc]
    exact (le_div_iff₀ (hΞ_pos B)).mp <| by
      rw [← one_sub_div_shearerCondFrac_denom hk hp hg_le, hrec]; linarith

/-- One-sided conditional minoration (multiplicative form):
$\mathfrak{f}_k(g_B)\,\Xi_B(p) \le \Xi_{\{0\} \cup B}(p)$ for $0 \notin B$. -/
theorem shearerCondFrac_mul_le_intLineGraph {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {B : Finset ℤ} (h0 : (0 : ℤ) ∉ B) :
    shearerCondFrac k p (shearerFuzzGap k B) *
        shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p ≤
      shearerFunction (SimpleGraph.intLineGraph.graphPower k) (insert 0 B) p :=
  (mul_le_mul_of_nonneg_right
      (shearerCondFrac_antitoneOn hp (shearerTwoSidedGap_le k B) (shearerFuzzGap_le h0)
        (shearerTwoSidedGap_le_shearerFuzzGap k B))
      (shearerFunction_nonneg_of_shearerThreshold_le _
        (shearerThreshold_graphPower_intLineGraph k ▸ hp.1) hp.2 B)).trans
    (shearerCondFrac_twoSidedGap_mul_le_intLineGraph hp h0)

/-- Conditional minoration at $0 \in \mathbb{Z}$:
$\mathfrak{f}_k(g_B) \le \Xi_{\{0\} \cup B}(p) / \Xi_B(p)$ for $0 \notin B$ and $\Xi_B(p) > 0$. -/
theorem shearerCondFrac_le_cond_zero_intLineGraph {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {B : Finset ℤ} (h0 : (0 : ℤ) ∉ B)
    (hBpos : 0 < shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p) :
    shearerCondFrac k p (shearerFuzzGap k B) ≤
      shearerFunction (SimpleGraph.intLineGraph.graphPower k) (insert 0 B) p /
        shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p :=
  (le_div_iff₀ hBpos).mpr (shearerCondFrac_mul_le_intLineGraph hp h0)

/-- Shift-invariant conditional minoration at any $x \in \mathbb{Z}$ with $x \notin B$ and
$\Xi_B(p) > 0$. -/
theorem shearerCondFrac_le_cond_intLineGraph {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {x : ℤ} {B : Finset ℤ} (hx : x ∉ B)
    (hBpos : 0 < shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p) :
    shearerCondFrac k p (B.sup fun b ↦ k + 1 - (b - x).natAbs) ≤
      shearerFunction (SimpleGraph.intLineGraph.graphPower k) (insert x B) p /
        shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p := by
  let e := intFuzzShiftEmbedding k (-x); let T := B.map e.toEmbedding
  have hT0 : (0 : ℤ) ∉ T := by
    simp only [T, Finset.mem_map, not_exists, not_and]; intro b hb heq
    exact hx ((show b = x by change b + -x = 0 at heq; omega) ▸ hb)
  have hgap : shearerFuzzGap k T = B.sup fun b ↦ k + 1 - (b - x).natAbs := by
    rw [shearerFuzzGap_def, Finset.sup_map]
    exact Finset.sup_congr rfl fun b _ ↦ by
      change k + 1 - (b + -x).natAbs = k + 1 - (b - x).natAbs; rw [← sub_eq_add_neg]
  have hB_eq := (shearerFunction_map_embedding e B p).symm
  rw [← hgap, shearerFunction_intFuzz_insert_shift k p x B, hB_eq]
  exact shearerCondFrac_le_cond_zero_intLineGraph hp hT0 (hB_eq ▸ hBpos)

private lemma cond_shearerMeasure_intLineGraph_eq {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (x : ℤ) (B : Finset ℤ) :
    (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p).real
        {σ | σ x = true ∧ ∀ b ∈ B, σ b = true} /
      (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p).real
        {σ | ∀ b ∈ B, σ b = true} =
      shearerFunction (SimpleGraph.intLineGraph.graphPower k) (insert x B) p /
        shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p := by
  have hsh := shearerThreshold_graphPower_intLineGraph k ▸ hp
  rw [show {σ : ℤ → Bool | σ x = true ∧ ∀ b ∈ B, σ b = true} =
        {σ : ℤ → Bool | ∀ b ∈ insert x B, σ b = true} by ext σ; simp,
    shearerMeasure_real_allTrue_eq_shearerFunction _ hsh (insert x B),
    shearerMeasure_real_allTrue_eq_shearerFunction _ hsh B]

/-- Measure-theoretic conditional minoration under `shearerMeasure (intLineGraph.graphPower k) p`
at any $x \in \mathbb{Z}$ with $x \notin B$ and $\Xi_B(p) > 0$. -/
theorem shearerCondFrac_le_cond_shearerMeasure_intLineGraph {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {x : ℤ} {B : Finset ℤ} (hx : x ∉ B)
    (hBpos : 0 < shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p) :
    shearerCondFrac k p (B.sup fun b ↦ k + 1 - (b - x).natAbs) ≤
      (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p).real
          {σ | σ x = true ∧ ∀ b ∈ B, σ b = true} /
        (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p).real
          {σ | ∀ b ∈ B, σ b = true} :=
  cond_shearerMeasure_intLineGraph_eq hp x B ▸ shearerCondFrac_le_cond_intLineGraph hp hx hBpos

private lemma shearerRoot_le_cond_intLineGraph_of_lt {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {x : ℤ} {B : Finset ℤ} (hB : ∀ b ∈ B, b < x)
    (hBpos : 0 < shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p) :
    shearerRoot k p ≤
      shearerFunction (SimpleGraph.intLineGraph.graphPower k) (insert x B) p /
        shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p := by
  let e := intFuzzShiftEmbedding k (-x); let T := B.map e.toEmbedding
  have hT0 : (0 : ℤ) ∉ T := by
    simp only [T, Finset.mem_map, not_exists, not_and]; intro b hb heq
    have := hB b hb; change b + -x = 0 at heq; omega
  have hTgap : shearerTwoSidedGap k T = 0 := by
    have hmt : T.filter (0 < ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun z hz ↦ by
      rcases Finset.mem_map.mp hz with ⟨b, hb, rfl⟩
      have := hB b hb; change ¬ 0 < b + -x; omega
    simp [shearerTwoSidedGap_def, hmt]
  have hB_eq := (shearerFunction_map_embedding e B p).symm
  rw [shearerFunction_intFuzz_insert_shift k p x B, hB_eq, le_div_iff₀ (hB_eq ▸ hBpos)]
  simpa [hTgap] using shearerCondFrac_twoSidedGap_mul_le_intLineGraph hp hT0

/-- One-sided escaping conditional minoration under `shearerMeasure (intLineGraph.graphPower k) p`
for any finite $B \subseteq (-\infty, x)$ with $\Xi_B(p) > 0$. -/
theorem shearerRoot_le_cond_shearerMeasure_intLineGraph_of_lt {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {x : ℤ} {B : Finset ℤ} (hB : ∀ b ∈ B, b < x)
    (hBpos : 0 < shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p) :
    shearerRoot k p ≤
      (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p).real
          {σ | σ x = true ∧ ∀ b ∈ B, σ b = true} /
        (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p).real
          {σ | ∀ b ∈ B, σ b = true} :=
  cond_shearerMeasure_intLineGraph_eq hp x B ▸ shearerRoot_le_cond_intLineGraph_of_lt hp hB hBpos

/-- Escaping conditional minoration on $[0, n)$ under
`shearerMeasure (intLineGraph.graphPower k) p`. -/
theorem shearerRoot_le_cond_shearerMeasure_intLineGraph_Ico {k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (hkp : 0 < k ∨ 0 < p) (n : ℕ) :
    shearerRoot k p ≤
      (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p).real
          {σ | σ (n : ℤ) = true ∧ ∀ i ∈ Finset.Ico (0 : ℤ) n, σ i = true} /
        (shearerMeasure (SimpleGraph.intLineGraph.graphPower k) p).real
          {σ | ∀ i ∈ Finset.Ico (0 : ℤ) n, σ i = true} :=
  shearerRoot_le_cond_shearerMeasure_intLineGraph_of_lt hp
    (fun _ hi ↦ (Finset.mem_Ico.mp hi).2) (shearerFunction_intLineGraph_fuzz_pos hp hkp _)

end TwoSidedConditionalMinoration

/-! ### Universal lower bounds for $k$-independent fields on $\mathbb{Z}$ and $\mathbb{N}$ -/

section UniversalKIndependentBounds

private lemma cond_le_of_isKIndependent {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
    (hkind : IsKIndependent G k (fun v σ ↦ σ v) μ) {p c : ℝ}
    (hsh : p ∈ Set.Icc (shearerThreshold (G.graphPower k)) 1) {x : V} {B : Finset V}
    (hmarg : ∀ v ∈ insert x B, p ≤ μ.real {σ | σ v = true})
    (hBpos : 0 < shearerFunction (G.graphPower k) B p)
    (hc : c ≤ shearerFunction (G.graphPower k) (insert x B) p /
        shearerFunction (G.graphPower k) B p) :
    0 < μ.real {σ | ∀ b ∈ B, σ b = true} ∧
      c ≤ μ.real {σ | σ x = true ∧ ∀ b ∈ B, σ b = true} / μ.real {σ | ∀ b ∈ B, σ b = true} := by
  have hmin := shearerMeasure_cond_le_of_isStrongDependencyGraph
    (isKIndependent_iff_isStrongDependencyGraph.mp hkind) hsh hmarg (Finset.subset_insert x B) hBpos
  rw [shearerMeasure_real_allTrue_eq_shearerFunction _ hsh (insert x B),
    shearerMeasure_real_allTrue_eq_shearerFunction _ hsh B] at hmin
  rw [show {σ : V → Bool | σ x = true ∧ ∀ b ∈ B, σ b = true} =
      {σ : V → Bool | ∀ b ∈ insert x B, σ b = true} by ext σ; simp]
  exact ⟨hmin.1, hc.trans hmin.2⟩

private lemma pow_le_allTrue_of_isKIndependent {V : Type*} {G : SimpleGraph V} {k n : ℕ}
    {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
    (hkind : IsKIndependent G k (fun v σ ↦ σ v) μ) {p : ℝ}
    (hp : p ∈ Set.Icc (pShearerKFuzz k) 1)
    (hsh : p ∈ Set.Icc (shearerThreshold (G.graphPower k)) 1)
    (e : (SimpleGraph.pathGraph n).graphPower k ↪g G.graphPower k) {S : Finset V}
    (hS : S = Finset.univ.map e.toEmbedding) (hmarg : ∀ i ∈ S, p ≤ μ.real {σ | σ i = true}) :
    (shearerRoot k p) ^ n ≤ μ.real {σ | ∀ i ∈ S, σ i = true} := by
  have hmin := shearerMeasure_le_of_isStrongDependencyGraph
    (isKIndependent_iff_isStrongDependencyGraph.mp hkind) hsh hmarg
  rw [shearerMeasure_real_allTrue_eq_shearerFunction _ hsh, hS,
    shearerFunction_map_embedding e Finset.univ p] at hmin
  exact (shearerRoot_pow_le_shearerFunction_pathGraph_fuzz hp n).trans (hS ▸ hmin)

private lemma shearerFunction_natFuzz_insert_eq (k : ℕ) (p : ℝ) (x : ℕ) (B : Finset ℕ) :
    shearerFunction (SimpleGraph.intLineGraph.graphPower k)
        (insert (x : ℤ) (B.map (natFuzzToIntFuzzEmbedding k).toEmbedding)) p =
      shearerFunction (SimpleGraph.natLineGraph.graphPower k) (insert x B) p := by
  rw [show insert (x : ℤ) (B.map (natFuzzToIntFuzzEmbedding k).toEmbedding) =
      (insert x B).map (natFuzzToIntFuzzEmbedding k).toEmbedding by rw [Finset.map_insert]; rfl]
  exact shearerFunction_map_embedding (natFuzzToIntFuzzEmbedding k) (insert x B) p

/-- Universal conditional minoration for any $k$-independent Bernoulli field on $\mathbb{Z}$. -/
theorem shearerCondFrac_le_cond_of_isKIndependent_intLineGraph {k : ℕ} {μ : Measure (ℤ → Bool)}
    [IsProbabilityMeasure μ] (hkind : IsKIndependent SimpleGraph.intLineGraph k (fun n σ ↦ σ n) μ)
    {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {x : ℤ} {B : Finset ℤ} (hx : x ∉ B)
    (hmarg : ∀ v ∈ insert x B, p ≤ μ.real {σ | σ v = true})
    (hBpos : 0 < shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p) :
    0 < μ.real {σ | ∀ b ∈ B, σ b = true} ∧
      shearerCondFrac k p (B.sup fun b ↦ k + 1 - (b - x).natAbs) ≤
        μ.real {σ | σ x = true ∧ ∀ b ∈ B, σ b = true} / μ.real {σ | ∀ b ∈ B, σ b = true} :=
  cond_le_of_isKIndependent hkind (shearerThreshold_graphPower_intLineGraph k ▸ hp) hmarg hBpos
    (shearerCondFrac_le_cond_intLineGraph hp hx hBpos)

/-- Universal exponential all-`true` lower bound on $[a, a + n)$ for $k$-independent fields on
$\mathbb{Z}$. -/
theorem shearerRoot_pow_le_allTrue_of_isKIndependent_intLineGraph {k : ℕ} {μ : Measure (ℤ → Bool)}
    [IsProbabilityMeasure μ] (hkind : IsKIndependent SimpleGraph.intLineGraph k (fun n σ ↦ σ n) μ)
    {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (a : ℤ) (n : ℕ)
    (hmarg : ∀ i ∈ Finset.Ico a (a + n), p ≤ μ.real {σ | σ i = true}) :
    (shearerRoot k p) ^ n ≤ μ.real {σ | ∀ i ∈ Finset.Ico a (a + n), σ i = true} :=
  pow_le_allTrue_of_isKIndependent hkind hp (shearerThreshold_graphPower_intLineGraph k ▸ hp)
    (pathGraphFuzzShiftEmbedding n k a) (by
      ext z; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨⟨(z - a).toNat, by omega⟩, by change ((z - a).toNat : ℤ) + a = z; omega⟩,
        fun ⟨i, hi⟩ ↦ by rw [← hi]; change a ≤ (i.1 : ℤ) + a ∧ (i.1 : ℤ) + a < a + n; omega⟩) hmarg

/-- Universal escaping conditional lower bound for $k$-independent fields on $\mathbb{Z}$. -/
theorem shearerRoot_le_cond_escaping_of_isKIndependent_intLineGraph {k : ℕ} {μ : Measure (ℤ → Bool)}
    [IsProbabilityMeasure μ] (hkind : IsKIndependent SimpleGraph.intLineGraph k (fun n σ ↦ σ n) μ)
    {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {x : ℤ} {B : Finset ℤ} (hB : ∀ b ∈ B, b < x)
    (hmarg : ∀ v ∈ insert x B, p ≤ μ.real {σ | σ v = true})
    (hBpos : 0 < shearerFunction (SimpleGraph.intLineGraph.graphPower k) B p) :
    0 < μ.real {σ | ∀ b ∈ B, σ b = true} ∧
      shearerRoot k p ≤
        μ.real {σ | σ x = true ∧ ∀ b ∈ B, σ b = true} / μ.real {σ | ∀ b ∈ B, σ b = true} :=
  cond_le_of_isKIndependent hkind (shearerThreshold_graphPower_intLineGraph k ▸ hp) hmarg hBpos
    (shearerRoot_le_cond_intLineGraph_of_lt hp hB hBpos)

/-- Universal conditional minoration for any $k$-independent Bernoulli field on $\mathbb{N}$. -/
theorem shearerCondFrac_le_cond_of_isKIndependent_natLineGraph {k : ℕ} {μ : Measure (ℕ → Bool)}
    [IsProbabilityMeasure μ] (hkind : IsKIndependent SimpleGraph.natLineGraph k (fun n σ ↦ σ n) μ)
    {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {x : ℕ} {B : Finset ℕ} (hx : x ∉ B)
    (hmarg : ∀ v ∈ insert x B, p ≤ μ.real {σ | σ v = true})
    (hBpos : 0 < shearerFunction (SimpleGraph.natLineGraph.graphPower k) B p) :
    0 < μ.real {σ | ∀ b ∈ B, σ b = true} ∧
      shearerCondFrac k p (B.sup fun b ↦ k + 1 - ((b : ℤ) - x).natAbs) ≤
        μ.real {σ | σ x = true ∧ ∀ b ∈ B, σ b = true} / μ.real {σ | ∀ b ∈ B, σ b = true} := by
  refine cond_le_of_isKIndependent hkind (shearerThreshold_graphPower_natLineGraph k ▸ hp)
    hmarg hBpos ?_
  let B' := B.map (natFuzzToIntFuzzEmbedding k).toEmbedding
  have hx' : (x : ℤ) ∉ B' := by
    simp only [B', Finset.mem_map, not_exists, not_and]; intro b hb h
    exact hx ((Nat.cast_injective h) ▸ hb)
  have hB'_eq := shearerFunction_map_embedding (natFuzzToIntFuzzEmbedding k) B p
  have h := shearerCondFrac_le_cond_intLineGraph hp hx' (hB'_eq.symm ▸ hBpos)
  rwa [show B'.sup (fun b ↦ k + 1 - (b - (x : ℤ)).natAbs) =
        B.sup fun b ↦ k + 1 - ((b : ℤ) - x).natAbs by rw [Finset.sup_map]; rfl,
    shearerFunction_natFuzz_insert_eq, hB'_eq] at h

/-- Universal exponential all-`true` lower bound on `Finset.range n` for $k$-independent fields
on $\mathbb{N}$. -/
theorem shearerRoot_pow_le_allTrue_of_isKIndependent_natLineGraph {k : ℕ} {μ : Measure (ℕ → Bool)}
    [IsProbabilityMeasure μ] (hkind : IsKIndependent SimpleGraph.natLineGraph k (fun n σ ↦ σ n) μ)
    {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) (n : ℕ)
    (hmarg : ∀ i ∈ Finset.range n, p ≤ μ.real {σ | σ i = true}) :
    (shearerRoot k p) ^ n ≤ μ.real {σ | ∀ i ∈ Finset.range n, σ i = true} :=
  pow_le_allTrue_of_isKIndependent hkind hp (shearerThreshold_graphPower_natLineGraph k ▸ hp)
    (pathGraphFuzzToNatFuzzEmbedding n k) (by
      ext i; simp only [Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩) hmarg

/-- Universal escaping conditional lower bound for $k$-independent fields on $\mathbb{N}$. -/
theorem shearerRoot_le_cond_escaping_of_isKIndependent_natLineGraph {k : ℕ} {μ : Measure (ℕ → Bool)}
    [IsProbabilityMeasure μ] (hkind : IsKIndependent SimpleGraph.natLineGraph k (fun n σ ↦ σ n) μ)
    {p : ℝ} (hp : p ∈ Set.Icc (pShearerKFuzz k) 1) {x : ℕ} {B : Finset ℕ} (hB : ∀ b ∈ B, b < x)
    (hmarg : ∀ v ∈ insert x B, p ≤ μ.real {σ | σ v = true})
    (hBpos : 0 < shearerFunction (SimpleGraph.natLineGraph.graphPower k) B p) :
    0 < μ.real {σ | ∀ b ∈ B, σ b = true} ∧
      shearerRoot k p ≤
        μ.real {σ | σ x = true ∧ ∀ b ∈ B, σ b = true} / μ.real {σ | ∀ b ∈ B, σ b = true} := by
  refine cond_le_of_isKIndependent hkind (shearerThreshold_graphPower_natLineGraph k ▸ hp)
    hmarg hBpos ?_
  have hB' : ∀ b ∈ B.map (natFuzzToIntFuzzEmbedding k).toEmbedding, b < (x : ℤ) := fun b hb ↦ by
    rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩; change (a : ℤ) < x; exact_mod_cast hB a ha
  have hB'_eq := shearerFunction_map_embedding (natFuzzToIntFuzzEmbedding k) B p
  have h := shearerRoot_le_cond_intLineGraph_of_lt hp hB' (hB'_eq.symm ▸ hBpos)
  rwa [shearerFunction_natFuzz_insert_eq, hB'_eq] at h

end UniversalKIndependentBounds

/-! ### Concrete witness at $k = 1, p = 3 / 4$ -/

section ConcreteWitness

/-- At $k = 1, p = 3 / 4 = p_{\mathrm{Sh}}(\mathbb{Z}^{(1)})$, `shearerRoot 1 (3 / 4) = 1 / 2`. -/
theorem shearerRoot_one_three_quarters : shearerRoot 1 (3 / 4 : ℝ) = 1 / 2 := by
  rw [← pShearerKFuzz_one, shearerRoot_pShearerKFuzz 1]; norm_num

/-- At $k = 1, p = 3 / 4$, `shearerCondFrac 1 (3 / 4) 0 = 1 / 2`. -/
theorem shearerCondFrac_one_three_quarters_zero : shearerCondFrac 1 (3 / 4 : ℝ) 0 = 1 / 2 := by
  rw [shearerCondFrac_zero_right, shearerRoot_one_three_quarters]

/-- At $k = 1, p = 3 / 4$, `shearerCondFrac 1 (3 / 4) 1 = 0`. -/
theorem shearerCondFrac_one_three_quarters_one : shearerCondFrac 1 (3 / 4 : ℝ) 1 = 0 := by
  rw [shearerCondFrac_def, ite_eq_right Nat.one_ne_zero, shearerRoot_one_three_quarters]; norm_num

/-- Concrete closed-form witness at $k = 1, p = 3 / 4$:
$\Xi_{[n]_{(1)}}(3 / 4) = (n + 2) / 2^{n + 1} \ge (1 / 2)^n$ for every $n \in \mathbb{N}$. -/
theorem shearerFunction_pathGraph_fuzz_one_three_quarters (n : ℕ) :
    shearerFunction ((SimpleGraph.pathGraph n).graphPower 1) Finset.univ (3 / 4 : ℝ) =
        ((n : ℝ) + 2) / (2 : ℝ) ^ (n + 1) ∧
      ((1 / 2 : ℝ) ^ n ≤
        shearerFunction ((SimpleGraph.pathGraph n).graphPower 1) Finset.univ (3 / 4 : ℝ)) := by
  have heq : ∀ m : ℕ,
      shearerFunction ((SimpleGraph.pathGraph m).graphPower 1) Finset.univ (3 / 4 : ℝ) =
        ((m : ℝ) + 2) / (2 : ℝ) ^ (m + 1) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | m
      · rw [shearerFunction_pathGraph_fuzz_zero]; norm_num
      · rw [shearerFunction_pathGraph_fuzz_of_le (by omega)]; norm_num
      · rw [shearerFunction_pathGraph_fuzz_succ 1 (m + 1), show m + 1 - 1 = m by omega,
          ih (m + 1) (by omega), ih m (by omega)]
        push_cast; rw [pow_succ (2 : ℝ) (m + 2), pow_succ (2 : ℝ) (m + 1)]; ring
  refine ⟨heq n, ?_⟩
  rw [heq n, one_div, inv_pow, pow_succ, div_eq_mul_inv, mul_inv]
  nlinarith [show (1 : ℝ) ≤ ((n : ℝ) + 2) * (2 : ℝ)⁻¹ by linarith,
    (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)]

end ConcreteWitness

end ProbabilityTheory
