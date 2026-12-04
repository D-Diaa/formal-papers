module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Birkhoff Divergence Locus, Ratio Sequence, and Halmos's Conservative Divergence Theorem

This module introduces the Birkhoff divergence locus $D_\infty(T, g)$, the Birkhoff ratio sequence
$R_n^T(f, g)$, and the forward-orbit limsup locus, establishes their algebraic, order,
shift-invariance, congruence, and measurability properties, and proves Halmos's conservative
divergence theorem on arbitrary (not necessarily finite or $\sigma$-finite) measure spaces.

## Main declarations

- `MeasureTheory.birkhoffDivergenceLocus`, `MeasureTheory.birkhoffRatio`,
  `MeasureTheory.orbitLimsupSet`: divergence locus, Birkhoff ratio sequence, and forward-orbit
  limsup locus.
- `MeasureTheory.preimage_birkhoffDivergenceLocus`,
  `MeasureTheory.ereal_limsup_birkhoffRatio_comp`, `MeasureTheory.ereal_liminf_birkhoffRatio_comp`,
  `MeasureTheory.tendsto_birkhoffRatio_congr_of_notMem_orbitLimsupSet`,
  `MeasureTheory.tendsto_birkhoffRatio_of_no_oscillation`: shift-invariance, congruence, and
  oscillation-free convergence criteria for Birkhoff ratios.
- `MeasureTheory.measurableSet_birkhoffDivergenceLocus`,
  `MeasureTheory.measurableSet_invariants_birkhoffDivergenceLocus`,
  `MeasureTheory.measurable_birkhoffRatio`,
  `MeasureTheory.exists_invariants_subset_birkhoffDivergenceLocus`: ambient and invariant
  $\sigma$-algebra measurability.
- `MeasureTheory.Conservative.measure_pos_diff_birkhoffDivergenceLocus_eq_zero`,
  `MeasureTheory.Conservative.measure_pos_diff_birkhoffDivergenceLocus_eq_zero_of_aemeasurable`,
  `MeasureTheory.Conservative.ae_mem_birkhoffDivergenceLocus_of_integral_pos`: Halmos's
  conservative divergence theorem and its ergodic consequences.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

section Definitions
variable {Ω : Type*}

/-- The **Birkhoff divergence locus**
$D_\infty(T, g) = \{x \in \Omega \mid \lim_{n \to \infty} S_n^T g(x) = +\infty\}$. -/
def birkhoffDivergenceLocus (T : Ω → Ω) (g : Ω → ℝ) : Set Ω :=
  {x : Ω | Tendsto (fun n : ℕ ↦ birkhoffSum T g n x) atTop atTop}

/-- Definitional equality for `MeasureTheory.birkhoffDivergenceLocus`. -/
lemma birkhoffDivergenceLocus_def (T : Ω → Ω) (g : Ω → ℝ) :
    birkhoffDivergenceLocus T g =
      {x : Ω | Tendsto (fun n : ℕ ↦ birkhoffSum T g n x) atTop atTop} := rfl

/-- Membership characterization for `MeasureTheory.birkhoffDivergenceLocus`. -/
@[simp, grind =] lemma mem_birkhoffDivergenceLocus_iff {T : Ω → Ω} {g : Ω → ℝ} {x : Ω} :
    x ∈ birkhoffDivergenceLocus T g ↔ Tendsto (fun n : ℕ ↦ birkhoffSum T g n x) atTop atTop :=
  Iff.rfl

/-- The **Birkhoff ratio sequence** $R_n^T(f, g)(x) = S_n^T f(x) / S_n^T g(x)$ ($0$ when
$S_n^T g(x) = 0$). -/
noncomputable def birkhoffRatio (T : Ω → Ω) (f g : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  birkhoffSum T f n x / birkhoffSum T g n x

/-- Pointwise evaluation of `MeasureTheory.birkhoffRatio`. -/
@[simp, grind =] lemma birkhoffRatio_apply (T : Ω → Ω) (f g : Ω → ℝ) (n : ℕ) (x : Ω) :
    birkhoffRatio T f g n x = birkhoffSum T f n x / birkhoffSum T g n x := rfl

/-- At horizon $n = 0$, `birkhoffRatio T f g 0 x = 0`. -/
lemma birkhoffRatio_zero (T : Ω → Ω) (f g : Ω → ℝ) (x : Ω) :
    birkhoffRatio T f g 0 x = 0 := by simp

/-- Whenever $S_n^T g(x) = 0$, `birkhoffRatio T f g n x = 0`. -/
lemma birkhoffRatio_of_birkhoffSum_eq_zero {T : Ω → Ω} {f g : Ω → ℝ} {n : ℕ} {x : Ω}
    (h : birkhoffSum T g n x = 0) : birkhoffRatio T f g n x = 0 := by simp [h]

private lemma tendsto_const_add_atTop_iff {α : Type*} {l : Filter α} (c : ℝ) (u : α → ℝ) :
    Tendsto (fun a ↦ c + u a) l atTop ↔ Tendsto u l atTop := by
  simp only [tendsto_atTop]
  exact ⟨fun h b ↦ (h (c + b)).mono fun _ ha ↦ by linarith,
    fun h b ↦ (h (b - c)).mono fun _ ha ↦ by linarith⟩

/-- Exact two-sided invariance $T^{-1}(D_\infty(T, g)) = D_\infty(T, g)$ of the Birkhoff divergence
locus for every self-map $T$ and observable $g$. -/
theorem preimage_birkhoffDivergenceLocus (T : Ω → Ω) (g : Ω → ℝ) :
    T ⁻¹' birkhoffDivergenceLocus T g = birkhoffDivergenceLocus T g := by
  ext x; simp only [mem_preimage, mem_birkhoffDivergenceLocus_iff]
  rw [← tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ birkhoffSum T g n x) (l := atTop) 1]
  simp_rw [birkhoffSum_succ_apply' T g _ x]; exact (tendsto_const_add_atTop_iff (g x) _).symm

/-- If $g(x) \ge 0$ for every $x \in \Omega$, $n \mapsto S_n^T g(x)$ is monotone nondecreasing. -/
theorem monotone_birkhoffSum_of_nonneg {T : Ω → Ω} {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x) (x : Ω) :
    Monotone (fun n : ℕ ↦ birkhoffSum T g n x) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [birkhoffSum_succ_apply]; exact le_add_of_nonneg_right (hg _)

/-- For $g \ge 0$ everywhere, $x \in D_\infty(T, g)$ iff $S_n^T g(x)$ exceeds every real $M$. -/
theorem mem_birkhoffDivergenceLocus_iff_forall_exists_lt {T : Ω → Ω} {g : Ω → ℝ}
    (hg : ∀ x, 0 ≤ g x) {x : Ω} :
    x ∈ birkhoffDivergenceLocus T g ↔ ∀ M : ℝ, ∃ n : ℕ, M < birkhoffSum T g n x := by
  rw [mem_birkhoffDivergenceLocus_iff]
  refine ⟨fun hx M ↦ let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hx (M + 1);
      ⟨N, by linarith [hN N le_rfl]⟩,
    fun hx ↦ tendsto_atTop_atTop_of_monotone (monotone_birkhoffSum_of_nonneg hg x) fun M ↦
      let ⟨n, hn⟩ := hx M; ⟨n, hn.le⟩⟩

/-- The forward-orbit limsup locus $\bigcap_{N \in \mathbb{N}} \bigcup_{k \ge N} T^{-k}(Z_0)$. -/
def orbitLimsupSet (T : Ω → Ω) (Z₀ : Set Ω) : Set Ω :=
  ⋂ N : ℕ, ⋃ k : {k : ℕ // N ≤ k}, T^[k.1] ⁻¹' Z₀

/-- Definitional equality for `MeasureTheory.orbitLimsupSet`. -/
lemma orbitLimsupSet_def (T : Ω → Ω) (Z₀ : Set Ω) :
    orbitLimsupSet T Z₀ = ⋂ N : ℕ, ⋃ k : {k : ℕ // N ≤ k}, T^[k.1] ⁻¹' Z₀ := rfl

/-- Membership characterization for `MeasureTheory.orbitLimsupSet`. -/
@[simp, grind =] lemma mem_orbitLimsupSet_iff {T : Ω → Ω} {Z₀ : Set Ω} {x : Ω} :
    x ∈ orbitLimsupSet T Z₀ ↔ ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ T^[k] x ∈ Z₀ := by simp [orbitLimsupSet]

/-- Non-membership characterization for `MeasureTheory.orbitLimsupSet`. -/
lemma notMem_orbitLimsupSet_iff {T : Ω → Ω} {Z₀ : Set Ω} {x : Ω} :
    x ∉ orbitLimsupSet T Z₀ ↔ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → T^[k] x ∉ Z₀ := by simp [orbitLimsupSet]

/-- Exact two-sided invariance of `MeasureTheory.orbitLimsupSet` under $T$. -/
theorem preimage_orbitLimsupSet (T : Ω → Ω) (Z₀ : Set Ω) :
    T ⁻¹' orbitLimsupSet T Z₀ = orbitLimsupSet T Z₀ := by
  ext x; simp only [mem_preimage, mem_orbitLimsupSet_iff]
  refine ⟨fun hx N ↦ let ⟨k, _, hk⟩ := hx N;
    ⟨k + 1, by omega, by simpa [Function.iterate_succ_apply] using hk⟩, fun hx N ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := hx (N + 1); obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  exact ⟨m, by omega, by simpa [Function.iterate_succ_apply] using hk⟩

private lemma birkhoffSum_shift_congr {T : Ω → Ω} {h₁ h₂ : Ω → ℝ} {Z₀ : Set Ω}
    (hh : ∀ y ∉ Z₀, h₁ y = h₂ y) {x : Ω} {N : ℕ} (hN : ∀ k : ℕ, N ≤ k → T^[k] x ∉ Z₀) (m : ℕ) :
    birkhoffSum T h₂ (m + N) x =
      (birkhoffSum T h₂ N x - birkhoffSum T h₁ N x) + birkhoffSum T h₁ (m + N) x := by
  rw [add_comm m N, birkhoffSum_add_right_apply, birkhoffSum_add_right_apply]
  have htail : birkhoffSum T h₁ m (T^[N] x) = birkhoffSum T h₂ m (T^[N] x) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Function.iterate_add_apply]; exact hh _ (hN (j + N) (by omega))
  linarith

/-- Outside `orbitLimsupSet T Z₀`, observables agreeing on $\Omega \setminus Z_0$ have identical
membership in `birkhoffDivergenceLocus`. -/
theorem mem_birkhoffDivergenceLocus_congr_of_notMem_orbitLimsupSet {T : Ω → Ω}
    {g₁ g₂ : Ω → ℝ} {Z₀ : Set Ω} (h_eq : ∀ y ∉ Z₀, g₁ y = g₂ y) {x : Ω}
    (hx : x ∉ orbitLimsupSet T Z₀) :
    x ∈ birkhoffDivergenceLocus T g₁ ↔ x ∈ birkhoffDivergenceLocus T g₂ := by
  obtain ⟨N, hN⟩ := notMem_orbitLimsupSet_iff.mp hx; simp only [mem_birkhoffDivergenceLocus_iff]
  rw [← tendsto_add_atTop_iff_nat (f := fun n ↦ birkhoffSum T g₁ n x) (l := atTop) N,
    ← tendsto_add_atTop_iff_nat (f := fun n ↦ birkhoffSum T g₂ n x) (l := atTop) N,
    funext (birkhoffSum_shift_congr h_eq hN)]
  exact (tendsto_const_add_atTop_iff _ _).symm

private lemma sum_ge_of_visits {T : Ω → Ω} {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x) {c : ℝ} {x : Ω}
    {S : Finset ℕ} (hS : ∀ j ∈ S, c ≤ g (T^[j] x)) {N : ℕ} (hSN : ∀ j ∈ S, j < N) :
    (S.card : ℝ) * c ≤ birkhoffSum T g N x :=
  calc (S.card : ℝ) * c = ∑ _ ∈ S, c := by simp
    _ ≤ ∑ j ∈ S, g (T^[j] x) := Finset.sum_le_sum hS
    _ ≤ birkhoffSum T g N x := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (hSN j hj)) fun _ _ _ ↦ hg _

private lemma affine_shift_ratio {u₁ v₁ u₂ v₂ : ℕ → ℝ} {cf cg : ℝ}
    (hu : ∀ n, u₂ n = cf + u₁ n) (hv : ∀ n, v₂ n = cg + v₁ n) (hv₁ : Tendsto v₁ atTop atTop) :
    Tendsto (fun n ↦ v₁ n / v₂ n) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ u₂ n / v₂ n - (u₁ n / v₁ n) * (v₁ n / v₂ n)) atTop (𝓝 0) := by
  have hv₂ : Tendsto v₂ atTop atTop := by
    rw [funext hv]; exact (tendsto_const_add_atTop_iff cg v₁).mpr hv₁
  have hinv₂ := tendsto_inv_atTop_zero.comp hv₂
  refine ⟨(by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv₂) :
      Tendsto (fun n ↦ 1 - cg * (v₂ n)⁻¹) atTop (𝓝 1)).congr'
      ((tendsto_atTop.mp hv₂ 1).mono fun n hn ↦ ?_),
    (by simpa using tendsto_const_nhds.mul hinv₂ :
      Tendsto (fun n ↦ cf * (v₂ n)⁻¹) atTop (𝓝 0)).congr'
      ((tendsto_atTop.mp hv₁ 1).mono fun n hn ↦ ?_)⟩ <;> dsimp only
  · rw [show v₁ n = v₂ n - cg by linarith [hv n], sub_div, div_self (by linarith), div_eq_mul_inv]
  · rw [hu n, div_mul_div_cancel₀ (by linarith), add_div, add_sub_cancel_right, div_eq_mul_inv]

private lemma ereal_limsup_eq_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (h : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0)) :
    limsup (fun n ↦ (u n : EReal)) atTop = limsup (fun n ↦ (v n : EReal)) atTop := by
  have hle : ∀ {a b : ℕ → ℝ}, Tendsto (fun n ↦ a n - b n) atTop (𝓝 0) →
      limsup (fun n ↦ (a n : EReal)) atTop ≤ limsup (fun n ↦ (b n : EReal)) atTop := by
    intro a b hab; let w : ℕ → EReal := fun n ↦ ((a n - b n : ℝ) : EReal)
    have hlim : limsup w atTop = 0 := (EReal.tendsto_coe.mpr hab).limsup_eq
    have heq : (fun n ↦ (a n : EReal)) = w + fun n ↦ (b n : EReal) := by
      ext n; simp only [w, Pi.add_apply, ← EReal.coe_add, sub_add_cancel]
    rw [heq]; exact (EReal.limsup_add_le (.inl (hlim ▸ EReal.zero_ne_bot))
      (.inl (hlim ▸ EReal.zero_ne_top))).trans_eq (by rw [hlim, zero_add])
  exact le_antisymm (hle h) (hle (by simpa using h.neg))

private lemma ereal_limsup_mul_one {u v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1)) :
    limsup (fun n ↦ ((u n * v n : ℝ) : EReal)) atTop = limsup (fun n ↦ (u n : EReal)) atTop := by
  have hle : ∀ {a b : ℕ → ℝ}, Tendsto b atTop (𝓝 1) →
      limsup (fun n ↦ ((a n * b n : ℝ) : EReal)) atTop ≤ limsup (fun n ↦ (a n : EReal)) atTop := by
    intro a b hb; refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    obtain ⟨r, hcr, hru⟩ := EReal.exists_between_coe_real hc
    obtain ⟨q, hrq, hqu⟩ := EReal.exists_between_coe_real hru; rw [EReal.coe_lt_coe_iff] at hrq
    have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hqu
    have h1 : ∀ᶠ n in atTop, |b n - 1| < (q - r) / (|r| + 1) := by
      simpa [Real.dist_eq] using hb.eventually (Metric.ball_mem_nhds (1 : ℝ) (by positivity))
    have h2 : ∀ᶠ n in atTop, |b n - 1| < (1 : ℝ) / 2 := by
      simpa [Real.dist_eq] using hb.eventually (Metric.ball_mem_nhds (1 : ℝ) (by positivity))
    refine hcr.le.trans (le_limsup_of_frequently_le
      ((hfreq.and_eventually (h1.and h2)).mono fun n ⟨hqn, hbn, hbn2⟩ ↦ ?_))
    rw [EReal.coe_le_coe_iff]; rw [EReal.coe_lt_coe_iff] at hqn; rw [abs_lt] at hbn2
    by_contra hlt_r; push Not at hlt_r
    have han_bn : a n * b n ≤ r * b n := mul_le_mul_of_nonneg_right hlt_r.le (by linarith)
    have hr_diff : |r * (b n - 1)| < q - r := by
      rw [abs_mul]
      calc |r| * |b n - 1| ≤ (|r| + 1) * |b n - 1| := by gcongr; linarith
        _ < (|r| + 1) * ((q - r) / (|r| + 1)) := by gcongr
        _ = q - r := mul_div_cancel₀ _ (by positivity)
    rw [abs_lt] at hr_diff; linarith [show r * b n - r = r * (b n - 1) by ring]
  refine le_antisymm (hle hv) ?_
  have h_prod := hle (a := fun n ↦ u n * v n) (by simpa using hv.inv₀ one_ne_zero)
  rwa [limsup_congr ((hv.eventually_ne one_ne_zero).mono fun _ hn ↦
    by rw [mul_inv_cancel_right₀ hn])] at h_prod

/-- Exact shift invariance of the `EReal` limsup of `birkhoffRatio T f g n` on
`birkhoffDivergenceLocus T g`. -/
theorem ereal_limsup_birkhoffRatio_comp {T : Ω → Ω} {f g : Ω → ℝ}
    {x : Ω} (hx : x ∈ birkhoffDivergenceLocus T g) :
    limsup (fun n ↦ (birkhoffRatio T f g n (T x) : EReal)) atTop =
      limsup (fun n ↦ (birkhoffRatio T f g n x : EReal)) atTop := by
  have hxT : T x ∈ birkhoffDivergenceLocus T g := by
    change x ∈ T ⁻¹' birkhoffDivergenceLocus T g; rwa [preimage_birkhoffDivergenceLocus]
  obtain ⟨hv, ha⟩ := affine_shift_ratio (fun n ↦ birkhoffSum_succ_apply' T f n x)
    (fun n ↦ birkhoffSum_succ_apply' T g n x) hxT
  rw [← limsup_nat_add (fun n ↦ (birkhoffRatio T f g n x : EReal)) 1]
  exact ((ereal_limsup_eq_of_tendsto_sub_zero ha).trans (ereal_limsup_mul_one hv)).symm

/-- Exact shift invariance of the `EReal` liminf of `birkhoffRatio T f g n` on
`birkhoffDivergenceLocus T g`. -/
theorem ereal_liminf_birkhoffRatio_comp {T : Ω → Ω} {f g : Ω → ℝ}
    {x : Ω} (hx : x ∈ birkhoffDivergenceLocus T g) :
    liminf (fun n ↦ (birkhoffRatio T f g n (T x) : EReal)) atTop =
      liminf (fun n ↦ (birkhoffRatio T f g n x : EReal)) atTop := by
  have hneg : ∀ y : Ω, (fun n : ℕ ↦ (birkhoffRatio T (-f) g n y : EReal)) =
      -(fun n : ℕ ↦ (birkhoffRatio T f g n y : EReal)) := fun y ↦ by
    ext n; simp [birkhoffRatio, birkhoffSum_neg_apply, neg_div, EReal.coe_neg]
  have h_sup := ereal_limsup_birkhoffRatio_comp (f := -f) hx
  rwa [hneg (T x), hneg x, EReal.limsup_neg, EReal.limsup_neg, neg_inj] at h_sup

/-- Outside `orbitLimsupSet T Z₀`, observables agreeing on $\Omega \setminus Z_0$ have identical
Birkhoff ratio limits on `birkhoffDivergenceLocus T g₁`. -/
theorem tendsto_birkhoffRatio_congr_of_notMem_orbitLimsupSet {T : Ω → Ω}
    {f₁ f₂ g₁ g₂ : Ω → ℝ} {Z₀ : Set Ω} (hf : ∀ y ∉ Z₀, f₁ y = f₂ y)
    (hg : ∀ y ∉ Z₀, g₁ y = g₂ y) {x : Ω} (hxZ : x ∉ orbitLimsupSet T Z₀)
    (hxD : x ∈ birkhoffDivergenceLocus T g₁) {c : ℝ}
    (hconv : Tendsto (fun n ↦ birkhoffRatio T f₁ g₁ n x) atTop (𝓝 c)) :
    Tendsto (fun n ↦ birkhoffRatio T f₂ g₂ n x) atTop (𝓝 c) := by
  obtain ⟨N, hN⟩ := notMem_orbitLimsupSet_iff.mp hxZ
  rw [← tendsto_add_atTop_iff_nat (f := fun n ↦ birkhoffRatio T f₂ g₂ n x) (l := 𝓝 c) N]
  have hcN := (tendsto_add_atTop_iff_nat (f := fun n ↦ birkhoffRatio T f₁ g₁ n x) (l := 𝓝 c) N).mpr
    hconv
  have hdN := (tendsto_add_atTop_iff_nat (f := fun n ↦ birkhoffSum T g₁ n x) (l := atTop) N).mpr hxD
  obtain ⟨hv, ha⟩ := affine_shift_ratio (birkhoffSum_shift_congr hf hN)
    (birkhoffSum_shift_congr hg hN) hdN
  simpa [birkhoffRatio, sub_add_cancel] using ha.add (hcN.mul hv)

private lemma exists_two_rats_between_ereal {a b : EReal} (h : a < b) :
    ∃ p q : ℚ, p < q ∧ a < ((p : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < b := by
  obtain ⟨u, hau, hub⟩ := EReal.exists_between_coe_real h
  obtain ⟨v, huv, hvb⟩ := EReal.exists_between_coe_real hub
  obtain ⟨p, hup, hpv⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp huv)
  obtain ⟨q, hpq_real, hqv⟩ := exists_rat_btwn hpv
  exact ⟨p, q, Rat.cast_lt.mp hpq_real, hau.trans (EReal.coe_lt_coe_iff.mpr hup),
    (EReal.coe_lt_coe_iff.mpr hqv).trans hvb⟩

/-- Pointwise convergence of `birkhoffRatio T f₀ g₀ n x` on `birkhoffDivergenceLocus T g₀` from a
finite upper bound on the `|f₀|`-ratio limsup and absence of rational oscillation. -/
theorem tendsto_birkhoffRatio_of_no_oscillation {T : Ω → Ω} {f₀ g₀ : Ω → ℝ} {x : Ω}
    (hxD₀ : x ∈ birkhoffDivergenceLocus T g₀) {M : ℕ}
    (hL_abs_le : limsup (fun n ↦ (birkhoffRatio T (fun y ↦ |f₀ y|) g₀ n x : EReal)) atTop ≤
      ((M : ℝ) + 1 : ℝ))
    (h_no_osc : ∀ p q : ℚ, p < q →
      ¬(liminf (fun n ↦ (birkhoffRatio T f₀ g₀ n x : EReal)) atTop < ((p : ℝ) : EReal) ∧
        ((q : ℝ) : EReal) < limsup (fun n ↦ (birkhoffRatio T f₀ g₀ n x : EReal)) atTop)) :
    Tendsto (fun n ↦ birkhoffRatio T f₀ g₀ n x) atTop
      (𝓝 (limsup (fun n ↦ (birkhoffRatio T f₀ g₀ n x : EReal)) atTop).toReal) := by
  have habs_dom : ∀ᶠ n in atTop,
      |birkhoffRatio T f₀ g₀ n x| ≤ birkhoffRatio T (fun y ↦ |f₀ y|) g₀ n x := by
    filter_upwards [tendsto_atTop.mp hxD₀ 1] with n hn
    have hg_pos : 0 < birkhoffSum T g₀ n x := by linarith
    rw [birkhoffRatio, birkhoffRatio, abs_div, abs_of_pos hg_pos]
    exact div_le_div_of_nonneg_right
      (by simpa [birkhoffSum] using Finset.abs_sum_le_sum_abs (fun k ↦ f₀ (T^[k] x)) _) hg_pos.le
  have hsup_le_abs := limsup_le_limsup <|
    habs_dom.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans hn)
  have hneg_le_inf : -limsup (fun n ↦ (birkhoffRatio T (fun y ↦ |f₀ y|) g₀ n x : EReal)) atTop ≤
      liminf (fun n ↦ (birkhoffRatio T f₀ g₀ n x : EReal)) atTop := by
    have h1 := limsup_le_limsup <| habs_dom.mono fun _ hn ↦
      EReal.coe_le_coe_iff.mpr ((neg_le_abs _).trans hn)
    have h2 : (fun n : ℕ ↦ ((-birkhoffRatio T f₀ g₀ n x : ℝ) : EReal)) =
        -(fun n ↦ (birkhoffRatio T f₀ g₀ n x : EReal)) := by ext n; simp [EReal.coe_neg]
    rw [h2, EReal.limsup_neg] at h1; exact EReal.neg_le.mp h1
  have htop := lt_top_iff_ne_top.mp ((hsup_le_abs.trans hL_abs_le).trans_lt (EReal.coe_lt_top _))
  have hinf_ne_bot : liminf (fun n ↦ (birkhoffRatio T f₀ g₀ n x : EReal)) atTop ≠ ⊥ := by
    have h_gt : (⊥ : EReal) < ((-((M : ℝ) + 1) : ℝ) : EReal) := EReal.bot_lt_coe _
    have h_neg_coe := (EReal.coe_neg ((M : ℝ) + 1)).symm
    exact (h_gt.trans_le ((h_neg_coe ▸ EReal.neg_le_neg_iff.mpr hL_abs_le).trans hneg_le_inf)).ne'
  have hbot := (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hinf_ne_bot) liminf_le_limsup).ne'
  have heq : liminf (fun n ↦ (birkhoffRatio T f₀ g₀ n x : EReal)) atTop =
      limsup (fun n ↦ (birkhoffRatio T f₀ g₀ n x : EReal)) atTop := by
    refine le_antisymm liminf_le_limsup ?_; by_contra hlt; push Not at hlt
    obtain ⟨p, q, hpq, hp_lt, hq_lt⟩ := exists_two_rats_between_ereal hlt
    exact h_no_osc p q hpq ⟨hp_lt, hq_lt⟩
  have ht := tendsto_of_liminf_eq_limsup heq rfl
  rwa [← EReal.coe_toReal htop hbot, EReal.tendsto_coe] at ht

end Definitions

section MeasurabilityAndHalmos
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_birkhoffSum {T : Ω → Ω} {g : Ω → ℝ} (hT : Measurable T)
    (hg : Measurable g) (n : ℕ) : Measurable (birkhoffSum T g n) := by
  induction n with
  | zero => rw [birkhoffSum_zero]; exact measurable_zero
  | succ n ih => rw [birkhoffSum_succ]; exact ih.add (hg.comp (hT.iterate n))

private lemma exists_nonneg_measurable_mod {μ : Measure Ω} {g : Ω → ℝ}
    (hg : AEMeasurable g μ) (hg0 : 0 ≤ᵐ[μ] g) :
    ∃ (g₁ : Ω → ℝ) (Z₀ : Set Ω), Measurable g₁ ∧ (∀ x, 0 ≤ g₁ x) ∧ g =ᵐ[μ] g₁ ∧
      MeasurableSet Z₀ ∧ μ Z₀ = 0 ∧ ∀ y ∉ Z₀, g y = g₁ y := by
  let g₁ : Ω → ℝ := fun x ↦ max (hg.mk g x) 0
  have hg_ae : g =ᵐ[μ] g₁ := by
    filter_upwards [hg.ae_eq_mk, hg0] with x hx hx0
    change g x = max (hg.mk g x) 0; change 0 ≤ g x at hx0; rw [← hx, max_eq_left hx0]
  obtain ⟨Z₀, hZ₀_sub, hZ₀_meas, hZ₀_null⟩ :=
    exists_measurable_superset_of_null (s := {x | g x ≠ g₁ x}) hg_ae
  exact ⟨g₁, Z₀, hg.measurable_mk.max measurable_const, fun _ ↦ le_max_right _ _, hg_ae,
    hZ₀_meas, hZ₀_null, fun y hy ↦ by by_contra hne; exact hy (hZ₀_sub hne)⟩

/-- Ambient measurability of `birkhoffRatio T f g n` for measurable $T$, $f$, and $g$. -/
theorem measurable_birkhoffRatio {T : Ω → Ω} {f g : Ω → ℝ}
    (hT : Measurable T) (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffRatio T f g n) :=
  (measurable_birkhoffSum hT hf n).div (measurable_birkhoffSum hT hg n)

/-- Ambient measurability of `birkhoffDivergenceLocus T g` for measurable $T$ and $g$. -/
theorem measurableSet_birkhoffDivergenceLocus {T : Ω → Ω} {g : Ω → ℝ}
    (hT : Measurable T) (hg : Measurable g) : MeasurableSet (birkhoffDivergenceLocus T g) := by
  have heq : birkhoffDivergenceLocus T g =
      ⋂ M : ℕ, ⋃ N : ℕ, ⋂ n : {n : ℕ // N ≤ n}, {x : Ω | (M : ℝ) ≤ birkhoffSum T g n.1 x} := by
    ext x; simp only [mem_birkhoffDivergenceLocus_iff, tendsto_atTop_atTop, mem_iInter, mem_iUnion,
      Set.mem_ofPred_eq, Subtype.forall]
    exact ⟨fun hx M ↦ hx (M : ℝ), fun hx b ↦
      let ⟨M, hM⟩ := exists_nat_ge b; let ⟨N, hN⟩ := hx M; ⟨N, fun n hn ↦ hM.trans (hN n hn)⟩⟩
  rw [heq]; exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun n ↦ measurableSet_Ici.preimage (measurable_birkhoffSum hT hg n.1)

/-- Invariant $\sigma$-algebra measurability of `birkhoffDivergenceLocus T g` for measurable $T$
and $g$. -/
theorem measurableSet_invariants_birkhoffDivergenceLocus {T : Ω → Ω} {g : Ω → ℝ}
    (hT : Measurable T) (hg : Measurable g) :
    MeasurableSet[MeasurableSpace.invariants T] (birkhoffDivergenceLocus T g) :=
  ⟨measurableSet_birkhoffDivergenceLocus hT hg, preimage_birkhoffDivergenceLocus T g⟩

/-- Invariant $\sigma$-algebra measurability of `orbitLimsupSet T Z₀` for measurable $T$ and
measurable $Z_0$. -/
theorem measurableSet_invariants_orbitLimsupSet {T : Ω → Ω} {Z₀ : Set Ω}
    (hT : Measurable T) (hZ₀ : MeasurableSet Z₀) :
    MeasurableSet[MeasurableSpace.invariants T] (orbitLimsupSet T Z₀) :=
  ⟨MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦ hZ₀.preimage (hT.iterate k.1),
    preimage_orbitLimsupSet T Z₀⟩

/-- Under a quasi-measure-preserving self-map $T$, `orbitLimsupSet T Z₀` is $\mu$-null whenever
$\mu(Z_0) = 0$. -/
theorem measure_orbitLimsupSet_eq_zero {μ : Measure Ω} {T : Ω → Ω} {Z₀ : Set Ω}
    (hT : QuasiMeasurePreserving T μ μ) (hZ₀ : μ Z₀ = 0) : μ (orbitLimsupSet T Z₀) = 0 :=
  measure_mono_null (iInter_subset (fun N : ℕ ↦ ⋃ k : {k : ℕ // N ≤ k}, T^[k.1] ⁻¹' Z₀) 0)
    (measure_iUnion_null fun k ↦ (hT.iterate k.1).preimage_null hZ₀)

/-- Every `AEMeasurable` nonnegative observable $g$ admits an invariant-measurable subset
$D' \subseteq D_\infty(T, g)$ with $\mu(D_\infty(T, g) \setminus D') = 0$. -/
theorem exists_invariants_subset_birkhoffDivergenceLocus {μ : Measure Ω} {T : Ω → Ω}
    (hT : QuasiMeasurePreserving T μ μ) (hTm : Measurable T) {g : Ω → ℝ}
    (hg : AEMeasurable g μ) (hg0 : 0 ≤ᵐ[μ] g) :
    ∃ D' : Set Ω, MeasurableSet[MeasurableSpace.invariants T] D' ∧
      D' ⊆ birkhoffDivergenceLocus T g ∧ μ (birkhoffDivergenceLocus T g \ D') = 0 := by
  obtain ⟨g₁, Z₀, hg₁_meas, _, _, hZ₀_meas, hZ₀_null, hg_eq⟩ := exists_nonneg_measurable_mod hg hg0
  refine ⟨birkhoffDivergenceLocus T g₁ \ orbitLimsupSet T Z₀,
    (measurableSet_invariants_birkhoffDivergenceLocus hTm hg₁_meas).diff
      (measurableSet_invariants_orbitLimsupSet hTm hZ₀_meas),
    fun _ ⟨hx1, hx2⟩ ↦
      (mem_birkhoffDivergenceLocus_congr_of_notMem_orbitLimsupSet hg_eq hx2).mpr hx1,
    measure_mono_null (fun x ⟨hxD, hxD'⟩ ↦ by
      by_contra hxZ; exact hxD'
        ⟨(mem_birkhoffDivergenceLocus_congr_of_notMem_orbitLimsupSet hg_eq hxZ).mp hxD, hxZ⟩)
      (measure_orbitLimsupSet_eq_zero hT hZ₀_null)⟩

private lemma halmos_conservative_nonneg {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (hcons : Conservative T μ)
    {g : Ω → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) :
    μ ({x : Ω | 0 < g x} \ birkhoffDivergenceLocus T g) = 0 := by
  let B : ℕ → ℕ → Set Ω := fun k M ↦
    {x : Ω | 1 / ((k : ℝ) + 1) ≤ g x} ∩ ⋂ n : ℕ, {x : Ω | birkhoffSum T g n x ≤ (M : ℝ) + 1}
  have hB_meas : ∀ k M, MeasurableSet (B k M) := fun k M ↦
    (measurableSet_Ici.preimage hg).inter (MeasurableSet.iInter fun n ↦
      measurableSet_Iic.preimage (measurable_birkhoffSum hT.measurable hg n))
  have hB_null : ∀ k M, μ (B k M) = 0 := fun k M ↦ by
    set W₀ : Set Ω := B k M ∩ ⋂ j : {j : ℕ // 1 ≤ j}, (T^[j.1] ⁻¹' B k M)ᶜ
    have hW₀_meas : MeasurableSet W₀ := (hB_meas k M).inter (MeasurableSet.iInter fun j ↦
      ((hB_meas k M).preimage (hT.measurable.iterate j.1)).compl)
    have hW₀_null : μ W₀ = 0 := by
      by_contra hne; obtain ⟨x, hxW, m, hm0, hmx⟩ := hcons.exists_mem_iterate_mem' hW₀_meas hne
      exact mem_iInter.mp hxW.2 ⟨m, Nat.one_le_iff_ne_zero.mpr hm0⟩ hmx.1
    refine measure_mono_null (fun x hxB ↦ ?_)
      (measure_iUnion_null fun j ↦ (hT.iterate j).quasiMeasurePreserving.preimage_null hW₀_null)
    have hfin : {j : ℕ | T^[j] x ∈ B k M}.Finite := by
      by_contra hinf; change {j : ℕ | T^[j] x ∈ B k M}.Infinite at hinf
      obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq ((k + 1) * (M + 1) + 1)
      have hge := sum_ge_of_visits hg0 (c := 1 / ((k : ℝ) + 1)) (fun j hj ↦ (hS_sub hj).1)
        (N := S.sup id + 1) (fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
      have hle : birkhoffSum T g (S.sup id + 1) x ≤ (M : ℝ) + 1 := mem_iInter.mp hxB.2 _
      rw [hS_card] at hge
      have hgt : (M : ℝ) + 1 < (((k + 1) * (M + 1) + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) := by
        rw [one_div, lt_mul_inv_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; push_cast; linarith
      linarith
    have hne : {j : ℕ | T^[j] x ∈ B k M}.Nonempty := ⟨0, hxB⟩
    let j_star : ℕ := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)
    refine mem_iUnion.mpr ⟨j_star,
      hfin.mem_toFinset.mp (Finset.max'_mem hfin.toFinset (hfin.toFinset_nonempty.mpr hne)),
      mem_iInter.mpr fun ⟨m, hm1⟩ hmem ↦ ?_⟩
    rw [mem_preimage, ← Function.iterate_add_apply] at hmem
    have := Finset.le_max' hfin.toFinset (m + j_star) (hfin.mem_toFinset.mpr hmem); omega
  refine measure_mono_null (fun x ⟨hgx, hndiv⟩ ↦ ?_)
    (measure_iUnion_null fun k ↦ measure_iUnion_null fun M ↦ hB_null k M)
  change 0 < g x at hgx; rw [mem_birkhoffDivergenceLocus_iff_forall_exists_lt hg0] at hndiv
  push Not at hndiv; obtain ⟨M₀, hM₀⟩ := hndiv
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgx; obtain ⟨M, hM⟩ := exists_nat_ge M₀
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨M, hk.le, mem_iInter.mpr fun n ↦ by
    change birkhoffSum T g n x ≤ (M : ℝ) + 1; linarith [hM₀ n]⟩⟩

/-- **Halmos's Conservative Divergence Theorem** (`AEMeasurable` version): if
$T : \Omega \to \Omega$ is measure-preserving and conservative on an arbitrary measure space
$(\Omega, \mathcal{F}, \mu)$ and $g : \Omega \to \mathbb{R}$ is $\mu$-almost-everywhere measurable
with $g \ge 0$ $\mu$-almost everywhere, then
$\mu(\{x \mid g(x) > 0\} \setminus D_\infty(T, g)) = 0$. -/
theorem Conservative.measure_pos_diff_birkhoffDivergenceLocus_eq_zero_of_aemeasurable
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ) (hcons : Conservative T μ)
    {g : Ω → ℝ} (hg : AEMeasurable g μ) (hg_nonneg : 0 ≤ᵐ[μ] g) :
    μ ({x : Ω | 0 < g x} \ birkhoffDivergenceLocus T g) = 0 := by
  obtain ⟨g₁, Z₀, hg₁_meas, hg₁_0, _, _, hZ₀_null, hg_eq⟩ :=
    exists_nonneg_measurable_mod hg hg_nonneg
  refine measure_mono_null (t := (({x | 0 < g₁ x} \ birkhoffDivergenceLocus T g₁) ∪ Z₀) ∪
      orbitLimsupSet T Z₀) (fun x ⟨hgx, hndiv⟩ ↦ ?_)
    (measure_union_null (measure_union_null
      (halmos_conservative_nonneg hT hcons hg₁_meas hg₁_0) hZ₀_null)
      (measure_orbitLimsupSet_eq_zero hT.quasiMeasurePreserving hZ₀_null))
  by_cases hx_lim : x ∈ orbitLimsupSet T Z₀
  · exact Or.inr hx_lim
  · by_cases hxZ₀ : x ∈ Z₀
    · exact Or.inl (Or.inr hxZ₀)
    · exact Or.inl (Or.inl ⟨by change 0 < g₁ x; rw [← hg_eq x hxZ₀]; exact hgx,
        mt (mem_birkhoffDivergenceLocus_congr_of_notMem_orbitLimsupSet hg_eq hx_lim).mpr hndiv⟩)

/-- **Halmos's Conservative Divergence Theorem**: if $T : \Omega \to \Omega$ is measure-preserving
and conservative on an arbitrary measure space $(\Omega, \mathcal{F}, \mu)$ and
$g : \Omega \to \mathbb{R}$ is measurable with $g \ge 0$ $\mu$-almost everywhere, then
$\mu(\{x \mid g(x) > 0\} \setminus D_\infty(T, g)) = 0$. -/
theorem Conservative.measure_pos_diff_birkhoffDivergenceLocus_eq_zero {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (hcons : Conservative T μ) {g : Ω → ℝ} (hg : Measurable g)
    (hg_nonneg : 0 ≤ᵐ[μ] g) : μ ({x : Ω | 0 < g x} \ birkhoffDivergenceLocus T g) = 0 :=
  hcons.measure_pos_diff_birkhoffDivergenceLocus_eq_zero_of_aemeasurable hT hg.aemeasurable
    hg_nonneg

/-- If $T$ is ergodic and conservative on an arbitrary measure space $(\Omega, \mathcal{F}, \mu)$
and $g : \Omega \to \mathbb{R}$ is $\mu$-almost-everywhere measurable with $g \ge 0$ $\mu$-almost
everywhere and $\mu(\{x \mid g(x) > 0\}) > 0$, then $\mu(\Omega \setminus D_\infty(T, g)) = 0$. -/
theorem Conservative.measure_univ_diff_birkhoffDivergenceLocus_eq_zero {μ : Measure Ω} {T : Ω → Ω}
    (herg : Ergodic T μ) (hcons : Conservative T μ) {g : Ω → ℝ} (hg : AEMeasurable g μ)
    (hg_nonneg : 0 ≤ᵐ[μ] g) (hpos : 0 < μ {x : Ω | 0 < g x}) :
    μ (Set.univ \ birkhoffDivergenceLocus T g) = 0 := by
  obtain ⟨D', hD'_inv, hD'_sub, hD'_diff⟩ := exists_invariants_subset_birkhoffDivergenceLocus
    herg.quasiMeasurePreserving herg.measurable hg hg_nonneg
  have hD'_pos : μ D' ≠ 0 := fun h0 ↦ hpos.ne' <| measure_mono_null (fun x hx ↦ by
      by_cases hxD : x ∈ birkhoffDivergenceLocus T g
      · by_cases hxD' : x ∈ D'
        · exact Or.inr (Or.inr hxD')
        · exact Or.inr (Or.inl ⟨hxD, hxD'⟩)
      · exact Or.inl ⟨hx, hxD⟩)
    (measure_union_null (hcons.measure_pos_diff_birkhoffDivergenceLocus_eq_zero_of_aemeasurable
      herg.toMeasurePreserving hg hg_nonneg) (measure_union_null hD'_diff h0))
  have hD'_compl := (herg.measure_self_or_compl_eq_zero hD'_inv.1.nullMeasurableSet
    (Eventually.of_forall fun _ ↦ by simp [hD'_inv.2])).resolve_left hD'_pos
  exact measure_mono_null (t := D'ᶜ) (fun _ ⟨_, hx⟩ hxD' ↦ hx (hD'_sub hxD')) hD'_compl

/-- Almost-everywhere membership form of
`MeasureTheory.Conservative.measure_univ_diff_birkhoffDivergenceLocus_eq_zero`. -/
theorem Conservative.ae_mem_birkhoffDivergenceLocus {μ : Measure Ω} {T : Ω → Ω}
    (herg : Ergodic T μ) (hcons : Conservative T μ) {g : Ω → ℝ} (hg : AEMeasurable g μ)
    (hg_nonneg : 0 ≤ᵐ[μ] g) (hpos : 0 < μ {x : Ω | 0 < g x}) :
    ∀ᵐ x ∂μ, x ∈ birkhoffDivergenceLocus T g := by
  have h := hcons.measure_univ_diff_birkhoffDivergenceLocus_eq_zero herg hg hg_nonneg hpos
  rw [← compl_eq_univ_sdiff, measure_eq_zero_iff_ae_notMem] at h
  exact h.mono fun _ hx ↦ not_notMem.mp hx

/-- If $T$ is ergodic and conservative on an arbitrary measure space $(\Omega, \mathcal{F}, \mu)$
and $g \in L^1(\mu; \mathbb{R})$ satisfies $g \ge 0$ $\mu$-almost everywhere and
$\int_\Omega g\,\mathrm{d}\mu > 0$, then $\mu(\Omega \setminus D_\infty(T, g)) = 0$. -/
theorem Conservative.measure_univ_diff_birkhoffDivergenceLocus_eq_zero_of_integral_pos
    {μ : Measure Ω} {T : Ω → Ω} (herg : Ergodic T μ) (hcons : Conservative T μ) {g : Ω → ℝ}
    (hg : Integrable g μ) (hg_nonneg : 0 ≤ᵐ[μ] g) (hg_pos : 0 < ∫ x, g x ∂μ) :
    μ (Set.univ \ birkhoffDivergenceLocus T g) = 0 :=
  hcons.measure_univ_diff_birkhoffDivergenceLocus_eq_zero herg
    hg.aestronglyMeasurable.aemeasurable hg_nonneg
    (((integral_pos_iff_support_of_nonneg_ae hg_nonneg hg).mp hg_pos).trans_le <|
      measure_mono_ae <| hg_nonneg.mono fun _ hx0 hne ↦ lt_of_le_of_ne hx0 (Ne.symm hne))

/-- Almost-everywhere membership form of
`MeasureTheory.Conservative.measure_univ_diff_birkhoffDivergenceLocus_eq_zero_of_integral_pos`. -/
theorem Conservative.ae_mem_birkhoffDivergenceLocus_of_integral_pos {μ : Measure Ω} {T : Ω → Ω}
    (herg : Ergodic T μ) (hcons : Conservative T μ) {g : Ω → ℝ} (hg : Integrable g μ)
    (hg_nonneg : 0 ≤ᵐ[μ] g) (hg_pos : 0 < ∫ x, g x ∂μ) :
    ∀ᵐ x ∂μ, x ∈ birkhoffDivergenceLocus T g := by
  have h := hcons.measure_univ_diff_birkhoffDivergenceLocus_eq_zero_of_integral_pos herg hg
    hg_nonneg hg_pos
  rw [← compl_eq_univ_sdiff, measure_eq_zero_iff_ae_notMem] at h
  exact h.mono fun _ hx ↦ not_notMem.mp hx

end MeasurabilityAndHalmos
end MeasureTheory
