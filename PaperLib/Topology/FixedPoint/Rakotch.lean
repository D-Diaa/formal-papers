module

public import PaperLib.Topology.FixedPoint.Geraghty
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.UnitInterval

/-!
# Rakotch Contractions, Monotone Gauge Envelopes, and Separating Witnesses

This module develops Rakotch's (1962) nonlinear contractions governed by real gauges
$\psi : \mathbb{R} \to \mathbb{R}$ with nonincreasing secant slopes $\psi(t) / t < 1$ on
$(0, \infty)$, including supremum slopes $\sigma(\psi) = \sup_{t > 0} \psi(t) / t$, vertical
scaling and the equivalence with the two-case scaling criterion, finite pointwise maxima of Rakotch
gauges, regularization via the monotone envelope $\widehat{\psi}(t) = \sup_{u \in (0, t]} \psi(u)$
into Matkowski–Rus comparison functions, bridges to Banach, Matkowski, and Geraghty contractions,
Rakotch's fixed-point theorem on nonempty complete metric spaces, and concrete non-Banach and
non-monotone separating witnesses.

## Main declarations

- `FixedPoint.IsPsiContraction`, `FixedPoint.IsRakotchGauge`, `FixedPoint.rakotchSupSlope`,
  `FixedPoint.rakotchScale_cond_iff`, `FixedPoint.supRakotchGauge`: $\psi$-contractions, Rakotch
  gauges, supremum slopes, vertical scaling equivalence, and closure under finite pointwise maxima.
- `FixedPoint.rakotchEnvelope`, `FixedPoint.monotone_rakotchEnvelope`,
  `FixedPoint.isRakotchGauge_rakotchEnvelope`, `FixedPoint.rakotchSupSlope_rakotchEnvelope`,
  `FixedPoint.isComparisonFunction_rakotchEnvelope`, `FixedPoint.isGeraghtyFunction_div`: monotone
  envelope regularization and bridges to Matkowski–Rus comparison functions and Geraghty's class
  $\mathcal{P}$.
- `FixedPoint.IsRakotchContractionWith`, `FixedPoint.IsRakotchContraction`,
  `ContractingWith.isRakotchContraction`,
  `FixedPoint.IsRakotchContractionWith.existsUnique_fixedPt`,
  `FixedPoint.IsRakotchContractionWith.fixedPoint`,
  `FixedPoint.IsRakotchContraction.existsUnique_fixedPt`,
  `FixedPoint.IsRakotchContraction.fixedPoint`, `FixedPoint.IsRakotchContraction.tendsto_iterate`:
  Rakotch contractions, hierarchy bridges, and Rakotch's fixed-point theorem.
- `FixedPoint.isRakotchGauge_div_one_add`, `FixedPoint.invOneAddIccMap`,
  `FixedPoint.fixedPoint_invOneAddIccMap`,
  `FixedPoint.not_exists_banach_contraction_invOneAddIccMap`, `FixedPoint.clampedInvOneAdd`,
  `FixedPoint.isRakotchGauge_div_one_add_sq`, `FixedPoint.not_monotoneOn_div_one_add_sq`: rational
  non-Banach contraction witnesses on $[0, 1]$ and $\mathbb{R}$, tail Lipschitz bounds, and
  non-monotone gauge witness.
-/

@[expose] public section

namespace FixedPoint

section PsiContractionAndRakotchGauge

open Set Filter

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *$\psi$-contraction* if
$\psi([0, \infty)) \subseteq [0, \infty)$ and $d(Tx, Ty) \le \psi(d(x, y))$ for all
$x, y \in X$. -/
def IsPsiContraction {X : Type*} [PseudoMetricSpace X] (ψ : ℝ → ℝ) (T : X → X) : Prop :=
  MapsTo ψ (Ici 0) (Ici 0) ∧ ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y)

/-- Unfolding identity for `IsPsiContraction ψ T`. -/
lemma isPsiContraction_def {X : Type*} [PseudoMetricSpace X] (ψ : ℝ → ℝ) (T : X → X) :
    IsPsiContraction ψ T =
      (MapsTo ψ (Ici 0) (Ici 0) ∧ ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y)) := rfl

/-- Unfolding characterization of `IsPsiContraction ψ T`. -/
@[simp, grind =]
lemma isPsiContraction_iff {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ} {T : X → X} :
    IsPsiContraction ψ T ↔
      MapsTo ψ (Ici 0) (Ici 0) ∧ ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) := Iff.rfl

/-- The control function $\psi$ of a $\psi$-contraction maps $[0, \infty)$ into $[0, \infty)$. -/
lemma IsPsiContraction.mapsTo {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ} {T : X → X}
    (h : IsPsiContraction ψ T) : MapsTo ψ (Ici 0) (Ici 0) := h.1

/-- Distance contraction bound $d(Tx, Ty) \le \psi(d(x, y))$ for a $\psi$-contraction. -/
lemma IsPsiContraction.dist_le {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ} {T : X → X}
    (h : IsPsiContraction ψ T) (x y : X) : dist (T x) (T y) ≤ ψ (dist x y) := h.2 x y

/-- Symmetrized distance bound $d(Tx, Ty) \le \psi(d(y, x))$ for a $\psi$-contraction. -/
lemma IsPsiContraction.dist_le_symm {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ} {T : X → X}
    (h : IsPsiContraction ψ T) (x y : X) : dist (T x) (T y) ≤ ψ (dist y x) :=
  dist_comm (T x) (T y) ▸ h.2 y x

/-- A function $\psi : \mathbb{R} \to \mathbb{R}$ is a *Rakotch gauge* if it maps $[0, \infty)$
into $[0, \infty)$, satisfies $\psi(s) / s < 1$ for every $s > 0$, and has nonincreasing secant
slope $s \mapsto \psi(s) / s$ on $(0, \infty)$. -/
def IsRakotchGauge (ψ : ℝ → ℝ) : Prop :=
  MapsTo ψ (Ici 0) (Ici 0) ∧ (∀ s > 0, ψ s / s < 1) ∧
    ∀ ⦃s t : ℝ⦄, 0 < s → s < t → ψ t / t ≤ ψ s / s

/-- Unfolding identity for `IsRakotchGauge ψ`. -/
lemma isRakotchGauge_def (ψ : ℝ → ℝ) :
    IsRakotchGauge ψ = (MapsTo ψ (Ici 0) (Ici 0) ∧ (∀ s > 0, ψ s / s < 1) ∧
      ∀ ⦃s t : ℝ⦄, 0 < s → s < t → ψ t / t ≤ ψ s / s) := rfl

/-- Unfolding characterization of `IsRakotchGauge ψ`. -/
@[simp, grind =]
lemma isRakotchGauge_iff {ψ : ℝ → ℝ} :
    IsRakotchGauge ψ ↔ MapsTo ψ (Ici 0) (Ici 0) ∧ (∀ s > 0, ψ s / s < 1) ∧
      ∀ ⦃s t : ℝ⦄, 0 < s → s < t → ψ t / t ≤ ψ s / s := Iff.rfl

section RakotchGaugeBasic

variable {ψ : ℝ → ℝ}

/-- Every Rakotch gauge maps $[0, \infty)$ into $[0, \infty)$. -/
lemma IsRakotchGauge.mapsTo (hψ : IsRakotchGauge ψ) : MapsTo ψ (Ici 0) (Ici 0) := hψ.1

/-- Every Rakotch gauge is nonnegative on $[0, \infty)$. -/
lemma IsRakotchGauge.apply_nonneg (hψ : IsRakotchGauge ψ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ψ s :=
  hψ.1 hs

/-- The secant slope $\psi(s) / s$ of a Rakotch gauge is nonnegative for every $s > 0$. -/
lemma IsRakotchGauge.div_nonneg (hψ : IsRakotchGauge ψ) {s : ℝ} (hs : 0 < s) : 0 ≤ ψ s / s := by
  have h1 : 0 ≤ ψ s := hψ.apply_nonneg hs.le
  positivity

/-- The secant slope $\psi(s) / s$ of a Rakotch gauge is strictly less than $1$ for $s > 0$. -/
lemma IsRakotchGauge.div_lt_one (hψ : IsRakotchGauge ψ) {s : ℝ} (hs : 0 < s) : ψ s / s < 1 :=
  hψ.2.1 s hs

/-- Every Rakotch gauge satisfies $\psi(s) < s$ for all $s > 0$. -/
theorem IsRakotchGauge.apply_lt_self (hψ : IsRakotchGauge ψ) {s : ℝ} (hs : 0 < s) : ψ s < s := by
  simpa using (div_lt_iff₀ hs).mp (hψ.div_lt_one hs)

/-- Nonincreasing secant slope of a Rakotch gauge on $(0, \infty)$: $0 < s \le t$ implies
$\psi(t) / t \le \psi(s) / s$. -/
theorem IsRakotchGauge.div_le_div (hψ : IsRakotchGauge ψ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ψ t / t ≤ ψ s / s :=
  hst.eq_or_lt.elim (fun h ↦ by rw [h]) (hψ.2.2 hs)

/-- Congruence of `IsRakotchGauge` under pointwise agreement on $[0, \infty)$. -/
theorem IsRakotchGauge.congr {ψ₁ ψ₂ : ℝ → ℝ} (hψ : IsRakotchGauge ψ₁)
    (heq : EqOn ψ₁ ψ₂ (Ici 0)) : IsRakotchGauge ψ₂ :=
  ⟨hψ.1.congr heq, fun s hs ↦ heq hs.le ▸ hψ.2.1 s hs, fun _ _ hs hst ↦ by
    rw [← heq hs.le, ← heq (hs.trans hst).le]
    exact hψ.2.2 hs hst⟩

/-- Two real functions agreeing on $[0, \infty)$ satisfy `IsRakotchGauge` simultaneously. -/
theorem isRakotchGauge_congr {ψ₁ ψ₂ : ℝ → ℝ} (heq : EqOn ψ₁ ψ₂ (Ici 0)) :
    IsRakotchGauge ψ₁ ↔ IsRakotchGauge ψ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Supremum secant slope $\sigma(\psi) = \sup_{t > 0} \psi(t) / t$ of $\psi : \mathbb{R} \to
\mathbb{R}$ on $(0, \infty)$. -/
noncomputable def rakotchSupSlope (ψ : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ ψ t / t) '' Ioi 0)

/-- Unfolding identity for `rakotchSupSlope ψ`. -/
lemma rakotchSupSlope_def (ψ : ℝ → ℝ) :
    rakotchSupSlope ψ = sSup ((fun t ↦ ψ t / t) '' Ioi 0) := rfl

/-- For a Rakotch gauge $\psi$, the slope image $\{ \psi(t) / t : t > 0 \}$ is bounded above by
$1$. -/
theorem bddAbove_div_image (hψ : IsRakotchGauge ψ) :
    BddAbove ((fun t ↦ ψ t / t) '' Ioi 0) :=
  ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hψ.div_lt_one ht).le⟩

/-- Every positive secant slope $\psi(t) / t$ ($t > 0$) of a Rakotch gauge is bounded above by
`rakotchSupSlope ψ`. -/
theorem div_le_rakotchSupSlope (hψ : IsRakotchGauge ψ) {t : ℝ} (ht : 0 < t) :
    ψ t / t ≤ rakotchSupSlope ψ :=
  le_csSup (bddAbove_div_image hψ) ⟨t, ht, rfl⟩

/-- The supremum slope `rakotchSupSlope ψ` of a Rakotch gauge is nonnegative. -/
theorem rakotchSupSlope_nonneg (hψ : IsRakotchGauge ψ) : 0 ≤ rakotchSupSlope ψ :=
  (hψ.div_nonneg zero_lt_one).trans (div_le_rakotchSupSlope hψ zero_lt_one)

/-- The supremum slope `rakotchSupSlope ψ` of a Rakotch gauge satisfies $\sigma(\psi) \le 1$. -/
theorem rakotchSupSlope_le_one (hψ : IsRakotchGauge ψ) : rakotchSupSlope ψ ≤ 1 := by
  refine csSup_le ⟨ψ 1 / 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (hψ.div_lt_one ht).le

/-- Vertical scaling closure for Rakotch gauges: if $\delta \ge 0$ and
$\delta \, \sigma(\psi) < 1$, then $t \mapsto \delta \, \psi(t)$ is a Rakotch gauge. -/
theorem IsRakotchGauge.const_mul (hψ : IsRakotchGauge ψ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hscale : δ * rakotchSupSlope ψ < 1) : IsRakotchGauge (fun t ↦ δ * ψ t) := by
  refine ⟨fun t ht ↦ mul_nonneg hδ (hψ.apply_nonneg ht), fun s hs ↦ ?_, fun s t hs hst ↦ ?_⟩
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (div_le_rakotchSupSlope hψ hs) hδ).trans_lt hscale
  · rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hψ.2.2 hs hst) hδ

/-- Exact equivalence between the two-case vertical scaling criterion ($\sigma(\psi) < 1$ with an
intermediate $\beta \in (\sigma(\psi), 1)$ satisfying $\delta < 1 / \beta$, or $\sigma(\psi) = 1$
with $\delta < 1$) and the single inequality $\delta \, \sigma(\psi) < 1$ for $\delta \ge 0$. -/
theorem rakotchScale_cond_iff (hψ : IsRakotchGauge ψ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((rakotchSupSlope ψ < 1 ∧ ∃ β : ℝ, rakotchSupSlope ψ < β ∧ β < 1 ∧ δ < 1 / β) ∨
      (rakotchSupSlope ψ = 1 ∧ δ < 1)) ↔ δ * rakotchSupSlope ψ < 1 := by
  have hα0 : 0 ≤ rakotchSupSlope ψ := rakotchSupSlope_nonneg hψ
  have hα1 : rakotchSupSlope ψ ≤ 1 := rakotchSupSlope_le_one hψ
  constructor
  · rintro (⟨_, β, hαβ, _, hδβ⟩ | ⟨hα_eq, hδ1⟩)
    · have hβ0 : 0 < β := lt_of_le_of_lt hα0 hαβ
      have hδβ_mul : δ * β < 1 := (lt_div_iff₀ hβ0).mp hδβ
      exact (mul_le_mul_of_nonneg_left hαβ.le hδ).trans_lt hδβ_mul
    · simpa [hα_eq] using hδ1
  · intro hlt
    rcases eq_or_lt_of_le hα1 with hα_eq | hα_lt
    · exact Or.inr ⟨hα_eq, by simpa [hα_eq] using hlt⟩
    · refine Or.inl ⟨hα_lt, ?_⟩
      rcases eq_or_lt_of_le hδ with rfl | hδ_pos
      · refine ⟨(rakotchSupSlope ψ + 1) / 2, by linarith, by linarith, ?_⟩
        have hpos : 0 < (rakotchSupSlope ψ + 1) / 2 := by linarith
        positivity
      · have hα_inv : rakotchSupSlope ψ < 1 / δ := by
          rwa [lt_div_iff₀ hδ_pos, mul_comm]
        let M : ℝ := min 1 (1 / δ)
        have hαM : rakotchSupSlope ψ < M := lt_min hα_lt hα_inv
        let β : ℝ := (rakotchSupSlope ψ + M) / 2
        have hβ_def : β = (rakotchSupSlope ψ + M) / 2 := rfl
        have hβ0 : 0 < β := by linarith
        have hβM : β < M := by linarith
        refine ⟨β, by linarith, hβM.trans_le (min_le_left _ _), ?_⟩
        rw [lt_div_iff₀ hβ0]
        have hβ_inv : β < 1 / δ := hβM.trans_le (min_le_right _ _)
        rwa [lt_div_iff₀ hδ_pos, mul_comm] at hβ_inv

end RakotchGaugeBasic

section FiniteSupRakotchGauge

/-- Pointwise maximum $\Psi(t) = \max_{i \in \iota} \psi_i(t)$ of a nonempty finite family of
gauge functions $\psi : \iota \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def supRakotchGauge {ι : Type*} [Finite ι] [Nonempty ι]
    (ψ : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  let _inst : Fintype ι := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ i t

/-- Unfolding identity for `supRakotchGauge ψ`. -/
lemma supRakotchGauge_def {ι : Type*} [Finite ι] [Nonempty ι] (ψ : ι → ℝ → ℝ) :
    supRakotchGauge ψ = fun t ↦
      let _inst : Fintype ι := Fintype.ofFinite ι
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ i t := rfl

/-- Evaluation formula for `supRakotchGauge ψ t`. -/
lemma supRakotchGauge_apply {ι : Type*} [Finite ι] [Nonempty ι] (ψ : ι → ℝ → ℝ) (t : ℝ) :
    supRakotchGauge ψ t =
      (let _inst : Fintype ι := Fintype.ofFinite ι
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ i t) := rfl

/-- Every member $\psi_i(t)$ is bounded above by `supRakotchGauge ψ t`. -/
theorem le_supRakotchGauge {ι : Type*} [Finite ι] [Nonempty ι] (ψ : ι → ℝ → ℝ) (i : ι) (t : ℝ) :
    ψ i t ≤ supRakotchGauge ψ t := by
  let _inst : Fintype ι := Fintype.ofFinite ι
  exact Finset.le_sup' (fun j ↦ ψ j t) (Finset.mem_univ i)

private lemma supRakotchGauge_le_iff {ι : Type*} [Finite ι] [Nonempty ι] {ψ : ι → ℝ → ℝ}
    {t c : ℝ} : supRakotchGauge ψ t ≤ c ↔ ∀ i, ψ i t ≤ c := by
  let _inst : Fintype ι := Fintype.ofFinite ι
  simp [supRakotchGauge_apply]

private lemma exists_eq_supRakotchGauge {ι : Type*} [Finite ι] [Nonempty ι]
    (ψ : ι → ℝ → ℝ) (t : ℝ) : ∃ i, supRakotchGauge ψ t = ψ i t := by
  let _inst : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ψ j t)
  exact ⟨i, hi⟩

/-- If each $\psi_i$ is nondecreasing on $[0, \infty)$, then `supRakotchGauge ψ` is nondecreasing
on $[0, \infty)$. -/
theorem monotoneOn_supRakotchGauge {ι : Type*} [Finite ι] [Nonempty ι] {ψ : ι → ℝ → ℝ}
    (hmono : ∀ i, MonotoneOn (ψ i) (Ici 0)) : MonotoneOn (supRakotchGauge ψ) (Ici 0) := by
  intro x hx y hy hxy
  rw [supRakotchGauge_le_iff]
  exact fun i ↦ (hmono i hx hy hxy).trans (le_supRakotchGauge ψ i y)

/-- Pointwise finite maximum of Rakotch gauges is a Rakotch gauge. -/
theorem isRakotchGauge_supRakotchGauge {ι : Type*} [Finite ι] [Nonempty ι] {ψ : ι → ℝ → ℝ}
    (hψ : ∀ i, IsRakotchGauge (ψ i)) : IsRakotchGauge (supRakotchGauge ψ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun t ht ↦ ((hψ i₀).apply_nonneg ht).trans (le_supRakotchGauge ψ i₀ t),
    fun s hs ↦ ?_, fun s t hs hst ↦ ?_⟩
  · obtain ⟨i, hi⟩ := exists_eq_supRakotchGauge ψ s
    rw [hi]
    exact (hψ i).div_lt_one hs
  · obtain ⟨i, hi⟩ := exists_eq_supRakotchGauge ψ t
    rw [hi]
    exact ((hψ i).2.2 hs hst).trans
      (div_le_div_of_nonneg_right (le_supRakotchGauge ψ i s) hs.le)

end FiniteSupRakotchGauge

end PsiContractionAndRakotchGauge

section RakotchEnvelope

open Set Filter

variable {ψ : ℝ → ℝ}

/-- Every Rakotch gauge that is nondecreasing on $[0, \infty)$ vanishes at $0$. -/
theorem IsRakotchGauge.map_zero_of_monotoneOn (hψ : IsRakotchGauge ψ)
    (hmono : MonotoneOn ψ (Ici 0)) : ψ 0 = 0 := by
  have h0 : 0 ≤ ψ 0 := hψ.apply_nonneg le_rfl
  rcases eq_or_lt_of_le h0 with heq | hpos
  · exact heq.symm
  · exact absurd (hmono le_rfl hpos.le hpos.le) (not_le.mpr (hψ.apply_lt_self hpos))

/-- Every Rakotch gauge that is nondecreasing on $[0, \infty)$ is a Matkowski–Rus comparison
function. -/
theorem IsRakotchGauge.isComparisonFunction_of_monotoneOn (hψ : IsRakotchGauge ψ)
    (hmono : MonotoneOn ψ (Ici 0)) : IsComparisonFunction ψ := by
  rw [isComparisonFunction_iff]
  refine ⟨hψ.mapsTo, hmono, fun t ht ↦ ?_⟩
  have h0 : ψ 0 = 0 := hψ.map_zero_of_monotoneOn hmono
  have hle_self : ∀ s ≥ 0, ψ s ≤ s := fun s hs ↦
    hs.eq_or_lt.elim (fun h ↦ by simp [← h, h0]) fun h ↦ (hψ.apply_lt_self h).le
  let u : ℕ → ℝ := fun n ↦ (ψ^[n]) t
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ (hψ.mapsTo.iterate n) ht.le
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    simpa only [u, Function.iterate_succ_apply'] using hle_self (u n) (hu_nn n)
  have hbdd : BddBelow (range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hu_nn n⟩
  let r : ℝ := ⨅ n, u n
  have htend : Tendsto u atTop (nhds r) := tendsto_atTop_ciInf hu_anti hbdd
  have hr_nn : 0 ≤ r := le_ciInf hu_nn
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · rwa [← hr0] at htend
  · exfalso
    have hu_ge : ∀ n, r ≤ u n := ciInf_le hbdd
    have hstep : ∀ n, u (n + 1) ≤ (ψ r / r) * u n := fun n ↦ by
      have hun_pos : 0 < u n := lt_of_lt_of_le hr_pos (hu_ge n)
      calc u (n + 1) = ψ (u n) := Function.iterate_succ_apply' ψ n t
        _ = (ψ (u n) / u n) * u n := (div_mul_cancel₀ _ hun_pos.ne').symm
        _ ≤ (ψ r / r) * u n :=
            mul_le_mul_of_nonneg_right (hψ.div_le_div hr_pos (hu_ge n)) (hu_nn n)
    have htend_succ : Tendsto (fun n ↦ u (n + 1)) atTop (nhds r) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    have htend_rhs : Tendsto (fun n ↦ (ψ r / r) * u n) atTop (nhds (ψ r)) := by
      simpa [div_mul_cancel₀ _ hr_pos.ne'] using htend.const_mul (ψ r / r)
    exact (not_le.mpr (hψ.apply_lt_self hr_pos))
      (le_of_tendsto_of_tendsto htend_succ htend_rhs (Eventually.of_forall hstep))

/-- Monotone Rakotch envelope $\widehat{\psi}(t) = \sup_{u \in (0, t]} \psi(u)$ for $t > 0$ and
$0$ for $t \le 0$. -/
noncomputable def rakotchEnvelope (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then sSup (ψ '' Ioc 0 t) else 0

/-- Unfolding identity for `rakotchEnvelope ψ`. -/
lemma rakotchEnvelope_def (ψ : ℝ → ℝ) :
    rakotchEnvelope ψ = fun t ↦ if 0 < t then sSup (ψ '' Ioc 0 t) else 0 := rfl

/-- Evaluation formula for `rakotchEnvelope ψ t`. -/
lemma rakotchEnvelope_apply (ψ : ℝ → ℝ) (t : ℝ) :
    rakotchEnvelope ψ t = if 0 < t then sSup (ψ '' Ioc 0 t) else 0 := rfl

/-- On $(0, \infty)$, `rakotchEnvelope ψ t` equals $\sup_{u \in (0, t]} \psi(u)$. -/
lemma rakotchEnvelope_of_pos {t : ℝ} (ht : 0 < t) :
    rakotchEnvelope ψ t = sSup (ψ '' Ioc 0 t) := by
  simp [rakotchEnvelope, ht]

/-- On $(-\infty, 0]$, `rakotchEnvelope ψ t` vanishes. -/
@[simp, grind =]
lemma rakotchEnvelope_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    rakotchEnvelope ψ t = 0 := by
  simp [rakotchEnvelope, not_lt.mpr ht]

/-- `rakotchEnvelope ψ` vanishes at $0$. -/
lemma rakotchEnvelope_zero (ψ : ℝ → ℝ) : rakotchEnvelope ψ 0 = 0 :=
  rakotchEnvelope_of_nonpos le_rfl

/-- For a Rakotch gauge $\psi$ and any $t \in \mathbb{R}$, the image $\psi((0, t])$ is bounded
above by $t$. -/
theorem bddAbove_image_Ioc (hψ : IsRakotchGauge ψ) (t : ℝ) : BddAbove (ψ '' Ioc 0 t) :=
  ⟨t, by rintro _ ⟨u, ⟨hu0, hut⟩, rfl⟩; exact (hψ.apply_lt_self hu0).le.trans hut⟩

private lemma apply_le_rakotchEnvelope_of_mem_Ioc (hψ : IsRakotchGauge ψ) {u t : ℝ}
    (hu : u ∈ Ioc 0 t) : ψ u ≤ rakotchEnvelope ψ t := by
  rw [rakotchEnvelope_of_pos (hu.1.trans_le hu.2)]
  exact le_csSup (bddAbove_image_Ioc hψ t) ⟨u, hu, rfl⟩

/-- Every Rakotch gauge is bounded above on $(0, \infty)$ by its monotone envelope:
$\psi(t) \le \widehat{\psi}(t)$ for all $t > 0$. -/
theorem le_rakotchEnvelope (hψ : IsRakotchGauge ψ) {t : ℝ} (ht : 0 < t) :
    ψ t ≤ rakotchEnvelope ψ t :=
  apply_le_rakotchEnvelope_of_mem_Ioc hψ ⟨ht, le_rfl⟩

/-- For a Rakotch gauge $\psi$, `rakotchEnvelope ψ t` is nonnegative for every $t \in \mathbb{R}$.
-/
theorem rakotchEnvelope_nonneg (hψ : IsRakotchGauge ψ) (t : ℝ) : 0 ≤ rakotchEnvelope ψ t := by
  by_cases ht : 0 < t
  · exact (hψ.apply_nonneg ht.le).trans (le_rakotchEnvelope hψ ht)
  · simp [not_lt.mp ht]

/-- For a Rakotch gauge $\psi$, `rakotchEnvelope ψ` is monotone on all of $\mathbb{R}$. -/
theorem monotone_rakotchEnvelope (hψ : IsRakotchGauge ψ) : Monotone (rakotchEnvelope ψ) := by
  intro s t hst
  by_cases hs : 0 < s
  · rw [rakotchEnvelope_of_pos hs, rakotchEnvelope_of_pos (hs.trans_le hst)]
    exact csSup_le_csSup (bddAbove_image_Ioc hψ t) ⟨ψ s, s, ⟨hs, le_rfl⟩, rfl⟩
      (image_mono (Ioc_subset_Ioc_right hst))
  · rw [rakotchEnvelope_of_nonpos (not_lt.mp hs)]
    exact rakotchEnvelope_nonneg hψ t

/-- For a Rakotch gauge $\psi$, `rakotchEnvelope ψ` is nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_rakotchEnvelope (hψ : IsRakotchGauge ψ) :
    MonotoneOn (rakotchEnvelope ψ) (Ici 0) :=
  (monotone_rakotchEnvelope hψ).monotoneOn (Ici 0)

/-- The monotone envelope `rakotchEnvelope ψ` of a Rakotch gauge $\psi$ is itself a Rakotch
gauge. -/
theorem isRakotchGauge_rakotchEnvelope (hψ : IsRakotchGauge ψ) :
    IsRakotchGauge (rakotchEnvelope ψ) := by
  refine ⟨fun t _ ↦ rakotchEnvelope_nonneg hψ t, fun t ht ↦ ?_, fun s t hs hst ↦ ?_⟩
  · let c : ℝ := max (1 / 2) (ψ (t / 2) / (t / 2))
    have hc_lt : c < 1 := max_lt (by norm_num) (hψ.div_lt_one (half_pos ht))
    have hc_pos : 0 ≤ c := le_trans (by norm_num) (le_max_left (1 / 2) _)
    have henv_le : rakotchEnvelope ψ t ≤ c * t := by
      rw [rakotchEnvelope_of_pos ht]
      refine csSup_le ⟨ψ t, t, ⟨ht, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨u, ⟨hu0, hut⟩, rfl⟩
      rcases le_or_gt u (t / 2) with hu_half | hu_half
      · calc ψ u ≤ u := (hψ.apply_lt_self hu0).le
          _ ≤ (1 / 2) * t := by linarith
          _ ≤ c * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le
      · have hslope : ψ u / u ≤ c :=
          (hψ.2.2 (half_pos ht) hu_half).trans (le_max_right _ _)
        calc ψ u ≤ c * u := (div_le_iff₀ hu0).mp hslope
          _ ≤ c * t := mul_le_mul_of_nonneg_left hut hc_pos
    exact ((div_le_iff₀ ht).mpr henv_le).trans_lt hc_lt
  · have ht : 0 < t := hs.trans hst
    rw [div_le_iff₀ ht, rakotchEnvelope_of_pos ht]
    refine csSup_le ⟨ψ t, t, ⟨ht, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨u, ⟨hu0, hut⟩, rfl⟩
    let v : ℝ := (s / t) * u
    have hv0 : 0 < v := by positivity
    have hvs : v ≤ s := by
      calc (s / t) * u ≤ (s / t) * t :=
            mul_le_mul_of_nonneg_left hut (div_nonneg hs.le ht.le)
        _ = s := div_mul_cancel₀ s ht.ne'
    have hvu : v < u := by
      have hst_div : s / t < 1 := (div_lt_one ht).mpr hst
      simpa using mul_lt_mul_of_pos_right hst_div hu0
    have hdiv_le : ψ u / t ≤ rakotchEnvelope ψ s / s := by
      calc ψ u / t = (ψ u / u) * (u / t) := by field_simp
        _ ≤ (ψ v / v) * (u / t) :=
            mul_le_mul_of_nonneg_right (hψ.2.2 hv0 hvu) (by positivity)
        _ = ψ v / s := by
            have hv_def : v = (s / t) * u := rfl
            field_simp [hv0.ne', hs.ne', ht.ne']
            rw [hv_def]
            field_simp [ht.ne']
        _ ≤ rakotchEnvelope ψ s / s :=
            div_le_div_of_nonneg_right
              (apply_le_rakotchEnvelope_of_mem_Ioc hψ ⟨hv0, hvs⟩) hs.le
    exact (div_le_iff₀ ht).mp hdiv_le

/-- Monotone envelope regularization preserves the supremum slope:
$\sigma(\widehat{\psi}) = \sigma(\psi)$. -/
theorem rakotchSupSlope_rakotchEnvelope (hψ : IsRakotchGauge ψ) :
    rakotchSupSlope (rakotchEnvelope ψ) = rakotchSupSlope ψ := by
  have henv : IsRakotchGauge (rakotchEnvelope ψ) := isRakotchGauge_rakotchEnvelope hψ
  apply le_antisymm
  · refine csSup_le ⟨rakotchEnvelope ψ 1 / 1, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [div_le_iff₀ ht, rakotchEnvelope_of_pos ht]
    refine csSup_le ⟨ψ t, t, ⟨ht, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨u, ⟨hu0, hut⟩, rfl⟩
    calc ψ u ≤ rakotchSupSlope ψ * u := (div_le_iff₀ hu0).mp (div_le_rakotchSupSlope hψ hu0)
      _ ≤ rakotchSupSlope ψ * t :=
          mul_le_mul_of_nonneg_left hut (rakotchSupSlope_nonneg hψ)
  · refine csSup_le ⟨ψ 1 / 1, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (div_le_div_of_nonneg_right (le_rakotchEnvelope hψ ht) ht.le).trans
      (div_le_rakotchSupSlope henv ht)

/-- The monotone envelope `rakotchEnvelope ψ` of any Rakotch gauge $\psi$ is a Matkowski–Rus
comparison function. -/
theorem isComparisonFunction_rakotchEnvelope (hψ : IsRakotchGauge ψ) :
    IsComparisonFunction (rakotchEnvelope ψ) :=
  (isRakotchGauge_rakotchEnvelope hψ).isComparisonFunction_of_monotoneOn
    (monotoneOn_rakotchEnvelope hψ)

/-- For a Rakotch gauge $\psi$, the zero-clamped secant slope $t \mapsto \psi(t) / t$ ($t > 0$)
belongs to Geraghty's positive-domain class `IsGeraghtyFunctionPos`. -/
theorem isGeraghtyFunctionPos_div (hψ : IsRakotchGauge ψ) :
    IsGeraghtyFunctionPos (fun t ↦ if 0 < t then ψ t / t else 0) := by
  rw [isGeraghtyFunctionPos_iff]
  refine ⟨fun t ht ↦ ?_, fun u hu htend ↦ ?_⟩
  · simp only [ht, ↓reduceIte]
    exact ⟨hψ.div_nonneg ht, hψ.div_lt_one ht⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (htend.eventually (isOpen_Ioi.mem_nhds (hψ.div_lt_one hε)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgt : ψ ε / ε < ψ (u n) / u n := by
      simpa only [mem_Ioi, hu n, ↓reduceIte] using hN n hn
    have hlt : u n < ε := by
      by_contra hge
      exact (not_le.mpr hgt) (hψ.div_le_div hε (not_lt.mp hge))
    simpa [Real.dist_eq, abs_of_pos (hu n)] using hlt

/-- For a Rakotch gauge $\psi$, the zero-clamped secant slope $t \mapsto \psi(t) / t$ ($t > 0$,
$0$ for $t \le 0$) belongs to Geraghty's class $\mathcal{P}$ (`IsGeraghtyFunction`). -/
theorem isGeraghtyFunction_div (hψ : IsRakotchGauge ψ) :
    IsGeraghtyFunction (fun t ↦ if 0 < t then ψ t / t else 0) :=
  isGeraghtyFunction_iff_pos_and_zero.mpr ⟨isGeraghtyFunctionPos_div hψ, by simp, by simp⟩

end RakotchEnvelope

section RakotchContractions

open Set Filter Function
open scoped NNReal

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Rakotch contraction with gauge
$\psi$* if $\psi$ is a Rakotch gauge and $d(Tx, Ty) \le \psi(d(x, y))$ for all $x, y \in X$. -/
def IsRakotchContractionWith {X : Type*} [PseudoMetricSpace X] (ψ : ℝ → ℝ) (T : X → X) : Prop :=
  IsRakotchGauge ψ ∧ ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y)

/-- Unfolding identity for `IsRakotchContractionWith ψ T`. -/
lemma isRakotchContractionWith_def {X : Type*} [PseudoMetricSpace X] (ψ : ℝ → ℝ) (T : X → X) :
    IsRakotchContractionWith ψ T =
      (IsRakotchGauge ψ ∧ ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y)) := rfl

/-- Unfolding characterization of `IsRakotchContractionWith ψ T`. -/
@[simp, grind =]
lemma isRakotchContractionWith_iff {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ} {T : X → X} :
    IsRakotchContractionWith ψ T ↔
      IsRakotchGauge ψ ∧ ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) := Iff.rfl

/-- The control function $\psi$ of `IsRakotchContractionWith ψ T` is a Rakotch gauge. -/
lemma IsRakotchContractionWith.isRakotchGauge {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ}
    {T : X → X} (h : IsRakotchContractionWith ψ T) : IsRakotchGauge ψ := h.1

/-- Distance contraction bound $d(Tx, Ty) \le \psi(d(x, y))$ for a Rakotch contraction with gauge
$\psi$. -/
lemma IsRakotchContractionWith.dist_le {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ} {T : X → X}
    (h : IsRakotchContractionWith ψ T) (x y : X) : dist (T x) (T y) ≤ ψ (dist x y) := h.2 x y

/-- Every Rakotch contraction with gauge $\psi$ is a $\psi$-contraction. -/
lemma IsRakotchContractionWith.isPsiContraction {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ}
    {T : X → X} (h : IsRakotchContractionWith ψ T) : IsPsiContraction ψ T :=
  ⟨h.1.mapsTo, h.2⟩

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Rakotch contraction* if it is a
Rakotch contraction with some Rakotch gauge $\psi : \mathbb{R} \to \mathbb{R}$. -/
def IsRakotchContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ ψ : ℝ → ℝ, IsRakotchContractionWith ψ T

/-- Unfolding identity for `IsRakotchContraction T`. -/
lemma isRakotchContraction_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsRakotchContraction T = ∃ ψ : ℝ → ℝ, IsRakotchContractionWith ψ T := rfl

/-- Unfolding characterization of `IsRakotchContraction T`. -/
@[simp, grind =]
lemma isRakotchContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsRakotchContraction T ↔ ∃ ψ : ℝ → ℝ, IsRakotchContractionWith ψ T := Iff.rfl

/-- Packaging a concrete gauge witness into `IsRakotchContraction T`. -/
lemma IsRakotchContractionWith.isRakotchContraction {X : Type*} [PseudoMetricSpace X] {ψ : ℝ → ℝ}
    {T : X → X} (h : IsRakotchContractionWith ψ T) : IsRakotchContraction T :=
  ⟨ψ, h⟩

/-- For every $k \in \mathbb{R}$, the linear map $t \mapsto k t$ has supremum slope
$\sigma(t \mapsto k t) = k$. -/
theorem rakotchSupSlope_linear (k : ℝ) : rakotchSupSlope (fun t ↦ k * t) = k := by
  have himg : ((fun t : ℝ ↦ k * t / t) '' Ioi 0) = {k} := by
    ext y
    simp only [mem_image, mem_Ioi, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact mul_div_cancel_right₀ k ht.ne'
    · rintro rfl
      exact ⟨1, zero_lt_one, by simp⟩
  rw [rakotchSupSlope_def, himg, csSup_singleton]

/-- For every $k \in [0, 1)$, the linear map $t \mapsto k t$ is a Rakotch gauge. -/
theorem isRakotchGauge_linear {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    IsRakotchGauge (fun t ↦ k * t) := by
  refine ⟨fun t ht ↦ mul_nonneg hk0 ht, fun s hs ↦ ?_, fun s t hs hst ↦ ?_⟩
  · rwa [mul_div_cancel_right₀ k hs.ne']
  · rw [mul_div_cancel_right₀ k (hs.trans hst).ne', mul_div_cancel_right₀ k hs.ne']

/-- Every linear Banach-type contraction $d(Tx, Ty) \le k \, d(x, y)$ with $k \in [0, 1)$ on a
pseudometric space is a Rakotch contraction with gauge $t \mapsto k t$. -/
theorem IsRakotchContractionWith.of_dist_le_mul {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (h : ∀ x y : X, dist (T x) (T y) ≤ k * dist x y) :
    IsRakotchContractionWith (fun t ↦ k * t) T :=
  ⟨isRakotchGauge_linear hk0 hk1, h⟩

end RakotchContractions

end FixedPoint

namespace ContractingWith

open FixedPoint
open scoped NNReal

/-- Every Banach `ContractingWith K` mapping on a metric space is a Rakotch contraction with
linear gauge $t \mapsto K t$. -/
theorem isRakotchContractionWith {X : Type*} [MetricSpace X]
    {K : ℝ≥0} {T : X → X} (h : ContractingWith K T) :
    IsRakotchContractionWith (fun t ↦ (K : ℝ) * t) T :=
  IsRakotchContractionWith.of_dist_le_mul K.coe_nonneg (NNReal.coe_lt_one.mpr h.1) h.dist_le_mul

/-- Every Banach `ContractingWith K` mapping on a metric space is a Rakotch contraction. -/
theorem isRakotchContraction {X : Type*} [MetricSpace X]
    {K : ℝ≥0} {T : X → X} (h : ContractingWith K T) : IsRakotchContraction T :=
  h.isRakotchContractionWith.isRakotchContraction

end ContractingWith

namespace FixedPoint

section RakotchContractionsMetric

open Set Filter Function
open scoped NNReal

section MetricSpace

variable {X : Type*} [MetricSpace X] {ψ : ℝ → ℝ} {T : X → X}

/-- On a metric space, every Rakotch contraction with gauge $\psi$ is also a Rakotch contraction
with the monotone envelope `rakotchEnvelope ψ`. -/
theorem IsRakotchContractionWith.to_rakotchEnvelope (h : IsRakotchContractionWith ψ T) :
    IsRakotchContractionWith (rakotchEnvelope ψ) T := by
  refine ⟨isRakotchGauge_rakotchEnvelope h.1, fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (h.2 x y).trans (le_rakotchEnvelope h.1 (dist_pos.mpr hxy))

/-- On a metric space, every Rakotch contraction with gauge $\psi$ is a Matkowski
$\widehat{\psi}$-contraction for `rakotchEnvelope ψ`. -/
theorem IsRakotchContractionWith.isPhiContraction_rakotchEnvelope
    (h : IsRakotchContractionWith ψ T) : IsPhiContraction (rakotchEnvelope ψ) T :=
  isPhiContraction_iff.mpr
    ⟨isComparisonFunction_rakotchEnvelope h.1, h.to_rakotchEnvelope.dist_le⟩

/-- On a metric space, every Rakotch contraction with gauge $\psi$ satisfies Geraghty's
contraction inequality with the zero-clamped secant slope of $\psi$. -/
theorem IsRakotchContractionWith.dist_le_geraghty_mul (h : IsRakotchContractionWith ψ T)
    (x y : X) :
    dist (T x) (T y) ≤ (if 0 < dist x y then ψ (dist x y) / dist x y else 0) * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < dist x y := dist_pos.mpr hxy
    simp only [hpos, ↓reduceIte, div_mul_cancel₀ _ hpos.ne']
    exact h.2 x y

/-- A Rakotch contraction with gauge $\psi$ on a metric space strictly decreases distances between
distinct points. -/
theorem IsRakotchContractionWith.dist_lt_of_ne (h : IsRakotchContractionWith ψ T) {x y : X}
    (hxy : x ≠ y) : dist (T x) (T y) < dist x y :=
  (h.2 x y).trans_lt (h.1.apply_lt_self (dist_pos.mpr hxy))

/-- A Rakotch contraction on a metric space strictly decreases distances between distinct points. -/
theorem IsRakotchContraction.dist_lt_of_ne (h : IsRakotchContraction T) {x y : X}
    (hxy : x ≠ y) : dist (T x) (T y) < dist x y :=
  let ⟨_, hψ⟩ := h
  hψ.dist_lt_of_ne hxy

/-- Every Rakotch contraction with gauge $\psi$ on a metric space is $1$-Lipschitz. -/
theorem IsRakotchContractionWith.lipschitzWith_one (h : IsRakotchContractionWith ψ T) :
    LipschitzWith 1 T :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · simpa using (h.dist_lt_of_ne hxy).le

/-- Every Rakotch contraction with gauge $\psi$ on a metric space is continuous. -/
theorem IsRakotchContractionWith.continuous (h : IsRakotchContractionWith ψ T) : Continuous T :=
  h.lipschitzWith_one.continuous

/-- Every Rakotch contraction on a metric space is $1$-Lipschitz. -/
theorem IsRakotchContraction.lipschitzWith_one (h : IsRakotchContraction T) : LipschitzWith 1 T :=
  let ⟨_, hψ⟩ := h
  hψ.lipschitzWith_one

/-- Every Rakotch contraction on a metric space is continuous. -/
theorem IsRakotchContraction.continuous (h : IsRakotchContraction T) : Continuous T :=
  h.lipschitzWith_one.continuous

/-- Every Picard orbit of a Rakotch contraction with gauge $\psi$ on a metric space is Cauchy. -/
theorem IsRakotchContractionWith.cauchySeq_iterate (h : IsRakotchContractionWith ψ T) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) :=
  h.isPhiContraction_rakotchEnvelope.cauchySeq_iterate x₀

/-- Every Picard orbit of a Rakotch contraction on a metric space is Cauchy. -/
theorem IsRakotchContraction.cauchySeq_iterate (h : IsRakotchContraction T) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) :=
  let ⟨_, hψ⟩ := h
  hψ.cauchySeq_iterate x₀

/-- Every Rakotch contraction on a metric space admits a Rakotch gauge $\widetilde{\psi}$ with
$\widetilde{\psi}(0) = 0$ that is monotone on $\mathbb{R}$ and is a Matkowski–Rus comparison
function. -/
theorem IsRakotchContraction.exists_monotone_gauge (h : IsRakotchContraction T) :
    ∃ ψ : ℝ → ℝ, IsRakotchContractionWith ψ T ∧ ψ 0 = 0 ∧ Monotone ψ ∧ IsComparisonFunction ψ := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨rakotchEnvelope ψ, hψ.to_rakotchEnvelope, rakotchEnvelope_zero ψ,
    monotone_rakotchEnvelope hψ.1, isComparisonFunction_rakotchEnvelope hψ.1⟩

end MetricSpace

section CompleteMetricSpace

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {ψ : ℝ → ℝ} {T : X → X}

/-- **Rakotch's Fixed-Point Theorem** (gauge-indexed form): every Rakotch contraction with gauge
$\psi$ on a nonempty complete metric space admits a unique fixed point. -/
theorem IsRakotchContractionWith.existsUnique_fixedPt (h : IsRakotchContractionWith ψ T) :
    ∃! p : X, IsFixedPt T p :=
  h.isPhiContraction_rakotchEnvelope.existsUnique_fixedPt

/-- Distinguished fixed point of a Rakotch contraction with gauge $\psi$ on a nonempty complete
metric space. -/
noncomputable def IsRakotchContractionWith.fixedPoint (h : IsRakotchContractionWith ψ T) : X :=
  h.existsUnique_fixedPt.choose

/-- Unfolding identity for `IsRakotchContractionWith.fixedPoint`. -/
lemma IsRakotchContractionWith.fixedPoint_def (h : IsRakotchContractionWith ψ T) :
    h.fixedPoint = h.existsUnique_fixedPt.choose := rfl

/-- `IsRakotchContractionWith.fixedPoint` is fixed by $T$. -/
theorem IsRakotchContractionWith.isFixedPt_fixedPoint (h : IsRakotchContractionWith ψ T) :
    IsFixedPt T h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsRakotchContractionWith.fixedPoint`. -/
theorem IsRakotchContractionWith.eq_fixedPoint_of_isFixedPt (h : IsRakotchContractionWith ψ T)
    {q : X} (hq : IsFixedPt T q) : q = h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.2 q hq

/-- Every Picard orbit of a Rakotch contraction with gauge $\psi$ on a nonempty complete metric
space converges to `IsRakotchContractionWith.fixedPoint`. -/
theorem IsRakotchContractionWith.tendsto_iterate (h : IsRakotchContractionWith ψ T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds h.fixedPoint) := by
  have heq : h.fixedPoint = h.isPhiContraction_rakotchEnvelope.fixedPoint :=
    h.isPhiContraction_rakotchEnvelope.eq_fixedPoint_of_isFixedPt h.isFixedPt_fixedPoint
  exact heq ▸ h.isPhiContraction_rakotchEnvelope.tendsto_iterate x₀

/-- **Rakotch's Fixed-Point Theorem**: every Rakotch contraction on a nonempty complete metric
space admits a unique fixed point. -/
theorem IsRakotchContraction.existsUnique_fixedPt (h : IsRakotchContraction T) :
    ∃! p : X, IsFixedPt T p :=
  let ⟨_, hψ⟩ := h
  hψ.existsUnique_fixedPt

/-- Distinguished fixed point of a Rakotch contraction on a nonempty complete metric space. -/
noncomputable def IsRakotchContraction.fixedPoint (h : IsRakotchContraction T) : X :=
  h.existsUnique_fixedPt.choose

/-- Unfolding identity for `IsRakotchContraction.fixedPoint`. -/
lemma IsRakotchContraction.fixedPoint_def (h : IsRakotchContraction T) :
    h.fixedPoint = h.existsUnique_fixedPt.choose := rfl

/-- `IsRakotchContraction.fixedPoint` is fixed by $T$. -/
theorem IsRakotchContraction.isFixedPt_fixedPoint (h : IsRakotchContraction T) :
    IsFixedPt T h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsRakotchContraction.fixedPoint`. -/
theorem IsRakotchContraction.eq_fixedPoint_of_isFixedPt (h : IsRakotchContraction T) {q : X}
    (hq : IsFixedPt T q) : q = h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.2 q hq

/-- Gauge-independence coherence identity for `fixedPoint` between `IsRakotchContractionWith` and
`IsRakotchContraction`. -/
@[simp]
theorem IsRakotchContractionWith.fixedPoint_eq_isRakotchContraction_fixedPoint
    (h : IsRakotchContractionWith ψ T) :
    h.fixedPoint = h.isRakotchContraction.fixedPoint :=
  h.isRakotchContraction.eq_fixedPoint_of_isFixedPt h.isFixedPt_fixedPoint

/-- Every Picard orbit of a Rakotch contraction on a nonempty complete metric space converges to
`IsRakotchContraction.fixedPoint`. -/
theorem IsRakotchContraction.tendsto_iterate (h : IsRakotchContraction T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds h.fixedPoint) := by
  obtain ⟨_, hψ⟩ := h
  simpa using hψ.tendsto_iterate x₀

end CompleteMetricSpace

end RakotchContractionsMetric

section RakotchWitnesses

open Set Filter Function
open scoped NNReal

/-- The rational function $t \mapsto t / (1 + t)$ is a Rakotch gauge. -/
theorem isRakotchGauge_div_one_add : IsRakotchGauge (fun t : ℝ ↦ t / (1 + t)) := by
  refine ⟨fun t (ht : 0 ≤ t) ↦ by rw [mem_Ici]; positivity, fun s hs ↦ ?_, fun s t hs hst ↦ ?_⟩
  · have hden : 0 < 1 + s := by linarith
    have heq : s / (1 + s) / s = 1 / (1 + s) := by field_simp [hs.ne', hden.ne']
    dsimp only
    rw [heq, div_lt_one hden]
    linarith
  · have hs1 : 0 < 1 + s := by linarith
    have ht : 0 < t := hs.trans hst
    have ht1 : 0 < 1 + t := by linarith
    have heq : ∀ u > (0 : ℝ), u / (1 + u) / u = 1 / (1 + u) := fun u hu ↦ by
      field_simp [hu.ne', (show 1 + u ≠ 0 by linarith)]
    rw [heq t ht, heq s hs]
    exact div_le_div_of_nonneg_left zero_le_one hs1 (by linarith)

/-- The rational Rakotch gauge $t \mapsto t / (1 + t)$ has critical supremum slope
$\sigma(t \mapsto t / (1 + t)) = 1$. -/
theorem rakotchSupSlope_div_one_add : rakotchSupSlope (fun t : ℝ ↦ t / (1 + t)) = 1 := by
  refine le_antisymm (rakotchSupSlope_le_one isRakotchGauge_div_one_add) ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hε1 : 0 < 1 + ε := by linarith
  have h1 : 1 - ε < 1 / (1 + ε) := by
    rw [lt_div_iff₀ hε1]
    nlinarith [sq_pos_of_pos hε]
  have h2 : 1 / (1 + ε) = ε / (1 + ε) / ε := by
    field_simp [hε.ne', hε1.ne']
  have h3 : ε / (1 + ε) / ε ≤ rakotchSupSlope (fun t : ℝ ↦ t / (1 + t)) :=
    div_le_rakotchSupSlope isRakotchGauge_div_one_add hε
  linarith

private lemma abs_inv_one_add_sub_le_div_one_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |1 / (1 + u) - 1 / (1 + v)| ≤ |u - v| / (1 + |u - v|) := by
  have hu1 : 0 < 1 + u := by linarith
  have hv1 : 0 < 1 + v := by linarith
  have hdiff : |1 / (1 + u) - 1 / (1 + v)| = |u - v| / ((1 + u) * (1 + v)) := by
    rw [div_sub_div _ _ hu1.ne' hv1.ne', abs_div, abs_of_pos (mul_pos hu1 hv1)]
    congr 1
    rw [show 1 * (1 + v) - (1 + u) * 1 = -(u - v) by ring, abs_neg]
  rw [hdiff]
  have hsum : |u - v| ≤ u + v := abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : 1 + |u - v| ≤ (1 + u) * (1 + v) := by nlinarith
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod

/-- Compact nonlinear non-Banach witness $S(t) = 1 / (1 + t)$ on $[0, 1]$. -/
noncomputable def invOneAddIccMap (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / (1 + (t : ℝ)), ⟨by have := t.2.1; positivity,
    (div_le_one (by linarith [t.2.1])).mpr (by linarith [t.2.1])⟩⟩

/-- Unfolding identity for `invOneAddIccMap`. -/
lemma invOneAddIccMap_def :
    invOneAddIccMap = fun t : Set.Icc (0 : ℝ) 1 ↦
      ⟨1 / (1 + (t : ℝ)), ⟨by have := t.2.1; positivity,
        (div_le_one (by linarith [t.2.1])).mpr (by linarith [t.2.1])⟩⟩ := rfl

/-- Underlying real value of `invOneAddIccMap t`. -/
@[simp, grind =]
lemma coe_invOneAddIccMap (t : Set.Icc (0 : ℝ) 1) :
    (invOneAddIccMap t : ℝ) = 1 / (1 + (t : ℝ)) := rfl

/-- `invOneAddIccMap` is a Rakotch contraction on $[0, 1]$ with gauge $t \mapsto t / (1 + t)$. -/
theorem isRakotchContractionWith_invOneAddIccMap :
    IsRakotchContractionWith (fun t ↦ t / (1 + t)) invOneAddIccMap := by
  refine ⟨isRakotchGauge_div_one_add, fun x y ↦ ?_⟩
  simpa only [Subtype.dist_eq, coe_invOneAddIccMap, Real.dist_eq] using
    abs_inv_one_add_sub_le_div_one_add x.2.1 y.2.1

/-- `invOneAddIccMap` is a Rakotch contraction on $[0, 1]$. -/
theorem isRakotchContraction_invOneAddIccMap : IsRakotchContraction invOneAddIccMap :=
  isRakotchContractionWith_invOneAddIccMap.isRakotchContraction

/-- The golden-ratio conjugate $(\sqrt{5} - 1) / 2$ belongs to $[0, 1]$. -/
lemma goldenConjugate_mem_Icc : (Real.sqrt 5 - 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 5 := by simp
  have h3 : Real.sqrt 5 ≤ 3 := by
    have h9 : Real.sqrt 5 ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h9
  exact ⟨by linarith, by linarith⟩

/-- The unique fixed point of `invOneAddIccMap` on $[0, 1]$ is the golden-ratio conjugate
$(\sqrt{5} - 1) / 2$. -/
theorem fixedPoint_invOneAddIccMap :
    isRakotchContraction_invOneAddIccMap.fixedPoint =
      ⟨(Real.sqrt 5 - 1) / 2, goldenConjugate_mem_Icc⟩ := by
  symm
  refine isRakotchContraction_invOneAddIccMap.eq_fixedPoint_of_isFixedPt ?_
  ext
  simp only [coe_invOneAddIccMap]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + (Real.sqrt 5 - 1) / 2 := by
    linarith [goldenConjugate_mem_Icc.1]
  rw [div_eq_iff hpos.ne']
  nlinarith

/-- `invOneAddIccMap` is not a Banach linear contraction on $[0, 1]$ for any constant
$k \in [0, 1)$. -/
theorem not_exists_banach_contraction_invOneAddIccMap :
    ¬ ∃ k ∈ Set.Ico (0 : ℝ) 1, ∀ x y : Set.Icc (0 : ℝ) 1,
        dist (invOneAddIccMap x) (invOneAddIccMap y) ≤ k * dist x y := by
  rintro ⟨k, ⟨_, hk1⟩, hle⟩
  have hk_half : (1 / 2 : ℝ) ≤ k := by
    have h10 := hle ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
    simp only [Subtype.dist_eq, coe_invOneAddIccMap, Real.dist_eq] at h10
    norm_num at h10
    linarith
  have hk0 : 0 < k := by linarith
  let t : ℝ := (1 - k) / (2 * k)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have ht0 := hle ⟨t, ht_pos.le, ht_le⟩ ⟨0, by norm_num⟩
  simp only [Subtype.dist_eq, coe_invOneAddIccMap, Real.dist_eq, add_zero, div_one, sub_zero,
    abs_of_pos ht_pos] at ht0
  have hneg : 1 / (1 + t) - 1 = -(t / (1 + t)) := by
    field_simp [(show 1 + t ≠ 0 by linarith)]
    ring
  rw [hneg, abs_neg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)] at ht0
  have hkt : k * t = (1 - k) / 2 := by
    dsimp [t]
    field_simp [hk0.ne']
  nlinarith

/-- `invOneAddIccMap` is not `ContractingWith K` for any $K \in \mathbb{R}_{\ge 0}$. -/
theorem not_contractingWith_invOneAddIccMap (K : ℝ≥0) :
    ¬ ContractingWith K invOneAddIccMap := fun hK ↦
  not_exists_banach_contraction_invOneAddIccMap
    ⟨K, ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hK.1⟩, hK.dist_le_mul⟩

/-- Globally defined clamped reciprocal map $\widetilde{S}(x) = 1 / (1 + \max(x, 0))$ on
$\mathbb{R}$. -/
noncomputable def clampedInvOneAdd (x : ℝ) : ℝ :=
  1 / (1 + max x 0)

/-- Unfolding identity for `clampedInvOneAdd`. -/
lemma clampedInvOneAdd_def : clampedInvOneAdd = fun x : ℝ ↦ 1 / (1 + max x 0) := rfl

/-- Evaluation formula for `clampedInvOneAdd x`. -/
lemma clampedInvOneAdd_apply (x : ℝ) : clampedInvOneAdd x = 1 / (1 + max x 0) := rfl

/-- On $[0, \infty)$, `clampedInvOneAdd x` evaluates to $1 / (1 + x)$. -/
@[simp, grind =]
lemma clampedInvOneAdd_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    clampedInvOneAdd x = 1 / (1 + x) := by
  simp [clampedInvOneAdd, max_eq_left hx]

/-- On $(-\infty, 0]$, `clampedInvOneAdd x` evaluates to $1$. -/
@[simp, grind =]
lemma clampedInvOneAdd_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    clampedInvOneAdd x = 1 := by
  simp [clampedInvOneAdd, max_eq_right hx]

/-- `clampedInvOneAdd` is a Rakotch contraction on $\mathbb{R}$ with gauge
$t \mapsto t / (1 + t)$. -/
theorem isRakotchContractionWith_clampedInvOneAdd :
    IsRakotchContractionWith (fun t ↦ t / (1 + t)) clampedInvOneAdd := by
  refine ⟨isRakotchGauge_div_one_add, fun x y ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, clampedInvOneAdd_apply, clampedInvOneAdd_apply]
  have hmax_le : |max x 0 - max y 0| ≤ |x - y| := by
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
      simp only [max_eq_left, max_eq_right, *] <;>
      exact abs_le.mpr ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
        by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩
  have hmono : |max x 0 - max y 0| / (1 + |max x 0 - max y 0|) ≤ |x - y| / (1 + |x - y|) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg (max x 0 - max y 0), abs_nonneg (x - y)]
  exact (abs_inv_one_add_sub_le_div_one_add (le_max_right x 0) (le_max_right y 0)).trans hmono

/-- `clampedInvOneAdd` is a Rakotch contraction on $\mathbb{R}$. -/
theorem isRakotchContraction_clampedInvOneAdd : IsRakotchContraction clampedInvOneAdd :=
  isRakotchContractionWith_clampedInvOneAdd.isRakotchContraction

/-- `clampedInvOneAdd` is not `ContractingWith K` on $\mathbb{R}$ for any
$K \in \mathbb{R}_{\ge 0}$. -/
theorem not_contractingWith_clampedInvOneAdd (K : ℝ≥0) :
    ¬ ContractingWith K clampedInvOneAdd := by
  intro hK
  refine not_exists_banach_contraction_invOneAddIccMap
    ⟨K, ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hK.1⟩, fun x y ↦ ?_⟩
  simpa only [Subtype.dist_eq, coe_invOneAddIccMap, clampedInvOneAdd_of_nonneg x.2.1,
    clampedInvOneAdd_of_nonneg y.2.1] using hK.dist_le_mul x.1 y.1

/-- Tail Lipschitz bound on $[c, \infty)$ ($c \ge 0$): for $x, y \ge c$,
$d(\widetilde{S}(x), \widetilde{S}(y)) \le \frac{1}{(1 + c)^2} d(x, y)$. -/
theorem dist_clampedInvOneAdd_le_of_ge {c x y : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) (hy : c ≤ y) :
    dist (clampedInvOneAdd x) (clampedInvOneAdd y) ≤ (1 / (1 + c) ^ 2) * dist x y := by
  have hx0 : 0 ≤ x := hc.trans hx
  have hy0 : 0 ≤ y := hc.trans hy
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hc1 : 0 < 1 + c := by linarith
  rw [clampedInvOneAdd_of_nonneg hx0, clampedInvOneAdd_of_nonneg hy0, Real.dist_eq, Real.dist_eq,
    div_sub_div _ _ hx1.ne' hy1.ne', abs_div, abs_of_pos (mul_pos hx1 hy1),
    show 1 * (1 + y) - (1 + x) * 1 = -(x - y) by ring, abs_neg, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hc1 2) (by nlinarith)

/-- For every $c \ge 0$, `clampedInvOneAdd` is Lipschitz on $[c, \infty)$ with constant
$1 / (1 + c)^2$. -/
theorem lipschitzOnWith_clampedInvOneAdd_Ici {c : ℝ} (hc : 0 ≤ c) :
    LipschitzOnWith (Real.toNNReal (1 / (1 + c) ^ 2)) clampedInvOneAdd (Ici c) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  exact dist_clampedInvOneAdd_le_of_ge hc hx hy

/-- Explicit tail contraction bound on $[4, \infty)$: for all $x, y \ge 4$,
$|1 / (1 + x) - 1 / (1 + y)| \le \frac{1}{25} |x - y|$. -/
theorem abs_inv_one_add_sub_le_one_div_twenty_five {x y : ℝ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    |1 / (1 + x) - 1 / (1 + y)| ≤ (1 / 25) * |x - y| := by
  have h := dist_clampedInvOneAdd_le_of_ge (c := 4) (by norm_num) hx hy
  rw [clampedInvOneAdd_of_nonneg (by linarith), clampedInvOneAdd_of_nonneg (by linarith),
    Real.dist_eq, Real.dist_eq] at h
  exact h.trans_eq (by norm_num)

/-- On $[4, \infty)$, `clampedInvOneAdd` is Lipschitz with constant $1 / 25$. -/
theorem lipschitzOnWith_clampedInvOneAdd_Ici_four :
    LipschitzOnWith (1 / 25) clampedInvOneAdd (Ici 4) := by
  have h := lipschitzOnWith_clampedInvOneAdd_Ici (c := 4) (by norm_num)
  have hconst : Real.toNNReal (1 / (1 + (4 : ℝ)) ^ 2) = (1 / 25 : ℝ≥0) := by
    ext
    norm_num [Real.coe_toNNReal]
  rwa [hconst] at h

/-- Non-monotone Rakotch gauge witness: $t \mapsto t / (1 + t^2)$ is a Rakotch gauge on
$\mathbb{R}$. -/
theorem isRakotchGauge_div_one_add_sq : IsRakotchGauge (fun t : ℝ ↦ t / (1 + t ^ 2)) := by
  refine ⟨fun t (ht : 0 ≤ t) ↦ by rw [mem_Ici]; positivity, fun s hs ↦ ?_, fun s t hs hst ↦ ?_⟩
  · have hden : 0 < 1 + s ^ 2 := by positivity
    have heq : s / (1 + s ^ 2) / s = 1 / (1 + s ^ 2) := by field_simp [hs.ne', hden.ne']
    rw [heq, div_lt_one hden]
    linarith [sq_pos_of_pos hs]
  · have ht : 0 < t := hs.trans hst
    have hs_den : 0 < 1 + s ^ 2 := by positivity
    have ht_den : 0 < 1 + t ^ 2 := by positivity
    have heq : ∀ u > (0 : ℝ), u / (1 + u ^ 2) / u = 1 / (1 + u ^ 2) := fun u hu ↦ by
      field_simp [hu.ne', (show 1 + u ^ 2 ≠ 0 by positivity)]
    rw [heq t ht, heq s hs]
    exact div_le_div_of_nonneg_left zero_le_one hs_den (by nlinarith)

/-- The Rakotch gauge $t \mapsto t / (1 + t^2)$ is not nondecreasing on $[0, \infty)$. -/
theorem not_monotoneOn_div_one_add_sq :
    ¬ MonotoneOn (fun t : ℝ ↦ t / (1 + t ^ 2)) (Ici 0) := by
  intro hmono
  have h12 := hmono (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num) (by norm_num)
  norm_num at h12

/-- Closed-form expression for the monotone Rakotch envelope of $t \mapsto t / (1 + t^2)$ on
$(0, \infty)$: it equals $t / (1 + t^2)$ for $0 < t \le 1$ and $1 / 2$ for $t > 1$. -/
theorem rakotchEnvelope_div_one_add_sq {t : ℝ} (ht : 0 < t) :
    rakotchEnvelope (fun s : ℝ ↦ s / (1 + s ^ 2)) t =
      if t ≤ 1 then t / (1 + t ^ 2) else 1 / 2 := by
  split_ifs with ht1
  · refine le_antisymm ?_ (le_rakotchEnvelope isRakotchGauge_div_one_add_sq ht)
    rw [rakotchEnvelope_of_pos ht]
    refine csSup_le ⟨t / (1 + t ^ 2), t, ⟨ht, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨u, ⟨hu0, hut⟩, rfl⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : u * t ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hut) (sub_nonneg.mpr hprod)]
  · have ht_gt : 1 < t := not_le.mp ht1
    refine le_antisymm ?_ ?_
    · rw [rakotchEnvelope_of_pos ht]
      refine csSup_le ⟨t / (1 + t ^ 2), t, ⟨ht, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨u, _, rfl⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (1 - u)]
    · have hmem : (1 : ℝ) ∈ Ioc 0 t := ⟨zero_lt_one, ht_gt.le⟩
      have hle := apply_le_rakotchEnvelope_of_mem_Ioc isRakotchGauge_div_one_add_sq hmem
      norm_num at hle
      exact hle

/-- Negative witness: the identity map on $\mathbb{R}$ is not a Rakotch contraction. -/
theorem not_isRakotchContraction_id : ¬ IsRakotchContraction (id : ℝ → ℝ) :=
  fun h ↦ lt_irrefl _ (h.dist_lt_of_ne (zero_ne_one : (0 : ℝ) ≠ 1))

end RakotchWitnesses

end FixedPoint
