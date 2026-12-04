module

public import TauCeti.Analysis.Semigroups.Group.Basic

/-!
# Møller Wave Comparison Operators and Strong Wave Limits

This module defines the wave comparison family $W(t) = U(-t) U_0(t)$ and the forward and backward
Møller wave limits $\Omega_\pm(U, U_0)$ for pairs of strongly continuous one-parameter groups
(`TauCeti.Semigroups.StronglyContinuousGroup`) on a real normed space $X$.

On any real normed space, the convergence predicates `HasWaveLimitAtTop` and `HasWaveLimitAtBot`
and their `Filter.limUnder`-totalized limits `waveLimitAtTop` and `waveLimitAtBot` are linked by
time reversal (`StronglyContinuousGroup.reflect`), form real-linear subspaces on which the wave
limits are real-linear, and satisfy the intertwining relation
$\Omega_\pm(U, U_0) U_0(s) x = U(s) \Omega_\pm(U, U_0) x$ for all $s \in \mathbb{R}$.

## Main declarations

- `StronglyContinuousGroup.waveComparison`: the wave comparison operator $W(t) = U(-t) U_0(t)$,
  with continuity (`continuous_waveComparison_apply`) and time-shift identity
  (`waveComparison_apply_group_apply`).
- `StronglyContinuousGroup.HasWaveLimitAtTop`, `StronglyContinuousGroup.HasWaveLimitAtBot`,
  `StronglyContinuousGroup.waveLimitAtTop`, `StronglyContinuousGroup.waveLimitAtBot`: forward and
  backward Møller wave convergence predicates, strong limit maps, and time-reversal equivalences
  (`hasWaveLimitAtBot_iff_reflect`, `waveLimitAtBot_eq_reflect`).
- `StronglyContinuousGroup.HasWaveLimitAtTop.map_group`,
  `StronglyContinuousGroup.HasWaveLimitAtTop.waveLimitAtTop_apply_group`,
  `StronglyContinuousGroup.HasWaveLimitAtBot.map_group`,
  `StronglyContinuousGroup.HasWaveLimitAtBot.waveLimitAtBot_apply_group`: invariance under $U_0(s)$
  and intertwining of $U$ and $U_0$ by the forward and backward Møller wave limits.
-/

@[expose] public section

open Filter Topology

namespace TauCeti.Semigroups.StronglyContinuousGroup

/-! ### Wave comparison operators and Møller wave limits on real normed spaces -/

section RealNormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Møller wave comparison operator $W(t) = U(-t) U_0(t)$ on a real normed space $X$,
comparing the forward orbit of $U_0$ with the backward orbit of $U$ at time $t \in \mathbb{R}$. -/
def waveComparison (U U₀ : StronglyContinuousGroup X) (t : ℝ) : X →L[ℝ] X := (U (-t)).comp (U₀ t)

/-- Definitional unfolding of `waveComparison`. -/
theorem waveComparison_def (U U₀ : StronglyContinuousGroup X) (t : ℝ) :
    waveComparison U U₀ t = (U (-t)).comp (U₀ t) := rfl

/-- Pointwise evaluation of `waveComparison`: $W(t) x = U(-t)(U_0(t) x)$. -/
@[simp, grind =]
theorem waveComparison_apply (U U₀ : StronglyContinuousGroup X) (t : ℝ) (x : X) :
    waveComparison U U₀ t x = U (-t) (U₀ t x) := rfl

/-- At time $t = 0$, the wave comparison operator is the identity on $X$. -/
@[simp]
theorem waveComparison_zero (U U₀ : StronglyContinuousGroup X) :
    waveComparison U U₀ 0 = ContinuousLinearMap.id ℝ X := by
  rw [waveComparison_def, neg_zero, U.map_zero, U₀.map_zero, ContinuousLinearMap.id_comp]

/-- Comparing a strongly continuous group with itself yields the identity operator at every
time $t$. -/
@[simp]
theorem waveComparison_self (U : StronglyContinuousGroup X) (t : ℝ) :
    waveComparison U U t = ContinuousLinearMap.id ℝ X := by ext x; simp

/-- Time-reversing both groups in `waveComparison` negates the time parameter $t$. -/
@[simp]
theorem waveComparison_reflect (U U₀ : StronglyContinuousGroup X) (t : ℝ) :
    waveComparison U.reflect U₀.reflect t = waveComparison U U₀ (-t) := by
  rw [waveComparison_def, waveComparison_def, U.reflect_apply, U₀.reflect_apply, neg_neg]

/-- On a complete real normed space, every wave comparison orbit $t \mapsto U(-t) U_0(t) x$ is
continuous on $\mathbb{R}$. -/
theorem continuous_waveComparison_apply [CompleteSpace X]
    (U U₀ : StronglyContinuousGroup X) (x : X) :
    Continuous fun t ↦ waveComparison U U₀ t x := by
  rw [continuous_iff_continuousAt]
  exact fun t₀ ↦ U.tendsto_apply (continuous_neg.continuousAt (x := t₀))
    ((U₀.continuous_orbit x).continuousAt (x := t₀))

/-- A vector $x \in X$ lies in the forward Møller wave convergence domain of $(U, U_0)$ if the
wave comparison orbit $t \mapsto U(-t) U_0(t) x$ converges in norm as $t \to +\infty$. -/
def HasWaveLimitAtTop (U U₀ : StronglyContinuousGroup X) (x : X) : Prop :=
  ∃ y : X, Tendsto (fun t ↦ waveComparison U U₀ t x) atTop (𝓝 y)

/-- A vector $x \in X$ lies in the backward Møller wave convergence domain of $(U, U_0)$ if the
wave comparison orbit $t \mapsto U(-t) U_0(t) x$ converges in norm as $t \to -\infty$. -/
def HasWaveLimitAtBot (U U₀ : StronglyContinuousGroup X) (x : X) : Prop :=
  ∃ y : X, Tendsto (fun t ↦ waveComparison U U₀ t x) atBot (𝓝 y)

/-- Definitional equality for `HasWaveLimitAtTop`. -/
theorem hasWaveLimitAtTop_def (U U₀ : StronglyContinuousGroup X) (x : X) :
    HasWaveLimitAtTop U U₀ x = ∃ y : X, Tendsto (fun t ↦ waveComparison U U₀ t x) atTop (𝓝 y) :=
  rfl

/-- Definitional equality for `HasWaveLimitAtBot`. -/
theorem hasWaveLimitAtBot_def (U U₀ : StronglyContinuousGroup X) (x : X) :
    HasWaveLimitAtBot U U₀ x = ∃ y : X, Tendsto (fun t ↦ waveComparison U U₀ t x) atBot (𝓝 y) :=
  rfl

/-- Unfolding characterization of `HasWaveLimitAtTop`. -/
@[grind =]
theorem hasWaveLimitAtTop_iff (U U₀ : StronglyContinuousGroup X) (x : X) :
    HasWaveLimitAtTop U U₀ x ↔ ∃ y : X, Tendsto (fun t ↦ waveComparison U U₀ t x) atTop (𝓝 y) :=
  Iff.rfl

/-- Unfolding characterization of `HasWaveLimitAtBot`. -/
@[grind =]
theorem hasWaveLimitAtBot_iff (U U₀ : StronglyContinuousGroup X) (x : X) :
    HasWaveLimitAtBot U U₀ x ↔ ∃ y : X, Tendsto (fun t ↦ waveComparison U U₀ t x) atBot (𝓝 y) :=
  Iff.rfl

/-- Backward Møller wave convergence for $(U, U_0)$ is equivalent to forward Møller wave
convergence for the time-reversed pair $(U^{\mathrm{reflect}}, U_0^{\mathrm{reflect}})$. -/
theorem hasWaveLimitAtBot_iff_reflect (U U₀ : StronglyContinuousGroup X) (x : X) :
    HasWaveLimitAtBot U U₀ x ↔ HasWaveLimitAtTop U.reflect U₀.reflect x := by
  simp only [hasWaveLimitAtBot_iff, hasWaveLimitAtTop_iff, ← tendsto_comp_neg_atTop_iff]; simp

/-- The forward Møller wave limit $\Omega_+(U, U_0) x = \lim_{t \to +\infty} U(-t) U_0(t) x$,
totalized via `Filter.limUnder`. -/
noncomputable def waveLimitAtTop (U U₀ : StronglyContinuousGroup X) (x : X) : X :=
  limUnder atTop (fun t ↦ waveComparison U U₀ t x)

/-- The backward Møller wave limit $\Omega_-(U, U_0) x = \lim_{t \to -\infty} U(-t) U_0(t) x$,
totalized via `Filter.limUnder`. -/
noncomputable def waveLimitAtBot (U U₀ : StronglyContinuousGroup X) (x : X) : X :=
  limUnder atBot (fun t ↦ waveComparison U U₀ t x)

/-- Definitional unfolding of `waveLimitAtTop`. -/
theorem waveLimitAtTop_def (U U₀ : StronglyContinuousGroup X) (x : X) :
    waveLimitAtTop U U₀ x = limUnder atTop (fun t ↦ waveComparison U U₀ t x) := rfl

/-- Definitional unfolding of `waveLimitAtBot`. -/
theorem waveLimitAtBot_def (U U₀ : StronglyContinuousGroup X) (x : X) :
    waveLimitAtBot U U₀ x = limUnder atBot (fun t ↦ waveComparison U U₀ t x) := rfl

private lemma map_neg_atTop_real : Filter.map (fun t : ℝ ↦ -t) atTop = atBot :=
  le_antisymm tendsto_neg_atTop_atBot <| calc
    (atBot : Filter ℝ) = Filter.map (fun t : ℝ ↦ -(-t)) atBot := by simp
    _ = Filter.map (fun t : ℝ ↦ -t) (Filter.map (fun t : ℝ ↦ -t) atBot) := Filter.map_map.symm
    _ ≤ Filter.map (fun t : ℝ ↦ -t) atTop := Filter.map_mono tendsto_neg_atBot_atTop

/-- The backward Møller wave limit of $(U, U_0)$ coincides unconditionally with the forward Møller
wave limit of the time-reversed pair $(U^{\mathrm{reflect}}, U_0^{\mathrm{reflect}})$. -/
theorem waveLimitAtBot_eq_reflect (U U₀ : StronglyContinuousGroup X) (x : X) :
    waveLimitAtBot U U₀ x = waveLimitAtTop U.reflect U₀.reflect x := by
  simp only [waveLimitAtBot_def, waveLimitAtTop_def, waveComparison_reflect, Filter.limUnder,
    ← map_neg_atTop_real, Filter.map_map, Function.comp_def]

/-- Time-shift identity $W(t) U_0(s) x = U(s) W(t + s) x$ underlying the intertwining property of
Møller wave operators. -/
theorem waveComparison_apply_group_apply (U U₀ : StronglyContinuousGroup X)
    (t s : ℝ) (x : X) :
    waveComparison U U₀ t (U₀ s x) = U s (waveComparison U U₀ (t + s) x) := by
  calc waveComparison U U₀ t (U₀ s x)
      = U (-t) (U₀ (t + s) x) := by rw [waveComparison_apply, U₀.map_add_apply]
    _ = U s (U (-(t + s)) (U₀ (t + s) x)) := by
        rw [← U.map_add_apply, show s + -(t + s) = -t by ring]
    _ = U s (waveComparison U U₀ (t + s) x) := by rw [waveComparison_apply]

section PairOps

variable {U U₀ : StronglyContinuousGroup X}

/-- If $x$ has a forward wave limit, $t \mapsto U(-t) U_0(t) x$ converges to
`waveLimitAtTop U U₀ x` as $t \to +\infty$. -/
theorem HasWaveLimitAtTop.tendsto {x : X} (hx : HasWaveLimitAtTop U U₀ x) :
    Tendsto (fun t ↦ waveComparison U U₀ t x) atTop (𝓝 (waveLimitAtTop U U₀ x)) :=
  tendsto_nhds_limUnder hx

/-- Uniqueness of the forward wave limit from a filter convergence proof. -/
theorem HasWaveLimitAtTop.waveLimitAtTop_eq {x y : X}
    (hy : Tendsto (fun t ↦ waveComparison U U₀ t x) atTop (𝓝 y)) :
    waveLimitAtTop U U₀ x = y := hy.limUnder_eq

/-- Characterization of the value of `waveLimitAtTop` via filter convergence at $+\infty$ when
the forward wave limit exists. -/
theorem HasWaveLimitAtTop.waveLimitAtTop_eq_iff {x y : X} (hx : HasWaveLimitAtTop U U₀ x) :
    waveLimitAtTop U U₀ x = y ↔ Tendsto (fun t ↦ waveComparison U U₀ t x) atTop (𝓝 y) :=
  Filter.limUnder_eq_iff hx

/-- If $x$ has a backward wave limit, $t \mapsto U(-t) U_0(t) x$ converges to
`waveLimitAtBot U U₀ x` as $t \to -\infty$. -/
theorem HasWaveLimitAtBot.tendsto {x : X} (hx : HasWaveLimitAtBot U U₀ x) :
    Tendsto (fun t ↦ waveComparison U U₀ t x) atBot (𝓝 (waveLimitAtBot U U₀ x)) :=
  tendsto_nhds_limUnder hx

/-- Uniqueness of the backward wave limit from a filter convergence proof. -/
theorem HasWaveLimitAtBot.waveLimitAtBot_eq {x y : X}
    (hy : Tendsto (fun t ↦ waveComparison U U₀ t x) atBot (𝓝 y)) :
    waveLimitAtBot U U₀ x = y := hy.limUnder_eq

/-- Characterization of the value of `waveLimitAtBot` via filter convergence at $-\infty$ when
the backward wave limit exists. -/
theorem HasWaveLimitAtBot.waveLimitAtBot_eq_iff {x y : X} (hx : HasWaveLimitAtBot U U₀ x) :
    waveLimitAtBot U U₀ x = y ↔ Tendsto (fun t ↦ waveComparison U U₀ t x) atBot (𝓝 y) :=
  Filter.limUnder_eq_iff hx

/-- Forward wave convergence is closed under vector addition. -/
theorem HasWaveLimitAtTop.add {x y : X}
    (hx : HasWaveLimitAtTop U U₀ x) (hy : HasWaveLimitAtTop U U₀ y) :
    HasWaveLimitAtTop U U₀ (x + y) :=
  ⟨waveLimitAtTop U U₀ x + waveLimitAtTop U U₀ y, by simpa using hx.tendsto.add hy.tendsto⟩

/-- Additivity of the forward Møller wave limit on its convergence domain. -/
theorem HasWaveLimitAtTop.waveLimitAtTop_add {x y : X}
    (hx : HasWaveLimitAtTop U U₀ x) (hy : HasWaveLimitAtTop U U₀ y) :
    waveLimitAtTop U U₀ (x + y) = waveLimitAtTop U U₀ x + waveLimitAtTop U U₀ y :=
  HasWaveLimitAtTop.waveLimitAtTop_eq (by simpa using hx.tendsto.add hy.tendsto)

/-- Backward wave convergence is closed under vector addition. -/
theorem HasWaveLimitAtBot.add {x y : X}
    (hx : HasWaveLimitAtBot U U₀ x) (hy : HasWaveLimitAtBot U U₀ y) :
    HasWaveLimitAtBot U U₀ (x + y) :=
  (hasWaveLimitAtBot_iff_reflect U U₀ _).mpr (((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).add
    ((hasWaveLimitAtBot_iff_reflect U U₀ y).mp hy))

/-- Additivity of the backward Møller wave limit on its convergence domain. -/
theorem HasWaveLimitAtBot.waveLimitAtBot_add {x y : X}
    (hx : HasWaveLimitAtBot U U₀ x) (hy : HasWaveLimitAtBot U U₀ y) :
    waveLimitAtBot U U₀ (x + y) = waveLimitAtBot U U₀ x + waveLimitAtBot U U₀ y := by
  rw [waveLimitAtBot_eq_reflect, waveLimitAtBot_eq_reflect U U₀ x, waveLimitAtBot_eq_reflect U U₀ y]
  exact ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).waveLimitAtTop_add
    ((hasWaveLimitAtBot_iff_reflect U U₀ y).mp hy)

/-- Forward wave convergence is closed under negation. -/
theorem HasWaveLimitAtTop.neg {x : X} (hx : HasWaveLimitAtTop U U₀ x) :
    HasWaveLimitAtTop U U₀ (-x) := ⟨-waveLimitAtTop U U₀ x, by simpa using hx.tendsto.neg⟩

/-- Compatibility of the forward Møller wave limit with negation. -/
theorem HasWaveLimitAtTop.waveLimitAtTop_neg {x : X} (hx : HasWaveLimitAtTop U U₀ x) :
    waveLimitAtTop U U₀ (-x) = -waveLimitAtTop U U₀ x :=
  HasWaveLimitAtTop.waveLimitAtTop_eq (by simpa using hx.tendsto.neg)

/-- Backward wave convergence is closed under negation. -/
theorem HasWaveLimitAtBot.neg {x : X} (hx : HasWaveLimitAtBot U U₀ x) :
    HasWaveLimitAtBot U U₀ (-x) :=
  (hasWaveLimitAtBot_iff_reflect U U₀ _).mpr ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).neg

/-- Compatibility of the backward Møller wave limit with negation. -/
theorem HasWaveLimitAtBot.waveLimitAtBot_neg {x : X} (hx : HasWaveLimitAtBot U U₀ x) :
    waveLimitAtBot U U₀ (-x) = -waveLimitAtBot U U₀ x := by
  rw [waveLimitAtBot_eq_reflect, waveLimitAtBot_eq_reflect U U₀ x]
  exact ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).waveLimitAtTop_neg

/-- Forward wave convergence is closed under subtraction. -/
theorem HasWaveLimitAtTop.sub {x y : X}
    (hx : HasWaveLimitAtTop U U₀ x) (hy : HasWaveLimitAtTop U U₀ y) :
    HasWaveLimitAtTop U U₀ (x - y) :=
  ⟨waveLimitAtTop U U₀ x - waveLimitAtTop U U₀ y, by simpa using hx.tendsto.sub hy.tendsto⟩

/-- Compatibility of the forward Møller wave limit with subtraction. -/
theorem HasWaveLimitAtTop.waveLimitAtTop_sub {x y : X}
    (hx : HasWaveLimitAtTop U U₀ x) (hy : HasWaveLimitAtTop U U₀ y) :
    waveLimitAtTop U U₀ (x - y) = waveLimitAtTop U U₀ x - waveLimitAtTop U U₀ y :=
  HasWaveLimitAtTop.waveLimitAtTop_eq (by simpa using hx.tendsto.sub hy.tendsto)

/-- Backward wave convergence is closed under subtraction. -/
theorem HasWaveLimitAtBot.sub {x y : X}
    (hx : HasWaveLimitAtBot U U₀ x) (hy : HasWaveLimitAtBot U U₀ y) :
    HasWaveLimitAtBot U U₀ (x - y) :=
  (hasWaveLimitAtBot_iff_reflect U U₀ _).mpr (((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).sub
    ((hasWaveLimitAtBot_iff_reflect U U₀ y).mp hy))

/-- Compatibility of the backward Møller wave limit with subtraction. -/
theorem HasWaveLimitAtBot.waveLimitAtBot_sub {x y : X}
    (hx : HasWaveLimitAtBot U U₀ x) (hy : HasWaveLimitAtBot U U₀ y) :
    waveLimitAtBot U U₀ (x - y) = waveLimitAtBot U U₀ x - waveLimitAtBot U U₀ y := by
  rw [waveLimitAtBot_eq_reflect, waveLimitAtBot_eq_reflect U U₀ x, waveLimitAtBot_eq_reflect U U₀ y]
  exact ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).waveLimitAtTop_sub
    ((hasWaveLimitAtBot_iff_reflect U U₀ y).mp hy)

/-- Forward wave convergence is closed under real scalar multiplication. -/
theorem HasWaveLimitAtTop.smul {x : X} (hx : HasWaveLimitAtTop U U₀ x) (c : ℝ) :
    HasWaveLimitAtTop U U₀ (c • x) :=
  ⟨c • waveLimitAtTop U U₀ x, by simpa using hx.tendsto.const_smul c⟩

/-- Real homogeneity of the forward Møller wave limit on its convergence domain. -/
theorem HasWaveLimitAtTop.waveLimitAtTop_smul {x : X} (hx : HasWaveLimitAtTop U U₀ x) (c : ℝ) :
    waveLimitAtTop U U₀ (c • x) = c • waveLimitAtTop U U₀ x :=
  HasWaveLimitAtTop.waveLimitAtTop_eq (by simpa using hx.tendsto.const_smul c)

/-- Backward wave convergence is closed under real scalar multiplication. -/
theorem HasWaveLimitAtBot.smul {x : X} (hx : HasWaveLimitAtBot U U₀ x) (c : ℝ) :
    HasWaveLimitAtBot U U₀ (c • x) :=
  (hasWaveLimitAtBot_iff_reflect U U₀ _).mpr
    (((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).smul c)

/-- Real homogeneity of the backward Møller wave limit on its convergence domain. -/
theorem HasWaveLimitAtBot.waveLimitAtBot_smul {x : X} (hx : HasWaveLimitAtBot U U₀ x) (c : ℝ) :
    waveLimitAtBot U U₀ (c • x) = c • waveLimitAtBot U U₀ x := by
  rw [waveLimitAtBot_eq_reflect, waveLimitAtBot_eq_reflect U U₀ x]
  exact ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).waveLimitAtTop_smul c

private lemma tendsto_waveComparison_group_apply {x : X} (hx : HasWaveLimitAtTop U U₀ x) (s : ℝ) :
    Tendsto (fun t ↦ waveComparison U U₀ t (U₀ s x)) atTop (𝓝 (U s (waveLimitAtTop U U₀ x))) :=
  (((U s).continuous.tendsto _).comp
    (hx.tendsto.comp (tendsto_atTop_add_const_right atTop s tendsto_id))).congr
    fun t ↦ (waveComparison_apply_group_apply U U₀ t s x).symm

/-- The forward wave convergence domain is invariant under the free evolution $U_0(s)$. -/
theorem HasWaveLimitAtTop.map_group {x : X} (hx : HasWaveLimitAtTop U U₀ x) (s : ℝ) :
    HasWaveLimitAtTop U U₀ (U₀ s x) :=
  ⟨U s (waveLimitAtTop U U₀ x), tendsto_waveComparison_group_apply hx s⟩

/-- **Intertwining theorem (forward wave limit)**: on the forward wave convergence domain,
$\Omega_+(U, U_0) U_0(s) x = U(s) \Omega_+(U, U_0) x$ for every $s \in \mathbb{R}$. -/
theorem HasWaveLimitAtTop.waveLimitAtTop_apply_group {x : X}
    (hx : HasWaveLimitAtTop U U₀ x) (s : ℝ) :
    waveLimitAtTop U U₀ (U₀ s x) = U s (waveLimitAtTop U U₀ x) :=
  HasWaveLimitAtTop.waveLimitAtTop_eq (tendsto_waveComparison_group_apply hx s)

/-- The backward wave convergence domain is invariant under the free evolution $U_0(s)$. -/
theorem HasWaveLimitAtBot.map_group {x : X} (hx : HasWaveLimitAtBot U U₀ x) (s : ℝ) :
    HasWaveLimitAtBot U U₀ (U₀ s x) := by
  rw [hasWaveLimitAtBot_iff_reflect]
  simpa only [U₀.reflect_apply, neg_neg] using
    ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).map_group (-s)

/-- **Intertwining theorem (backward wave limit)**: on the backward wave convergence domain,
$\Omega_-(U, U_0) U_0(s) x = U(s) \Omega_-(U, U_0) x$ for every $s \in \mathbb{R}$. -/
theorem HasWaveLimitAtBot.waveLimitAtBot_apply_group {x : X}
    (hx : HasWaveLimitAtBot U U₀ x) (s : ℝ) :
    waveLimitAtBot U U₀ (U₀ s x) = U s (waveLimitAtBot U U₀ x) := by
  rw [waveLimitAtBot_eq_reflect, waveLimitAtBot_eq_reflect U U₀ x]
  simpa only [U.reflect_apply, U₀.reflect_apply, neg_neg] using
    ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).waveLimitAtTop_apply_group (-s)

end PairOps

/-- Every vector $x \in X$ has a forward wave limit when comparing $U$ with itself. -/
@[simp]
theorem hasWaveLimitAtTop_self (U : StronglyContinuousGroup X) (x : X) :
    HasWaveLimitAtTop U U x := ⟨x, by simp⟩

/-- The forward Møller wave limit of a group with itself is the identity map. -/
@[simp]
theorem waveLimitAtTop_self (U : StronglyContinuousGroup X) (x : X) :
    waveLimitAtTop U U x = x := HasWaveLimitAtTop.waveLimitAtTop_eq (by simp)

/-- Every vector $x \in X$ has a backward wave limit when comparing $U$ with itself. -/
@[simp]
theorem hasWaveLimitAtBot_self (U : StronglyContinuousGroup X) (x : X) :
    HasWaveLimitAtBot U U x :=
  (hasWaveLimitAtBot_iff_reflect U U x).mpr (hasWaveLimitAtTop_self U.reflect x)

/-- The backward Møller wave limit of a group with itself is the identity map. -/
@[simp]
theorem waveLimitAtBot_self (U : StronglyContinuousGroup X) (x : X) :
    waveLimitAtBot U U x = x := by rw [waveLimitAtBot_eq_reflect, waveLimitAtTop_self]

/-- The zero vector always lies in the forward Møller wave convergence domain. -/
@[simp]
theorem hasWaveLimitAtTop_zero (U U₀ : StronglyContinuousGroup X) :
    HasWaveLimitAtTop U U₀ 0 := ⟨0, by simp⟩

/-- The forward Møller wave limit sends $0$ to $0$. -/
@[simp]
theorem waveLimitAtTop_zero (U U₀ : StronglyContinuousGroup X) :
    waveLimitAtTop U U₀ 0 = 0 := HasWaveLimitAtTop.waveLimitAtTop_eq (by simp)

/-- The zero vector always lies in the backward Møller wave convergence domain. -/
@[simp]
theorem hasWaveLimitAtBot_zero (U U₀ : StronglyContinuousGroup X) :
    HasWaveLimitAtBot U U₀ 0 :=
  (hasWaveLimitAtBot_iff_reflect U U₀ 0).mpr (hasWaveLimitAtTop_zero U.reflect U₀.reflect)

/-- The backward Møller wave limit sends $0$ to $0$. -/
@[simp]
theorem waveLimitAtBot_zero (U U₀ : StronglyContinuousGroup X) :
    waveLimitAtBot U U₀ 0 = 0 := by rw [waveLimitAtBot_eq_reflect, waveLimitAtTop_zero]

end RealNormedSpace

end TauCeti.Semigroups.StronglyContinuousGroup

end
