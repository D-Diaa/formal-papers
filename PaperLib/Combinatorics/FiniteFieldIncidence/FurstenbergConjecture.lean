module

public import PaperLib.Combinatorics.FiniteFieldIncidence.FurstenbergSet
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Data.Nat.Prime.Infinite

/-!
# The Two-Dimensional Prime-Field Furstenberg Conjecture and $\mathbb{F}_{p^2}$ Obstruction

This module defines the two-dimensional prime-field Furstenberg exponent
`primeFurstenbergIndex2D`, the full boundary-extended two-dimensional index `furstenbergIndex2D`,
and the canonical open conjecture `PrimeFieldFurstenbergConjecture2D : Prop`, together with:

- Equivalence between the general density parameter $\lambda \in (0, 1]$ form, the
  $\lambda = 1$ normalization (`primeFieldFurstenbergConjecture2D_iff_lam_one`), and the
  asymptotic $p \ge p_0$ form (`primeFieldFurstenbergConjecture2D_iff_eventually`).
- Unconditional Lean proofs with standard axioms for the boundary cases $s = 0$
  (`IsAffineFurstenbergSet.ncard_ge_s_zero`) and $t = 0$
  (`IsAffineFurstenbergSet.ncard_ge_t_zero`), full admissibility extension on $[0, 1] \times [0, 2]$
  (`PrimeFieldFurstenbergConjecture2D.bound_of_mem_Icc`), and grid-discretized uniform-constant
  bound (`PrimeFieldFurstenbergConjecture2D.exists_uniform_grid_bound`).
- Unconditional refutation of the two-dimensional conjecture over the quadratic extension
  $\mathbb{F}_{p^2} = \mathrm{GaloisField}\ p\ 2$ via the $\mathbb{F}_p$-rational line-and-point
  subconfiguration (`exists_not_furstenberg2D_bound_galoisField`), plus a concrete $\mathbb{F}_2$
  witness (`exists_isAffineFurstenbergSet_zmod_two_fin_two`).

## Main declarations

- `PrimeFieldFurstenberg.primeFurstenbergIndex2D`,
  `PrimeFieldFurstenberg.primeFurstenbergIndex2D_def`,
  `PrimeFieldFurstenberg.furstenbergIndex2D`,
  `PrimeFieldFurstenberg.furstenbergIndex2D_def`,
  `PrimeFieldFurstenberg.furstenbergIndex2D_mono_left`,
  `PrimeFieldFurstenberg.furstenbergIndex2D_mono_right`.
- `PrimeFieldFurstenberg.PrimeFieldFurstenbergConjecture2D`,
  `PrimeFieldFurstenberg.primeFieldFurstenbergConjecture2D_def`,
  `PrimeFieldFurstenberg.primeFieldFurstenbergConjecture2D_iff`,
  `PrimeFieldFurstenberg.primeFieldFurstenbergConjecture2D_iff_lam_one`,
  `PrimeFieldFurstenberg.primeFieldFurstenbergConjecture2D_iff_eventually`.
- `PrimeFieldFurstenberg.IsAffineFurstenbergSet.ncard_ge_s_zero`,
  `PrimeFieldFurstenberg.IsAffineFurstenbergSet.ncard_ge_t_zero`,
  `PrimeFieldFurstenberg.PrimeFieldFurstenbergConjecture2D.bound_of_mem_Icc`,
  `PrimeFieldFurstenberg.PrimeFieldFurstenbergConjecture2D.exists_uniform_grid_bound`.
- `PrimeFieldFurstenberg.exists_not_furstenberg2D_bound_galoisField`,
  `PrimeFieldFurstenberg.exists_isAffineFurstenbergSet_zmod_two_fin_two`.
-/

@[expose] public section

namespace PrimeFieldFurstenberg

open LinearAlgebra

section Index2D

/-- Two-dimensional prime-field Furstenberg exponent
$\min(s + t, \frac{3}{2}s + \frac{1}{2}t, s + 1)$ for $(s, t) \in (0, 1] \times (0, 2]$. -/
noncomputable def primeFurstenbergIndex2D (s t : ℝ) : ℝ :=
  min (s + t) (min ((3 / 2 : ℝ) * s + (1 / 2 : ℝ) * t) (s + 1))

/-- Definitional unfolding of `primeFurstenbergIndex2D`. -/
theorem primeFurstenbergIndex2D_def (s t : ℝ) :
    primeFurstenbergIndex2D s t =
      min (s + t) (min ((3 / 2 : ℝ) * s + (1 / 2 : ℝ) * t) (s + 1)) :=
  rfl

/-- Upper bound `primeFurstenbergIndex2D s t ≤ s + t`. -/
theorem primeFurstenbergIndex2D_le_add (s t : ℝ) :
    primeFurstenbergIndex2D s t ≤ s + t :=
  min_le_left _ _

/-- Upper bound `primeFurstenbergIndex2D s t ≤ (3 / 2) * s + (1 / 2) * t`. -/
theorem primeFurstenbergIndex2D_le_three_halves (s t : ℝ) :
    primeFurstenbergIndex2D s t ≤ (3 / 2 : ℝ) * s + (1 / 2 : ℝ) * t :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- Upper bound `primeFurstenbergIndex2D s t ≤ s + 1`. -/
theorem primeFurstenbergIndex2D_le_add_one (s t : ℝ) :
    primeFurstenbergIndex2D s t ≤ s + 1 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Concrete evaluation at $(s, t) = (1 / 2, 1)$:
`primeFurstenbergIndex2D (1 / 2) 1 = 5 / 4`. -/
theorem primeFurstenbergIndex2D_half_one :
    primeFurstenbergIndex2D (1 / 2) 1 = 5 / 4 := by
  rw [primeFurstenbergIndex2D_def]
  norm_num

/-- Monotonicity of `primeFurstenbergIndex2D` in $s$. -/
theorem primeFurstenbergIndex2D_mono_left {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (t : ℝ) :
    primeFurstenbergIndex2D s₁ t ≤ primeFurstenbergIndex2D s₂ t := by
  rw [primeFurstenbergIndex2D_def, primeFurstenbergIndex2D_def]
  refine le_min ?_ (le_min ?_ ?_)
  · exact (min_le_left _ _).trans (by linarith)
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)

/-- Monotonicity of `primeFurstenbergIndex2D` in $t$. -/
theorem primeFurstenbergIndex2D_mono_right (s : ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    primeFurstenbergIndex2D s t₁ ≤ primeFurstenbergIndex2D s t₂ := by
  rw [primeFurstenbergIndex2D_def, primeFurstenbergIndex2D_def]
  refine le_min ?_ (le_min ?_ ?_)
  · exact (min_le_left _ _).trans (by linarith)
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans le_rfl

/-- Lipschitz bound for `primeFurstenbergIndex2D` under downward perturbations: for $s' \le s$ and
$t' \le t$,
`primeFurstenbergIndex2D s t - primeFurstenbergIndex2D s' t' ≤ (3 / 2) * (s - s') + (t - t')`. -/
theorem primeFurstenbergIndex2D_sub_le {s s' t t' : ℝ} (hs : s' ≤ s) (ht : t' ≤ t) :
    primeFurstenbergIndex2D s t - primeFurstenbergIndex2D s' t' ≤
      (3 / 2 : ℝ) * (s - s') + (t - t') := by
  have h1 : primeFurstenbergIndex2D s t ≤ s + t := primeFurstenbergIndex2D_le_add s t
  have h2 : primeFurstenbergIndex2D s t ≤ (3 / 2 : ℝ) * s + (1 / 2 : ℝ) * t :=
    primeFurstenbergIndex2D_le_three_halves s t
  have h3 : primeFurstenbergIndex2D s t ≤ s + 1 := primeFurstenbergIndex2D_le_add_one s t
  rw [sub_le_iff_le_add, primeFurstenbergIndex2D_def s' t', add_min, add_min]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

/-- Boundary-extended two-dimensional prime-field Furstenberg index on $[0, 1] \times [0, 2]$,
matching $\mathbb{F}(s, t; 2, 1)$ at both $s = 0$ and $s > 0$. -/
noncomputable def furstenbergIndex2D (s t : ℝ) : ℝ :=
  if s ≤ 0 then max 0 (t - 1) else primeFurstenbergIndex2D s t

/-- Definitional unfolding of `furstenbergIndex2D`. -/
theorem furstenbergIndex2D_def (s t : ℝ) :
    furstenbergIndex2D s t =
      if s ≤ 0 then max 0 (t - 1) else primeFurstenbergIndex2D s t :=
  rfl

/-- At $s = 0$, `furstenbergIndex2D 0 t = max 0 (t - 1)`. -/
@[simp]
theorem furstenbergIndex2D_zero (t : ℝ) :
    furstenbergIndex2D 0 t = max 0 (t - 1) := by
  simp [furstenbergIndex2D]

/-- For $0 < s$, `furstenbergIndex2D s t = primeFurstenbergIndex2D s t`. -/
@[simp]
theorem furstenbergIndex2D_of_pos {s : ℝ} (hs : 0 < s) (t : ℝ) :
    furstenbergIndex2D s t = primeFurstenbergIndex2D s t := by
  simp [furstenbergIndex2D, not_le.mpr hs]

/-- At $t = 0$ and $0 \le s$, `furstenbergIndex2D s 0 = s`. -/
@[simp]
theorem furstenbergIndex2D_zero_right {s : ℝ} (hs : 0 ≤ s) :
    furstenbergIndex2D s 0 = s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rw [furstenbergIndex2D_of_pos hs_pos, primeFurstenbergIndex2D_def, add_zero]
    exact min_eq_left (le_min (by linarith) (by linarith))

/-- Monotonicity of `furstenbergIndex2D` in $s$ on $[0, \infty) \times [0, 2]$. -/
theorem furstenbergIndex2D_mono_left {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2) :
    furstenbergIndex2D s₁ t ≤ furstenbergIndex2D s₂ t := by
  rcases le_or_gt s₁ 0 with hs1_le | hs1_pos
  · have hs1_0 : s₁ = 0 := le_antisymm hs1_le hs₁
    subst hs1_0
    rcases le_or_gt s₂ 0 with hs2_le | hs2_pos
    · simp [furstenbergIndex2D, hs2_le]
    · rw [furstenbergIndex2D_zero, furstenbergIndex2D_of_pos hs2_pos, primeFurstenbergIndex2D_def]
      refine max_le ?_ ?_
      · exact le_min (by linarith) (le_min (by linarith) (by linarith))
      · exact le_min (by linarith) (le_min (by linarith) (by linarith))
  · have hs2_pos : 0 < s₂ := hs1_pos.trans_le hs
    rw [furstenbergIndex2D_of_pos hs1_pos, furstenbergIndex2D_of_pos hs2_pos]
    exact primeFurstenbergIndex2D_mono_left hs t

/-- Monotonicity of `furstenbergIndex2D` in $t$. -/
theorem furstenbergIndex2D_mono_right (s : ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    furstenbergIndex2D s t₁ ≤ furstenbergIndex2D s t₂ := by
  by_cases hs : s ≤ 0
  · simp only [furstenbergIndex2D, hs, ↓reduceIte]
    exact max_le_max le_rfl (sub_le_sub_right ht 1)
  · rw [furstenbergIndex2D_of_pos (lt_of_not_ge hs), furstenbergIndex2D_of_pos (lt_of_not_ge hs)]
    exact primeFurstenbergIndex2D_mono_right s ht

/-- Joint monotonicity of `furstenbergIndex2D` when $0 \le s_1 \le s_2$, $t_1 \le t_2$, and
$0 \le t_2 \le 2$. -/
theorem furstenbergIndex2D_mono {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂)
    (ht : t₁ ≤ t₂) (ht₀ : 0 ≤ t₂) (ht₂ : t₂ ≤ 2) :
    furstenbergIndex2D s₁ t₁ ≤ furstenbergIndex2D s₂ t₂ :=
  (furstenbergIndex2D_mono_right s₁ ht).trans (furstenbergIndex2D_mono_left hs₁ hs ht₀ ht₂)

end Index2D

section ConjectureDef

/-- **Two-Dimensional Prime-Field Furstenberg Conjecture**: for every
$(s, t) \in (0, 1] \times (0, 2]$, every $\lambda \in (0, 1]$, and every $\varepsilon > 0$, there
exists a constant $c > 0$ (independent of $p$) such that every $(s, t; 1; \lambda)$-affine
Furstenberg set $E \subseteq \mathbb{F}_p^2$ over a prime field $\mathbb{F}_p = \mathrm{ZMod}\ p$
satisfies $c \cdot p^{\min(s + t, \frac{3}{2}s + \frac{1}{2}t, s + 1) - \varepsilon} \le |E|$. -/
def PrimeFieldFurstenbergConjecture2D : Prop :=
  ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 2,
    ∀ lam ∈ Set.Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
      ∃ c > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (E : Set (Fin 2 → ZMod p)),
        IsAffineFurstenbergSet (ZMod p) 1 s t lam E →
          c * (p : ℝ) ^ (primeFurstenbergIndex2D s t - ε) ≤ (E.ncard : ℝ)

/-- Definitional unfolding of `PrimeFieldFurstenbergConjecture2D`. -/
theorem primeFieldFurstenbergConjecture2D_def :
    PrimeFieldFurstenbergConjecture2D =
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 2,
        ∀ lam ∈ Set.Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
          ∃ c > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (E : Set (Fin 2 → ZMod p)),
            IsAffineFurstenbergSet (ZMod p) 1 s t lam E →
              c * (p : ℝ) ^ (primeFurstenbergIndex2D s t - ε) ≤ (E.ncard : ℝ)) :=
  rfl

/-- Equivalence characterization of `PrimeFieldFurstenbergConjecture2D`. -/
theorem primeFieldFurstenbergConjecture2D_iff :
    PrimeFieldFurstenbergConjecture2D ↔
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 2,
        ∀ lam ∈ Set.Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
          ∃ c > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (E : Set (Fin 2 → ZMod p)),
            IsAffineFurstenbergSet (ZMod p) 1 s t lam E →
              c * (p : ℝ) ^ (primeFurstenbergIndex2D s t - ε) ≤ (E.ncard : ℝ) :=
  Iff.rfl

end ConjectureDef

section UnconditionalBoundaryBounds

/-- Unconditional $s = 0$ Furstenberg lower bound over any finite division ring $K$ of cardinality
$q = |K|$: when $k \le \dim_K V$ and $0 \le t$, every $(0, t; k; \lambda)$-affine Furstenberg set
$E \subseteq P$ satisfies
$\min(1, \lambda^2 / e^2) \cdot q^{\max(0, t - k(\dim_K V - k))} \le |E|$. -/
theorem IsAffineFurstenbergSet.ncard_ge_s_zero {K : Type*} [DivisionRing K] [Finite K]
    {k : ℕ} {t lam : ℝ} {V P : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V P] {E : Set P} (hk : k ≤ Module.finrank K V)
    (hE : IsAffineFurstenbergSet K k 0 t lam E) :
    min (1 : ℝ) (lam ^ 2 / Real.exp 2) *
        (Nat.card K : ℝ) ^ max (0 : ℝ) (t - (k * (Module.finrank K V - k) : ℕ)) ≤
      (E.ncard : ℝ) := by
  have h1 : (1 : ℝ) ≤ (E.ncard : ℝ) := hE.one_le_ncard
  have h2 := hE.ncard_ge_incidence hk
  rw [zero_add] at h2
  rcases le_total (t - (k * (Module.finrank K V - k) : ℕ)) 0 with hle | hge
  · rw [max_eq_left hle, Real.rpow_zero, mul_one]
    exact (min_le_left _ _).trans h1
  · rw [max_eq_right hge]
    have hcoeff : min (1 : ℝ) (lam ^ 2 / Real.exp 2) ≤ lam ^ 2 / Real.exp 2 := min_le_right _ _
    have hqpos : (0 : ℝ) < (Nat.card K : ℝ) := by
      exact_mod_cast (zero_lt_one.trans (Finite.one_lt_card : 1 < Nat.card K))
    exact (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_pos_of_pos hqpos _).le).trans h2

/-- Unconditional $t = 0$ Furstenberg lower bound over any finite division ring $K$ of cardinality
$q = |K|$: every $(s, 0; k; \lambda)$-affine Furstenberg set $E \subseteq P$ satisfies
$\lambda q^s \le |E|$. -/
theorem IsAffineFurstenbergSet.ncard_ge_t_zero {K : Type*} [DivisionRing K] [Finite K]
    {k : ℕ} {s lam : ℝ} {V P : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V P] {E : Set P} (hE : IsAffineFurstenbergSet K k s 0 lam E) :
    lam * (Nat.card K : ℝ) ^ s ≤ (E.ncard : ℝ) :=
  hE.ncard_ge_of_s_nonneg

end UnconditionalBoundaryBounds

section EquivalencesAndUniformBounds

private lemma eventually_pow_ge_inv {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ∃ p₀ : ℕ, ∀ (p : ℕ), p₀ ≤ p → (1 : ℝ) ≤ lam * (p : ℝ) ^ δ := by
  refine ⟨Nat.ceil (lam⁻¹ ^ (1 / δ)) + 1, fun p hp ↦ ?_⟩
  have hceil : lam⁻¹ ^ (1 / δ) ≤ (p : ℝ) := by
    have hle : (Nat.ceil (lam⁻¹ ^ (1 / δ)) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.le_of_succ_le hp)
    exact (Nat.le_ceil _).trans hle
  have hpow : (lam⁻¹ ^ (1 / δ)) ^ δ ≤ (p : ℝ) ^ δ :=
    Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hlam.le) _) hceil hδ.le
  rw [← Real.rpow_mul (inv_nonneg.mpr hlam.le), one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  exact (div_le_iff₀' hlam).mp (by simpa [div_eq_inv_mul] using hpow)

/-- Equivalence between `PrimeFieldFurstenbergConjecture2D` (for all $\lambda \in (0, 1]$) and its
$\lambda = 1$ specialization. -/
theorem primeFieldFurstenbergConjecture2D_iff_lam_one :
    PrimeFieldFurstenbergConjecture2D ↔
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 2, ∀ ε > (0 : ℝ),
        ∃ c > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (E : Set (Fin 2 → ZMod p)),
          IsAffineFurstenbergSet (ZMod p) 1 s t 1 E →
            c * (p : ℝ) ^ (primeFurstenbergIndex2D s t - ε) ≤ (E.ncard : ℝ) := by
  constructor
  · intro h s hs t ht ε hε
    exact h s hs t ht 1 ⟨zero_lt_one, le_rfl⟩ ε hε
  · intro h1 s hs t ht lam hlam ε hε
    let δ : ℝ := min (s / 2) (min (t / 2) (ε / 6))
    have hδpos : 0 < δ := lt_min (half_pos hs.1) (lt_min (half_pos ht.1) (by positivity))
    have hs'_mem : s - δ ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by linarith [min_le_left (s / 2) (min (t / 2) (ε / 6)), hs.1],
       by linarith [hs.2]⟩
    have ht'_mem : t - δ ∈ Set.Ioc (0 : ℝ) 2 :=
      ⟨by linarith [(min_le_right (s / 2) (min (t / 2) (ε / 6))).trans (min_le_left _ _), ht.1],
       by linarith [ht.2]⟩
    obtain ⟨c₁, hc₁, hbound⟩ := h1 (s - δ) hs'_mem (t - δ) ht'_mem (ε / 3) (by positivity)
    obtain ⟨p₀, hp₀⟩ := eventually_pow_ge_inv hlam.1 hδpos
    let c₀ : ℝ := min c₁ ((max (p₀ : ℝ) 1) ^ (-2 : ℝ))
    have hc₀_pos : 0 < c₀ := lt_min hc₁ (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨c₀, hc₀_pos, fun p _ E hE ↦ ?_⟩
    by_cases hp : p₀ ≤ p
    · have hE1 : IsAffineFurstenbergSet (ZMod p) 1 (s - δ) (t - δ) 1 E := by
        rcases hE with ⟨_, _, Vfam, Y, hVcard, hY, hEq⟩
        have hpδ : (1 : ℝ) ≤ lam * (p : ℝ) ^ δ := hp₀ p hp
        have hqpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Fact.out (p := Nat.Prime p) |>.pos
        have hqcard : (Nat.card (ZMod p) : ℝ) = (p : ℝ) := by
          rw [Nat.card_eq_fintype_card, ZMod.card]
        refine ⟨zero_lt_one, le_rfl, Vfam, Y, ?_, fun A hA ↦ ⟨(hY A hA).1, ?_⟩, hEq⟩
        · rw [hqcard, one_mul]
          rw [hqcard] at hVcard
          calc (p : ℝ) ^ (t - δ)
              ≤ (lam * (p : ℝ) ^ δ) * (p : ℝ) ^ (t - δ) :=
                le_mul_of_one_le_left (Real.rpow_pos_of_pos hqpos _).le hpδ
            _ = lam * ((p : ℝ) ^ δ * (p : ℝ) ^ (t - δ)) := by ring
            _ = lam * (p : ℝ) ^ t := by
                rw [← Real.rpow_add hqpos]
                ring_nf
            _ ≤ (Vfam.ncard : ℝ) := hVcard
        · rw [hqcard, one_mul]
          have hYA := (hY A hA).2
          rw [hqcard] at hYA
          calc (p : ℝ) ^ (s - δ)
              ≤ (lam * (p : ℝ) ^ δ) * (p : ℝ) ^ (s - δ) :=
                le_mul_of_one_le_left (Real.rpow_pos_of_pos hqpos _).le hpδ
            _ = lam * ((p : ℝ) ^ δ * (p : ℝ) ^ (s - δ)) := by ring
            _ = lam * (p : ℝ) ^ s := by
                rw [← Real.rpow_add hqpos]
                ring_nf
            _ ≤ ((Y A).ncard : ℝ) := hYA
      have hbd := hbound p E hE1
      have hlip :
          primeFurstenbergIndex2D s t - ε ≤ primeFurstenbergIndex2D (s - δ) (t - δ) - ε / 3 := by
        have hdiff := primeFurstenbergIndex2D_sub_le (s := s) (s' := s - δ)
          (t := t) (t' := t - δ) (by linarith) (by linarith)
        have hδ_le : δ ≤ ε / 6 :=
          (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Fact.out (p := Nat.Prime p)).one_lt.le
      have hpow : (p : ℝ) ^ (primeFurstenbergIndex2D s t - ε) ≤
          (p : ℝ) ^ (primeFurstenbergIndex2D (s - δ) (t - δ) - ε / 3) :=
        Real.rpow_le_rpow_of_exponent_le hp1 hlip
      have hc0_le : c₀ ≤ c₁ := min_le_left _ _
      have hmul := mul_le_mul hc0_le hpow (Real.rpow_pos_of_pos (by positivity) _).le hc₁.le
      exact hmul.trans hbd
    · have hp_lt : (p : ℝ) ≤ max (p₀ : ℝ) 1 :=
        (by exact_mod_cast (Nat.lt_of_not_ge hp).le : (p : ℝ) ≤ (p₀ : ℝ)).trans (le_max_left _ _)
      have hidx_le : primeFurstenbergIndex2D s t - ε ≤ 2 := by
        have h1 := primeFurstenbergIndex2D_le_add_one s t
        linarith [hs.2]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Fact.out (p := Nat.Prime p)).pos
      have hpow1 : (p : ℝ) ^ (primeFurstenbergIndex2D s t - ε) ≤ (p : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (Fact.out (p := Nat.Prime p)).one_lt.le) hidx_le
      have hpow2 : (p : ℝ) ^ (2 : ℝ) ≤ (max (p₀ : ℝ) 1) ^ (2 : ℝ) :=
        Real.rpow_le_rpow hp_pos.le hp_lt (by norm_num)
      have hc0_le : c₀ ≤ (max (p₀ : ℝ) 1) ^ (-2 : ℝ) := min_le_right _ _
      calc c₀ * (p : ℝ) ^ (primeFurstenbergIndex2D s t - ε)
          ≤ (max (p₀ : ℝ) 1) ^ (-2 : ℝ) * (max (p₀ : ℝ) 1) ^ (2 : ℝ) :=
            mul_le_mul hc0_le (hpow1.trans hpow2)
              (Real.rpow_pos_of_pos hp_pos _).le (Real.rpow_pos_of_pos (by positivity) _).le
        _ = 1 := by
            rw [← Real.rpow_add (by positivity)]
            norm_num
        _ ≤ (E.ncard : ℝ) := hE.one_le_ncard

/-- Equivalence between `PrimeFieldFurstenbergConjecture2D` and its asymptotic version holding for
sufficiently large primes $p \ge p_0$. -/
theorem primeFieldFurstenbergConjecture2D_iff_eventually :
    PrimeFieldFurstenbergConjecture2D ↔
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 2,
        ∀ lam ∈ Set.Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
          ∃ (c : ℝ) (p₀ : ℕ), 0 < c ∧
            ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
              ∀ E : Set (Fin 2 → ZMod p),
                IsAffineFurstenbergSet (ZMod p) 1 s t lam E →
                  c * (p : ℝ) ^ (primeFurstenbergIndex2D s t - ε) ≤ (E.ncard : ℝ) := by
  constructor
  · intro h s hs t ht lam hlam ε hε
    obtain ⟨c, hc, hb⟩ := h s hs t ht lam hlam ε hε
    exact ⟨c, 2, hc, fun p _ _ E hE ↦ hb p E hE⟩
  · intro h s hs t ht lam hlam ε hε
    obtain ⟨c, p₀, hc, hb⟩ := h s hs t ht lam hlam ε hε
    let c₀ : ℝ := min c ((max (p₀ : ℝ) 1) ^ (-2 : ℝ))
    have hc₀ : 0 < c₀ := lt_min hc (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨c₀, hc₀, fun p _ E hE ↦ ?_⟩
    by_cases hp : p₀ ≤ p
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out (p := Nat.Prime p)).pos) _).le).trans
        (hb p hp E hE)
    · have hp_lt : (p : ℝ) ≤ max (p₀ : ℝ) 1 :=
        (by exact_mod_cast (Nat.lt_of_not_ge hp).le : (p : ℝ) ≤ (p₀ : ℝ)).trans (le_max_left _ _)
      have hp_pos : (0 : ℝ) < (p : ℝ) :=
        by exact_mod_cast (Fact.out (p := Nat.Prime p)).pos
      have hidx_le : primeFurstenbergIndex2D s t - ε ≤ 2 := by
        have h1 := primeFurstenbergIndex2D_le_add_one s t
        linarith [hs.2]
      have hpow1 : (p : ℝ) ^ (primeFurstenbergIndex2D s t - ε) ≤ (max (p₀ : ℝ) 1) ^ (2 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (Fact.out (p := Nat.Prime p)).one_lt.le) hidx_le).trans
          (Real.rpow_le_rpow hp_pos.le hp_lt (by norm_num))
      calc c₀ * (p : ℝ) ^ (primeFurstenbergIndex2D s t - ε)
          ≤ (max (p₀ : ℝ) 1) ^ (-2 : ℝ) * (max (p₀ : ℝ) 1) ^ (2 : ℝ) :=
            mul_le_mul (min_le_right _ _) hpow1
              (Real.rpow_pos_of_pos hp_pos _).le (Real.rpow_pos_of_pos (by positivity) _).le
        _ = 1 := by
            rw [← Real.rpow_add (by positivity)]
            norm_num
        _ ≤ (E.ncard : ℝ) := hE.one_le_ncard

/-- Full $[0, 1] \times [0, 2]$ conditional lower bound for arbitrary $\lambda \in (0, 1]$,
combining `PrimeFieldFurstenbergConjecture2D` on $(0, 1] \times (0, 2]$ with the unconditional
$s = 0$ and $t = 0$ bounds. -/
theorem PrimeFieldFurstenbergConjecture2D.bound_of_mem_Icc
    (hconj : PrimeFieldFurstenbergConjecture2D)
    {s t lam ε : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (E : Set (Fin 2 → ZMod p)),
      IsAffineFurstenbergSet (ZMod p) 1 s t lam E →
        c * (p : ℝ) ^ (furstenbergIndex2D s t - ε) ≤ (E.ncard : ℝ) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · refine ⟨min 1 (lam ^ 2 / Real.exp 2), lt_min zero_lt_one
      (div_pos (sq_pos_of_pos hlam.1) (Real.exp_pos 2)), fun p _ E hE ↦ ?_⟩
    have hbd := hE.ncard_ge_s_zero (by rw [Module.finrank_fin_fun]; decide)
    rw [Module.finrank_fin_fun, Nat.card_eq_fintype_card, ZMod.card] at hbd
    have hp1 : (1 : ℝ) ≤ (p : ℝ) :=
      by exact_mod_cast (Fact.out (p := Nat.Prime p)).one_lt.le
    have hpow : (p : ℝ) ^ (furstenbergIndex2D 0 t - ε) ≤
        (p : ℝ) ^ max (0 : ℝ) (t - (1 * (2 - 1) : ℕ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      rw [furstenbergIndex2D_zero]
      simp only [Nat.reduceSub, mul_one, Nat.cast_one]
      linarith
    exact (mul_le_mul_of_nonneg_left hpow
      (le_min zero_le_one (div_nonneg (sq_nonneg _) (Real.exp_pos 2).le))).trans hbd
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · refine ⟨lam, hlam.1, fun p _ E hE ↦ ?_⟩
      have hbd := hE.ncard_ge_t_zero
      rw [Nat.card_eq_fintype_card, ZMod.card] at hbd
      have hp1 : (1 : ℝ) ≤ (p : ℝ) :=
        by exact_mod_cast (Fact.out (p := Nat.Prime p)).one_lt.le
      have hpow : (p : ℝ) ^ (furstenbergIndex2D s 0 - ε) ≤ (p : ℝ) ^ s := by
        refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
        rw [furstenbergIndex2D_zero_right hs.1]
        linarith
      exact (mul_le_mul_of_nonneg_left hpow hlam.1.le).trans hbd
    · obtain ⟨c, hc, hbd⟩ := hconj s ⟨hs_pos, hs.2⟩ t ⟨ht_pos, ht.2⟩ lam hlam ε hε
      refine ⟨c, hc, fun p _ E hE ↦ ?_⟩
      simpa [furstenbergIndex2D_of_pos hs_pos] using hbd p E hE

private lemma grid_point_bounds {B x η δ : ℝ} (hB : 0 ≤ B) (hx0 : 0 ≤ x) (hxB : x ≤ B)
    (hδ : 0 < δ) (hηδ : η = 2 * δ) :
    let idx : ℕ := if x < η then 0 else Nat.floor (x / δ) - 1
    idx ≤ Nat.floor (B / δ) + 1 ∧
      min B ((idx : ℝ) * δ) ≤ x ∧ max 0 (x - η) ≤ min B ((idx : ℝ) * δ) := by
  intro idx
  by_cases hlt : x < η
  · simp only [idx, hlt, ↓reduceIte, Nat.cast_zero, zero_mul, min_eq_right hB]
    exact ⟨Nat.zero_le _, hx0, max_le le_rfl (sub_nonpos.mpr hlt.le)⟩
  · have hge : η ≤ x := le_of_not_gt hlt
    simp only [idx, hlt, ↓reduceIte]
    have hfl_mono : Nat.floor (x / δ) ≤ Nat.floor (B / δ) :=
      Nat.floor_mono (div_le_div_of_nonneg_right hxB hδ.le)
    have h2le : 2 ≤ Nat.floor (x / δ) := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hδ]
      norm_num
      linarith [hge, hηδ]
    have h1le : 1 ≤ Nat.floor (x / δ) := by omega
    have hfl_le : (Nat.floor (x / δ) : ℝ) ≤ x / δ := Nat.floor_le (div_nonneg hx0 hδ.le)
    have hlt_fl : x / δ < (Nat.floor (x / δ) : ℝ) + 1 := Nat.lt_floor_add_one (x / δ)
    have hcast : ((Nat.floor (x / δ) - 1 : ℕ) : ℝ) = (Nat.floor (x / δ) : ℝ) - 1 := by
      rw [Nat.cast_sub h1le, Nat.cast_one]
    rw [hcast]
    have hix : ((Nat.floor (x / δ) : ℝ) - 1) * δ ≤ x := by
      have hmul := (le_div_iff₀ hδ).mp hfl_le
      linarith [hmul, hδ, show ((Nat.floor (x / δ) : ℝ) - 1) * δ =
        (Nat.floor (x / δ) : ℝ) * δ - δ by ring]
    have hxi : x - η ≤ ((Nat.floor (x / δ) : ℝ) - 1) * δ := by
      have hmul := (div_lt_iff₀ hδ).mp hlt_fl
      linarith [hmul, show ((Nat.floor (x / δ) : ℝ) - 1) * δ =
        ((Nat.floor (x / δ) : ℝ) + 1) * δ - η by rw [hηδ]; ring]
    have hnonneg : 0 ≤ ((Nat.floor (x / δ) : ℝ) - 1) * δ := by
      have h1r : (1 : ℝ) ≤ (Nat.floor (x / δ) : ℝ) := by exact_mod_cast h1le
      exact mul_nonneg (by linarith) hδ.le
    refine ⟨by omega, min_le_of_right_le hix,
      le_min (max_le hB (by linarith)) (max_le hnonneg hxi)⟩

/-- Discretized uniform-constant bound on $[0, 1] \times [0, 2]$: fixing $\lambda \in (0, 1]$, step
$\eta > 0$, and $\varepsilon > 0$, `PrimeFieldFurstenbergConjecture2D` supplies a single constant
$c > 0$ independent of $(s, t, p)$ such that
$c \cdot p^{\mathbb{F}(\max(0, s - \eta), \max(0, t - \eta); 2, 1) - \varepsilon} \le |E|$
for all $(s, t) \in [0, 1] \times [0, 2]$. -/
theorem PrimeFieldFurstenbergConjecture2D.exists_uniform_grid_bound
    (hconj : PrimeFieldFurstenbergConjecture2D)
    {lam η ε : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) (hη : 0 < η) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (s t : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 2 →
      ∀ (p : ℕ) [Fact p.Prime] (E : Set (Fin 2 → ZMod p)),
        IsAffineFurstenbergSet (ZMod p) 1 s t lam E →
          c * (p : ℝ) ^ (furstenbergIndex2D (max 0 (s - η)) (max 0 (t - η)) - ε) ≤
            (E.ncard : ℝ) := by
  classical
  let δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη
  have hηδ : η = 2 * δ := by dsimp [δ]; ring
  let N₁ : ℕ := Nat.floor (1 / δ) + 1
  let N₂ : ℕ := Nat.floor (2 / δ) + 1
  let gridPairs : Finset (ℕ × ℕ) :=
    (Finset.range (N₁ + 1)) ×ˢ (Finset.range (N₂ + 1))
  let sGrid (i : ℕ) : ℝ := min 1 ((i : ℝ) * δ)
  let tGrid (j : ℕ) : ℝ := min 2 ((j : ℝ) * δ)
  have hpoint : ∀ ij ∈ gridPairs,
      ∃ c > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (E : Set (Fin 2 → ZMod p)),
        IsAffineFurstenbergSet (ZMod p) 1 (sGrid ij.1) (tGrid ij.2) lam E →
          c * (p : ℝ) ^ (furstenbergIndex2D (sGrid ij.1) (tGrid ij.2) - ε) ≤
            (E.ncard : ℝ) := by
    intro ⟨i, j⟩ _
    have hs_mem : sGrid i ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
    have ht_mem : tGrid j ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩
    exact hconj.bound_of_mem_Icc hs_mem ht_mem hlam hε
  choose cGrid hcGrid_pos hGrid_bd using
    (fun (ij : {x : ℕ × ℕ // x ∈ gridPairs}) ↦ hpoint ij.1 ij.2)
  have hmem0 : (0, 0) ∈ gridPairs := by
    simp [gridPairs]
  let gridSubtype : Finset {x : ℕ × ℕ // x ∈ gridPairs} := gridPairs.attach
  have hne : gridSubtype.Nonempty := ⟨⟨(0, 0), hmem0⟩, Finset.mem_attach _ _⟩
  let cUnif : ℝ := gridSubtype.inf' hne cGrid
  have hcUnif_pos : 0 < cUnif := by
    dsimp only [cUnif]
    rw [Finset.lt_inf'_iff]
    exact fun ij _ ↦ hcGrid_pos ij
  refine ⟨cUnif, hcUnif_pos, fun s t hs ht p _ E hE ↦ ?_⟩
  let i : ℕ := if s < η then 0 else Nat.floor (s / δ) - 1
  let j : ℕ := if t < η then 0 else Nat.floor (t / δ) - 1
  have hi := grid_point_bounds zero_le_one hs.1 hs.2 hδ hηδ
  have hj := grid_point_bounds (by norm_num : (0 : ℝ) ≤ 2) ht.1 ht.2 hδ hηδ
  have hij_mem : (i, j) ∈ gridPairs := by
    simp only [gridPairs, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hi.1, Nat.lt_succ_of_le hj.1⟩
  have hE' : IsAffineFurstenbergSet (ZMod p) 1 (sGrid i) (tGrid j) lam E :=
    hE.mono_st hi.2.1 hj.2.1
  have hbd := hGrid_bd ⟨(i, j), hij_mem⟩ p E hE'
  have hc_le : cUnif ≤ cGrid ⟨(i, j), hij_mem⟩ :=
    Finset.inf'_le cGrid (Finset.mem_attach _ ⟨(i, j), hij_mem⟩)
  have hidx_le :
      furstenbergIndex2D (max 0 (s - η)) (max 0 (t - η)) ≤
        furstenbergIndex2D (sGrid i) (tGrid j) :=
    furstenbergIndex2D_mono (le_max_left 0 _) hi.2.2 hj.2.2
      (le_min (by norm_num) (by positivity)) (min_le_left _ _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out (p := Nat.Prime p)).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := Nat.Prime p)).one_lt.le
  have hpow : (p : ℝ) ^ (furstenbergIndex2D (max 0 (s - η)) (max 0 (t - η)) - ε) ≤
      (p : ℝ) ^ (furstenbergIndex2D (sGrid i) (tGrid j) - ε) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (sub_le_sub_right hidx_le ε)
  exact (mul_le_mul hc_le hpow (Real.rpow_pos_of_pos hp_pos _).le
    (hcGrid_pos ⟨(i, j), hij_mem⟩).le).trans hbd

end EquivalencesAndUniformBounds

section GaloisFieldCounterexample

private def slopeDir {K : Type*} [Field K] (a : K) : Grassmannian K 1 (Fin 2 → K) :=
  ⟨Submodule.span K {fun i : Fin 2 ↦ if i = 0 then (1 : K) else a},
    ⟨inferInstance, finrank_span_singleton (by
      intro h
      have h0 : (1 : K) = 0 := by simpa using congr_fun h (0 : Fin 2)
      exact one_ne_zero h0)⟩⟩

private lemma mem_slopeDir_iff {K : Type*} [Field K] (a : K) (w : Fin 2 → K) :
    w ∈ slopeDir a ↔ w ∈ Submodule.span K {fun i : Fin 2 ↦ if i = 0 then (1 : K) else a} :=
  Iff.rfl

private def mkSlopeLine {K : Type*} [Field K] (a b : K) :
    AffineGrassmannian K 1 (Fin 2 → K) :=
  AffineGrassmannian.mk' (fun i : Fin 2 ↦ if i = 0 then 0 else b) (slopeDir a)

private lemma mem_mkSlopeLine_iff {K : Type*} [Field K] (a b : K) (v : Fin 2 → K) :
    v ∈ mkSlopeLine a b ↔ v 1 = a * v 0 + b := by
  rw [mkSlopeLine, AffineGrassmannian.mem_mk'_iff, mem_slopeDir_iff,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h0 : c * 1 = v 0 - 0 := by simpa using congr_fun hc (0 : Fin 2)
    have h1 : c * a = v 1 - b := by simpa using congr_fun hc (1 : Fin 2)
    rw [mul_one, sub_zero] at h0
    rw [h0] at h1
    linear_combination -h1
  · intro hv
    refine ⟨v 0, funext fun i ↦ ?_⟩
    fin_cases i
    · simp
    · simp [hv]
      ring

private lemma mkSlopeLine_eq_iff {K : Type*} [Field K] {a₁ b₁ a₂ b₂ : K} :
    mkSlopeLine a₁ b₁ = mkSlopeLine a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have h0 : (fun i : Fin 2 ↦ if i = 0 then (0 : K) else b₁) ∈ mkSlopeLine a₁ b₁ :=
    (mem_mkSlopeLine_iff a₁ b₁ _).mpr (by simp)
  rw [h, mem_mkSlopeLine_iff] at h0
  have h0' : b₁ = b₂ := by simpa using h0
  have h1 : (fun i : Fin 2 ↦ if i = 0 then (1 : K) else a₁ + b₁) ∈ mkSlopeLine a₁ b₁ :=
    (mem_mkSlopeLine_iff a₁ b₁ _).mpr (by simp)
  rw [h, mem_mkSlopeLine_iff] at h1
  have h1' : a₁ + b₁ = a₂ + b₂ := by simpa using h1
  exact ⟨by linear_combination h1' - h0', h0'⟩

private lemma not_furstenberg2D_bound_of_quadratic_extension (c : ℝ) (hc : 0 < c)
    (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Finite K] [Algebra (ZMod p) K]
    (hq : Nat.card K = p ^ 2) (hp_gt : c⁻¹ ^ (4 : ℝ) < (p : ℝ)) :
    ∃ E : Set (Fin 2 → K),
      IsAffineFurstenbergSet K 1 (1 / 2) 1 1 E ∧
        (E.ncard : ℝ) <
          c * (Nat.card K : ℝ) ^ (primeFurstenbergIndex2D (1 / 2) 1 - 1 / 8) := by
  classical
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  have hι : Function.Injective ι := ι.injective
  let mkLine (ab : ZMod p × ZMod p) : AffineGrassmannian K 1 (Fin 2 → K) :=
    mkSlopeLine (ι ab.1) (ι ab.2)
  have hmkLine_inj : Function.Injective mkLine := by
    intro x y hxy
    dsimp only [mkLine] at hxy
    obtain ⟨h1, h2⟩ := mkSlopeLine_eq_iff.mp hxy
    exact Prod.ext (hι h1) (hι h2)
  let Vfam : Set (AffineGrassmannian K 1 (Fin 2 → K)) := Set.range mkLine
  let Y : AffineGrassmannian K 1 (Fin 2 → K) → Set (Fin 2 → K) := fun L ↦
    {v : Fin 2 → K | v ∈ L ∧ v 0 ∈ Set.range ι}
  let E : Set (Fin 2 → K) := ⋃ L ∈ Vfam, Y L
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hE_furb : IsAffineFurstenbergSet K 1 (1 / 2) 1 1 E := by
    refine ⟨zero_lt_one, le_rfl, Vfam, Y, ?_, ?_, rfl⟩
    · have hVcard : Vfam.ncard = p ^ 2 := by
        rw [Set.ncard_range_of_injective hmkLine_inj, Nat.card_prod, Nat.card_zmod, sq]
      rw [one_mul, hq, hVcard, Nat.cast_pow, Real.rpow_one]
    · rintro L ⟨⟨a, b⟩, rfl⟩
      refine ⟨fun _ hv ↦ hv.1, ?_⟩
      let f : ZMod p → Fin 2 → K := fun x i ↦ if i = 0 then ι x else ι (a * x + b)
      have hf_inj : Function.Injective f := by
        intro x y hxy
        exact hι (by simpa [f] using congr_fun hxy (0 : Fin 2))
      have hsub : Set.range f ⊆ Y (mkLine (a, b)) := by
        rintro _ ⟨x, rfl⟩
        refine ⟨(mem_mkSlopeLine_iff (ι a) (ι b) (f x)).mpr ?_, ⟨x, rfl⟩⟩
        simp [f]
      have hY_card : p ≤ (Y (mkLine (a, b))).ncard := by
        have h1 : (Set.range f).ncard = p := by
          rw [Set.ncard_range_of_injective hf_inj, Nat.card_zmod]
        calc p = (Set.range f).ncard := h1.symm
          _ ≤ (Y (mkLine (a, b))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [one_mul, hq, Nat.cast_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hp_pos.le]
      norm_num
      exact_mod_cast hY_card
  have hE_sub : E ⊆ Set.range (fun xy : ZMod p × ZMod p ↦
      fun i : Fin 2 ↦ if i = 0 then ι xy.1 else ι xy.2) := by
    rintro v hv
    simp only [E, Set.mem_iUnion, exists_prop] at hv
    rcases hv with ⟨L, ⟨⟨a, b⟩, rfl⟩, hvL, x, hx0⟩
    rw [mem_mkSlopeLine_iff] at hvL
    refine ⟨(x, a * x + b), funext fun i ↦ ?_⟩
    fin_cases i
    · simp [hx0]
    · simp [hvL, hx0]
  have hE_card : E.ncard ≤ p ^ 2 := by
    have hle := Set.ncard_le_ncard hE_sub (Set.toFinite _)
    have hrng : (Set.range (fun xy : ZMod p × ZMod p ↦
        fun i : Fin 2 ↦ if i = 0 then ι xy.1 else ι xy.2)).ncard ≤ p ^ 2 := by
      have hinj : Function.Injective (fun xy : ZMod p × ZMod p ↦
          fun i : Fin 2 ↦ if i = 0 then ι xy.1 else ι xy.2) := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy
        exact Prod.ext
          (hι (by simpa using congr_fun hxy (0 : Fin 2)))
          (hι (by simpa using congr_fun hxy (1 : Fin 2)))
      rw [Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_zmod, sq]
    exact hle.trans hrng
  refine ⟨E, hE_furb, ?_⟩
  have hidx : primeFurstenbergIndex2D (1 / 2) 1 - 1 / 8 = 9 / 8 := by
    rw [primeFurstenbergIndex2D_half_one]
    norm_num
  rw [hidx, hq, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  have hcp : 1 < c * (p : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow : (c⁻¹ ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) < (p : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (inv_nonneg.mpr hc.le) _) hp_gt (by norm_num)
    rw [← Real.rpow_mul (inv_nonneg.mpr hc.le), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at hpow
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ < c * (p : ℝ) ^ ((1 : ℝ) / 4) := mul_lt_mul_of_pos_left hpow hc
  have hcast_E : (E.ncard : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact_mod_cast hE_card
  calc (E.ncard : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := hcast_E
    _ = 1 * (p : ℝ) ^ (2 : ℝ) := (one_mul _).symm
    _ < (c * (p : ℝ) ^ ((1 : ℝ) / 4)) * (p : ℝ) ^ (2 : ℝ) :=
        mul_lt_mul_of_pos_right hcp (Real.rpow_pos_of_pos hp_pos _)
    _ = c * (p : ℝ) ^ ((2 : ℕ) * ((9 : ℝ) / 8)) := by
        rw [Nat.cast_ofNat, mul_assoc, ← Real.rpow_add hp_pos]
        congr 2
        norm_num

private lemma not_furstenberg2D_bound_galoisField_of_prime (c : ℝ) (hc : 0 < c)
    (p : ℕ) [Fact p.Prime] (hp_gt : c⁻¹ ^ (4 : ℝ) < (p : ℝ)) :
    ∃ E : Set (Fin 2 → GaloisField p 2),
      IsAffineFurstenbergSet (GaloisField p 2) 1 (1 / 2) 1 1 E ∧
        (E.ncard : ℝ) <
          c * (Nat.card (GaloisField p 2) : ℝ) ^ (primeFurstenbergIndex2D (1 / 2) 1 - 1 / 8) :=
  not_furstenberg2D_bound_of_quadratic_extension c hc p
    (GaloisField.card p 2 (by decide)) hp_gt

/-- **Refutation over $\mathbb{F}_{p^2}$**: the two-dimensional Furstenberg bound fails over the
quadratic extension `GaloisField p 2` ($q = p^2$). Specifically, at $s = 1 / 2$, $t = 1$,
$\lambda = 1$, and $\varepsilon = 1 / 8$, for every constant $c > 0$ there exist a prime $p$ and a
$(1 / 2, 1; 1; 1)$-affine Furstenberg set $E \subseteq (\mathrm{GaloisField}\ p\ 2)^2$ such that
$|E| < c \cdot |\mathrm{GaloisField}\ p\ 2|^{5/4 - \varepsilon}$ (where
$5 / 4 = \min(s + t, \frac{3}{2}s + \frac{1}{2}t, s + 1)$). -/
theorem exists_not_furstenberg2D_bound_galoisField (c : ℝ) (hc : 0 < c) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (E : Set (Fin 2 → GaloisField p 2)),
      IsAffineFurstenbergSet (GaloisField p 2) 1 (1 / 2) 1 1 E ∧
        (E.ncard : ℝ) <
          c * (Nat.card (GaloisField p 2) : ℝ) ^ (primeFurstenbergIndex2D (1 / 2) 1 - 1 / 8) := by
  let M : ℕ := Nat.ceil (c⁻¹ ^ (4 : ℝ)) + 2
  obtain ⟨p, hpM, hpPrime⟩ := Nat.exists_infinite_primes M
  have hp_gt : c⁻¹ ^ (4 : ℝ) < (p : ℝ) := by
    have h1 : c⁻¹ ^ (4 : ℝ) ≤ (Nat.ceil (c⁻¹ ^ (4 : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (c⁻¹ ^ (4 : ℝ)) : ℝ) + 1 < (p : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (c⁻¹ ^ (4 : ℝ)) + 1 < p)
    linarith
  obtain ⟨E, hE1, hE2⟩ := @not_furstenberg2D_bound_galoisField_of_prime c hc p ⟨hpPrime⟩ hp_gt
  exact ⟨p, ⟨hpPrime⟩, E, hE1, hE2⟩

/-- Concrete positive witness over $\mathbb{F}_2$: there exists a $(1, 2; 1; 1)$-affine
Furstenberg set in $\mathbb{F}_2^2$. -/
theorem exists_isAffineFurstenbergSet_zmod_two_fin_two :
    ∃ E : Set (Fin 2 → ZMod 2), IsAffineFurstenbergSet (ZMod 2) 1 1 2 1 E :=
  ⟨Set.univ, isAffineFurstenbergSet_univ_zmod_two⟩

end GaloisFieldCounterexample

end PrimeFieldFurstenberg
