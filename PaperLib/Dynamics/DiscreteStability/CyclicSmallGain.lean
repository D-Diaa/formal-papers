module

public import PaperLib.Dynamics.DiscreteStability.FiniteStepLyapunov

/-!
# Cyclic Small-Gain Scaling Theorem

Constructive nonlinear cyclic small-gain theory for interconnected discrete-time systems:

1. **Gain graphs, walk/cycle compositions, and the cyclic small-gain condition
   (`Dynamics.IsClassKInfOrZero`, `Dynamics.walkGain`, `Dynamics.cycleGain`,
   `Dynamics.IsCyclicSmallGain`)**: nonnegative class-$\mathcal{K}_\infty \cup \{0\}$ gain
   predicates, sequential gain compositions along directed walks and closed cycles, and reduction of
   arbitrary walks to duplicate-free walks under cycle contraction.
2. **Constructive dyadic dilation and Rüffer's scaling theorem
   (`Dynamics.exists_strict_dilation_preserving_cyclicSmallGain`,
   `Dynamics.exists_scaling_of_isCyclicSmallGain`)**: constructive proof of Rüffer (2010,
   Theorem 5.5) via a piecewise-linear dyadic dilation $\rho \in \mathcal{K}_\infty$ with
   $\rho(s) > s$ for $s > 0$ preserving simple-cycle contraction, yielding individual scaling
   functions $\sigma_i \in \mathcal{K}_\infty$ and a global contraction gain
   $\alpha_{\mathrm{sg}} \in \mathcal{K}_\infty$ ($\alpha_{\mathrm{sg}} < \mathrm{id}$) satisfying
   $\sigma_i^{-1}(\gamma_{ij}(\sigma_j(s))) \le \alpha_{\mathrm{sg}}(s)$ for all $i, j$ and
   $s \ge 0$.
3. **Non-vacuity and cycle-sharpness witnesses**: a two-agent network with one gain exceeding `1`
   ($\gamma_{12}(s) = 2s$) whose cycle satisfies $\gamma_{12} \circ \gamma_{21} < \mathrm{id}$,
   together with sharpness showing $\gamma_{12} \circ \gamma_{21} = \mathrm{id}$ precludes any
   strictly contractive diagonal scaling.

## Main declarations

- `Dynamics.IsClassKInfOrZero`, `Dynamics.walkGain`, `Dynamics.cycleGain`,
  `Dynamics.IsCyclicSmallGain`.
- `Dynamics.exists_strict_dilation_preserving_cyclicSmallGain`,
  `Dynamics.exists_scaling_of_isCyclicSmallGain`.
- `Dynamics.exists_twoAgent_linear_cyclicSmallGain_witness`,
  `Dynamics.exists_cyclicSmallGain_cycle_sharpness_witness`.
-/

public section

open Filter Metric Set Topology

namespace Dynamics

/-! ## 1. Gain Matrices, Walks, Cycles, and Cyclic Small-Gain Condition -/

section GainsAndCycles

/-- A scalar gain function belonging to $\mathcal{K}_\infty \cup \{0\}$ (where `0` means vanishing
on `[0, ∞)`). -/
def IsClassKInfOrZero (g : ℝ → ℝ) : Prop :=
  ODE.IsClassKInf g ∨ ∀ s ≥ (0 : ℝ), g s = 0

theorem isClassKInfOrZero_def (g : ℝ → ℝ) :
    IsClassKInfOrZero g = (ODE.IsClassKInf g ∨ ∀ s ≥ (0 : ℝ), g s = 0) := by rfl

@[simp, grind =]
theorem isClassKInfOrZero_iff {g : ℝ → ℝ} :
    IsClassKInfOrZero g ↔ ODE.IsClassKInf g ∨ ∀ s ≥ (0 : ℝ), g s = 0 := by exact Iff.rfl

theorem IsClassKInfOrZero.nonneg {g : ℝ → ℝ} (hg : IsClassKInfOrZero g) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ g s := by
  rcases hg with hK | hz
  · exact hK.isClassK.nonneg hs
  · simp [hz s hs]

theorem IsClassKInfOrZero.map_zero {g : ℝ → ℝ} (hg : IsClassKInfOrZero g) : g 0 = 0 := by
  rcases hg with hK | hz
  · exact hK.isClassK.map_zero
  · exact hz 0 le_rfl

theorem IsClassKInfOrZero.monotoneOn {g : ℝ → ℝ} (hg : IsClassKInfOrZero g) :
    MonotoneOn g (Ici 0) := by
  rcases hg with hK | hz
  · exact hK.isClassK.monotoneOn
  · intro a ha b hb _
    simp [hz a ha, hz b hb]

theorem IsClassKInfOrZero.continuousOn {g : ℝ → ℝ} (hg : IsClassKInfOrZero g) :
    ContinuousOn g (Ici 0) := by
  rcases hg with hK | hz
  · exact hK.isClassK.continuousOn
  · exact continuousOn_const.congr fun s hs ↦ hz s hs

theorem IsClassKInfOrZero.comp {g₁ g₂ : ℝ → ℝ} (h₁ : IsClassKInfOrZero g₁)
    (h₂ : IsClassKInfOrZero g₂) : IsClassKInfOrZero (g₁ ∘ g₂) := by
  rcases h₁ with hK₁ | hz₁
  · rcases h₂ with hK₂ | hz₂
    · exact Or.inl (hK₁.comp hK₂)
    · exact Or.inr fun s hs ↦ by simp [hz₂ s hs, hK₁.isClassK.map_zero]
  · exact Or.inr fun s hs ↦ by simp [hz₁ (g₂ s) (h₂.nonneg hs)]

/-- Sequential gain composition along a directed walk starting at `a` and visiting the vertices
in `w` in order: `walkGain γ a [] = id` and `walkGain γ a (b :: rest) = γ a b ∘ walkGain γ b rest`.
-/
def walkGain {ι : Type*} (γ : ι → ι → ℝ → ℝ) : ι → List ι → ℝ → ℝ
  | _, [] => id
  | a, b :: rest => (γ a b) ∘ walkGain γ b rest

theorem walkGain_def {ι : Type*} (γ : ι → ι → ℝ → ℝ) (a : ι) (w : List ι) :
    walkGain γ a w = match w with
      | [] => id
      | b :: rest => (γ a b) ∘ walkGain γ b rest := by
  cases w <;> rfl

@[simp]
theorem walkGain_nil {ι : Type*} (γ : ι → ι → ℝ → ℝ) (a : ι) :
    walkGain γ a [] = id := by rfl

@[simp]
theorem walkGain_cons {ι : Type*} (γ : ι → ι → ℝ → ℝ) (a b : ι) (rest : List ι) :
    walkGain γ a (b :: rest) = (γ a b) ∘ walkGain γ b rest := by rfl

theorem walkGain_append {ι : Type*} (γ : ι → ι → ℝ → ℝ) (a m : ι) (p q : List ι) :
    walkGain γ a (p ++ m :: q) = (walkGain γ a (p ++ [m])) ∘ walkGain γ m q := by
  induction p generalizing a with
  | nil =>
      ext s
      simp
  | cons x xs ih =>
      ext s
      simp [ih x]

theorem walkGain_isClassKInfOrZero {ι : Type*} {γ : ι → ι → ℝ → ℝ}
    (hγ : ∀ i j : ι, IsClassKInfOrZero (γ i j)) (a : ι) (w : List ι) :
    IsClassKInfOrZero (walkGain γ a w) := by
  induction w generalizing a with
  | nil => exact Or.inl ODE.isClassKInf_id
  | cons b rest ih => exact (hγ a b).comp (ih b)

theorem walkGain_nonneg {ι : Type*} {γ : ι → ι → ℝ → ℝ}
    (hγ : ∀ i j : ι, IsClassKInfOrZero (γ i j)) (a : ι) (w : List ι) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ walkGain γ a w s :=
  (walkGain_isClassKInfOrZero hγ a w).nonneg hs

theorem walkGain_monotoneOn {ι : Type*} {γ : ι → ι → ℝ → ℝ}
    (hγ : ∀ i j : ι, IsClassKInfOrZero (γ i j)) (a : ι) (w : List ι) :
    MonotoneOn (walkGain γ a w) (Ici 0) :=
  (walkGain_isClassKInfOrZero hγ a w).monotoneOn

/-- Gain composition around a closed cycle `c = [i_1, ..., i_r]` (`γ_{i_1 i_2} ∘ ... ∘ γ_{i_r i_1}`,
and `id` on the empty list). -/
def cycleGain {ι : Type*} (γ : ι → ι → ℝ → ℝ) : List ι → ℝ → ℝ
  | [] => id
  | a :: rest => walkGain γ a (rest ++ [a])

theorem cycleGain_def {ι : Type*} (γ : ι → ι → ℝ → ℝ) (c : List ι) :
    cycleGain γ c = match c with
      | [] => id
      | a :: rest => walkGain γ a (rest ++ [a]) := by
  cases c <;> rfl

@[simp]
theorem cycleGain_nil {ι : Type*} (γ : ι → ι → ℝ → ℝ) :
    cycleGain γ [] = id := by rfl

@[simp]
theorem cycleGain_cons {ι : Type*} (γ : ι → ι → ℝ → ℝ) (a : ι) (rest : List ι) :
    cycleGain γ (a :: rest) = walkGain γ a (rest ++ [a]) := by rfl

/-- Cyclic small-gain condition: every entry `γ i j` is in $\mathcal{K}_\infty \cup \{0\}$ and
every simple cycle `c` (`c ≠ []`, `c.Nodup`) satisfies `cycleGain γ c s < s` for all `s > 0`. -/
def IsCyclicSmallGain {ι : Type*} (γ : ι → ι → ℝ → ℝ) : Prop :=
  (∀ i j : ι, IsClassKInfOrZero (γ i j)) ∧
    ∀ c : List ι, c ≠ [] → c.Nodup → ∀ s > (0 : ℝ), cycleGain γ c s < s

theorem isCyclicSmallGain_def {ι : Type*} (γ : ι → ι → ℝ → ℝ) :
    IsCyclicSmallGain γ =
      ((∀ i j : ι, IsClassKInfOrZero (γ i j)) ∧
        ∀ c : List ι, c ≠ [] → c.Nodup → ∀ s > (0 : ℝ), cycleGain γ c s < s) := by rfl

@[simp, grind =]
theorem isCyclicSmallGain_iff {ι : Type*} {γ : ι → ι → ℝ → ℝ} :
    IsCyclicSmallGain γ ↔
      (∀ i j : ι, IsClassKInfOrZero (γ i j)) ∧
        ∀ c : List ι, c ≠ [] → c.Nodup → ∀ s > (0 : ℝ), cycleGain γ c s < s := by exact Iff.rfl

private lemma exists_nodup_cycle_split {ι : Type*} :
    ∀ n : ℕ, ∀ L : List ι, L.length ≤ n → ¬ L.Nodup →
      ∃ (pref mid suff : List ι) (m : ι),
        L = pref ++ [m] ++ mid ++ [m] ++ suff ∧ (m :: mid).Nodup := by
  intro n
  induction n with
  | zero =>
      intro L hlen hnd
      have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hL
      exact absurd List.nodup_nil hnd
  | succ n ih =>
      intro L hlen hnd
      cases L with
      | nil => exact absurd List.nodup_nil hnd
      | cons x xs =>
          by_cases hxs : xs.Nodup
          · have hx : x ∈ xs := by
              by_contra hx'
              exact hnd (List.nodup_cons.mpr ⟨hx', hxs⟩)
            obtain ⟨mid, suff, hxs_eq⟩ := List.mem_iff_append.mp hx
            have hmid_nd : (x :: mid).Nodup := by
              rw [hxs_eq] at hxs
              have hsplit := List.nodup_append.mp hxs
              refine List.nodup_cons.mpr ⟨?_, hsplit.1⟩
              intro hxm
              exact (hsplit.2.2 x hxm x (by simp)) rfl
            refine ⟨[], mid, suff, x, ?_, hmid_nd⟩
            simp [hxs_eq]
          · obtain ⟨pref, mid, suff, m, hxs_eq, hnd_cyc⟩ :=
              ih xs (Nat.le_of_lt_succ (by simpa using hlen)) hxs
            refine ⟨x :: pref, mid, suff, m, ?_, hnd_cyc⟩
            simp [hxs_eq]

private lemma walkGain_le_simple_walkGain {ι : Type*} {γ : ι → ι → ℝ → ℝ}
    (hγ : ∀ i j : ι, IsClassKInfOrZero (γ i j))
    (hcyc : ∀ c : List ι, c ≠ [] → c.Nodup → ∀ s ≥ (0 : ℝ), cycleGain γ c s ≤ s)
    (a : ι) :
    ∀ n : ℕ, ∀ w : List ι, w.length ≤ n → ∀ s ≥ (0 : ℝ),
      ∃ w' : List ι, (a :: w').Nodup ∧ walkGain γ a w s ≤ walkGain γ a w' s := by
  intro n
  induction n with
  | zero =>
      intro w hlen s hs
      have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hw
      exact ⟨[], by simp, le_rfl⟩
  | succ n ih =>
      intro w hlen s hs
      by_cases hnd : (a :: w).Nodup
      · exact ⟨w, hnd, le_rfl⟩
      · obtain ⟨pref, mid, suff, m, hEq, hnd_cyc⟩ :=
          exists_nodup_cycle_split (n + 2) (a :: w) (by simpa using Nat.add_le_add_right hlen 1) hnd
        cases pref with
        | nil =>
            have hma : m = a := (by simpa using congrArg List.head? hEq : a = m).symm
            rcases hma with rfl
            have hw_eq : w = mid ++ m :: suff := by
              have htail := congrArg List.tail hEq
              simpa using htail
            have hstep : walkGain γ m w s ≤ walkGain γ m suff s := by
              rw [hw_eq, walkGain_append, Function.comp_apply]
              have hcyc_le : cycleGain γ (m :: mid) (walkGain γ m suff s) ≤
                  walkGain γ m suff s :=
                hcyc (m :: mid) (List.cons_ne_nil _ _) hnd_cyc _ (walkGain_nonneg hγ m suff hs)
              simpa [cycleGain_cons] using hcyc_le
            have hsuff_len : suff.length ≤ n := by
              have h1 : w.length = mid.length + 1 + suff.length := by
                rw [hw_eq]; simp; omega
              omega
            obtain ⟨w', hw'_nd, hw'_le⟩ := ih suff hsuff_len s hs
            exact ⟨w', hw'_nd, hstep.trans hw'_le⟩
        | cons a' p' =>
            have ha' : a' = a := (by simpa using congrArg List.head? hEq : a = a').symm
            subst a'
            have hw_eq : w = p' ++ m :: (mid ++ m :: suff) := by
              have htail := congrArg List.tail hEq
              simpa [List.append_assoc] using htail
            let w₁ : List ι := p' ++ m :: suff
            have hstep : walkGain γ a w s ≤ walkGain γ a w₁ s := by
              have hL : walkGain γ a w s =
                  walkGain γ a (p' ++ [m]) (walkGain γ m (mid ++ m :: suff) s) := by
                rw [hw_eq, walkGain_append, Function.comp_apply]
              have hR : walkGain γ a w₁ s =
                  walkGain γ a (p' ++ [m]) (walkGain γ m suff s) := by
                dsimp only [w₁]; rw [walkGain_append, Function.comp_apply]
              rw [hL, hR]
              refine (walkGain_monotoneOn hγ a (p' ++ [m]))
                (walkGain_nonneg hγ m (mid ++ m :: suff) hs)
                (walkGain_nonneg hγ m suff hs) ?_
              rw [walkGain_append, Function.comp_apply]
              have hcyc_le : cycleGain γ (m :: mid) (walkGain γ m suff s) ≤
                  walkGain γ m suff s :=
                hcyc (m :: mid) (List.cons_ne_nil _ _) hnd_cyc _ (walkGain_nonneg hγ m suff hs)
              simpa [cycleGain_cons] using hcyc_le
            have hw1_len : w₁.length ≤ n := by
              have h1 : w.length = p'.length + 1 + mid.length + 1 + suff.length := by
                rw [hw_eq]; simp; omega
              have h2 : w₁.length = p'.length + 1 + suff.length := by
                dsimp only [w₁]; simp; omega
              omega
            obtain ⟨w', hw'_nd, hw'_le⟩ := ih w₁ hw1_len s hs
            exact ⟨w', hw'_nd, hstep.trans hw'_le⟩

end GainsAndCycles

/-! ## 2. Dyadic Dilation and Rüffer's Scaling Theorem -/

section RufferScaling

private lemma exists_dyadic_interval {x : ℝ} (hx : 0 < x) :
    ∃ m : ℤ, (2 : ℝ) ^ m ≤ x ∧ x < (2 : ℝ) ^ (m + 1) := by
  classical
  rcases le_or_gt 1 x with hx1 | hx1
  · have hex : ∃ n : ℕ, x < (2 : ℝ) ^ n := pow_unbounded_of_one_lt x one_lt_two
    let n₀ : ℕ := Nat.find hex
    have hn₀ : x < (2 : ℝ) ^ n₀ := Nat.find_spec hex
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have hz : n₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, pow_zero] at hn₀
      linarith
    refine ⟨(n₀ - 1 : ℕ), ?_, ?_⟩
    · have hlt : n₀ - 1 < n₀ := Nat.sub_lt hn₀_pos zero_lt_one
      have hle := not_lt.mp (Nat.find_min hex hlt)
      simpa using hle
    · have heq : ((n₀ - 1 : ℕ) : ℤ) + 1 = (n₀ : ℤ) := by omega
      rw [heq]
      simpa using hn₀
  · have hx_inv : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr hx1
    have hex : ∃ n : ℕ, x⁻¹ ≤ (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x⁻¹ one_lt_two
      exact ⟨n, hn.le⟩
    let n₀ : ℕ := Nat.find hex
    have hn₀ : x⁻¹ ≤ (2 : ℝ) ^ n₀ := Nat.find_spec hex
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have hz : n₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, pow_zero] at hn₀
      linarith
    refine ⟨-(n₀ : ℤ), ?_, ?_⟩
    · rw [zpow_neg, zpow_natCast]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n₀ := by positivity
      exact (inv_le_iff_one_le_mul₀ hpow_pos).mpr
        (((inv_le_iff_one_le_mul₀ hx).mp hn₀).trans_eq (mul_comm _ _))
    · have hlt : n₀ - 1 < n₀ := Nat.sub_lt hn₀_pos zero_lt_one
      have hgt : (2 : ℝ) ^ (n₀ - 1) < x⁻¹ := not_le.mp (Nat.find_min hex hlt)
      have heq : -(n₀ : ℤ) + 1 = -((n₀ - 1 : ℕ) : ℤ) := by omega
      rw [heq, zpow_neg, zpow_natCast, lt_inv_comm₀ hx (by positivity)]
      exact hgt

private noncomputable def dyadicIndex (x : ℝ) : ℤ :=
  if hx : 0 < x then
    @Classical.choose ℤ (fun m ↦ (2 : ℝ) ^ m ≤ x ∧ x < (2 : ℝ) ^ (m + 1))
      (exists_dyadic_interval hx)
  else 0

private lemma dyadicIndex_spec {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ dyadicIndex x ≤ x ∧ x < (2 : ℝ) ^ (dyadicIndex x + 1) := by
  dsimp only [dyadicIndex]
  split_ifs
  exact Classical.choose_spec (exists_dyadic_interval hx)

private lemma dyadicIndex_eq_of_mem {m : ℤ} {x : ℝ}
    (hx_lo : (2 : ℝ) ^ m ≤ x) (hx_hi : x < (2 : ℝ) ^ (m + 1)) :
    dyadicIndex x = m := by
  have hx_pos : 0 < x := lt_of_lt_of_le (zpow_pos two_pos m) hx_lo
  have hsp := dyadicIndex_spec hx_pos
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : dyadicIndex x + 1 ≤ m := hlt
    have hpow : (2 : ℝ) ^ (dyadicIndex x + 1) ≤ (2 : ℝ) ^ m :=
      (zpow_le_zpow_iff_right₀ one_lt_two).mpr hle
    linarith
  · have hle : m + 1 ≤ dyadicIndex x := hgt
    have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ dyadicIndex x :=
      (zpow_le_zpow_iff_right₀ one_lt_two).mpr hle
    linarith

private noncomputable def dyadicInterp (η : ℤ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then
    let m := dyadicIndex x
    let θ := (x - (2 : ℝ) ^ m) / (2 : ℝ) ^ m
    (1 - θ) * η m + θ * η (m + 1)
  else 0

private lemma dyadicInterp_on_Icc (η : ℤ → ℝ) (m : ℤ) {x : ℝ}
    (hx_lo : (2 : ℝ) ^ m ≤ x) (hx_hi : x ≤ (2 : ℝ) ^ (m + 1)) :
    dyadicInterp η x =
      (1 - (x - (2 : ℝ) ^ m) / (2 : ℝ) ^ m) * η m +
        ((x - (2 : ℝ) ^ m) / (2 : ℝ) ^ m) * η (m + 1) := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos two_pos m
  have hx_pos : 0 < x := lt_of_lt_of_le h2m_pos hx_lo
  rcases eq_or_lt_of_le hx_hi with rfl | hx_lt
  · have hidx : dyadicIndex ((2 : ℝ) ^ (m + 1)) = m + 1 := by
      refine dyadicIndex_eq_of_mem le_rfl ?_
      rw [zpow_lt_zpow_iff_right₀ one_lt_two]
      omega
    dsimp only [dyadicInterp]
    split_ifs
    rw [hidx]
    have hratio : ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) / (2 : ℝ) ^ m = 1 := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      field_simp [h2m_pos.ne']
      ring
    simp [hratio]
  · have hidx : dyadicIndex x = m := dyadicIndex_eq_of_mem hx_lo hx_lt
    dsimp only [dyadicInterp]
    split_ifs
    rw [hidx]

private lemma dyadicInterp_pos {η : ℤ → ℝ} (hη_pos : ∀ m : ℤ, 0 < η m)
    {x : ℝ} (hx : 0 < x) : 0 < dyadicInterp η x := by
  have hsp := dyadicIndex_spec hx
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ dyadicIndex x := zpow_pos two_pos _
  have h2_hi : (2 : ℝ) ^ (dyadicIndex x + 1) = 2 * (2 : ℝ) ^ dyadicIndex x := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  rw [dyadicInterp_on_Icc η (dyadicIndex x) hsp.1 hsp.2.le]
  set θ := (x - (2 : ℝ) ^ dyadicIndex x) / (2 : ℝ) ^ dyadicIndex x
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsp.1) h2_pos.le
  have hθ1 : θ < 1 := by
    rw [div_lt_one h2_pos]
    linarith [hsp.2, h2_hi]
  have h1 : 0 < (1 - θ) * η (dyadicIndex x) := mul_pos (sub_pos.mpr hθ1) (hη_pos _)
  have h2 : 0 ≤ θ * η (dyadicIndex x + 1) := mul_nonneg hθ0 (hη_pos _).le
  linarith

private lemma dyadicInterp_le_quarter {η : ℤ → ℝ}
    (hη_ub : ∀ m : ℤ, η m ≤ (2 : ℝ) ^ (m - 2))
    {x : ℝ} (hx : 0 ≤ x) : dyadicInterp η x ≤ (1 / 4 : ℝ) * x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [dyadicInterp]
  · have hsp := dyadicIndex_spec hx_pos
    set m := dyadicIndex x
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos two_pos m
    have h2_hi : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    have h_m2 : (2 : ℝ) ^ (m - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ m := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg]
      norm_num
      ring
    have h_m1 : (2 : ℝ) ^ (m + 1 - 2) = (1 / 2 : ℝ) * (2 : ℝ) ^ m := by
      have heq : m + 1 - 2 = m - 1 := by omega
      rw [heq, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_one]
      ring
    rw [dyadicInterp_on_Icc η m hsp.1 hsp.2.le]
    set θ := (x - (2 : ℝ) ^ m) / (2 : ℝ) ^ m
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsp.1) h2_pos.le
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one h2_pos]
      linarith [hsp.2, h2_hi]
    have hbound1 : (1 - θ) * η m ≤ (1 - θ) * ((1 / 4 : ℝ) * (2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left (by simpa [h_m2] using hη_ub m) (sub_nonneg.mpr hθ1)
    have hbound2 : θ * η (m + 1) ≤ θ * ((1 / 2 : ℝ) * (2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left (by simpa [h_m1] using hη_ub (m + 1)) hθ0
    have hlin : (1 - θ) * ((1 / 4 : ℝ) * (2 : ℝ) ^ m) + θ * ((1 / 2 : ℝ) * (2 : ℝ) ^ m) =
        (1 / 4 : ℝ) * x := by
      dsimp only [θ]
      field_simp [h2_pos.ne']
      ring
    linarith

private lemma dyadicInterp_le_max_endpoints {η : ℤ → ℝ}
    {m : ℤ} {x : ℝ} (hx_lo : (2 : ℝ) ^ m ≤ x) (hx_hi : x ≤ (2 : ℝ) ^ (m + 1)) :
    dyadicInterp η x ≤ max (η m) (η (m + 1)) := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos two_pos m
  have h2_hi : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  rw [dyadicInterp_on_Icc η m hx_lo hx_hi]
  set θ := (x - (2 : ℝ) ^ m) / (2 : ℝ) ^ m
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx_lo) h2_pos.le
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one h2_pos]
    linarith [hx_hi, h2_hi]
  have h1 : (1 - θ) * η m ≤ (1 - θ) * max (η m) (η (m + 1)) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1)
  have h2 : θ * η (m + 1) ≤ θ * max (η m) (η (m + 1)) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0
  nlinarith

private lemma dyadicInterp_lipschitz_block {η : ℤ → ℝ}
    (hη_pos : ∀ m : ℤ, 0 < η m)
    (hη_ub : ∀ m : ℤ, η m ≤ (2 : ℝ) ^ (m - 2))
    {m : ℤ} {x y : ℝ}
    (hx_lo : (2 : ℝ) ^ m ≤ x) (hxy : x ≤ y) (hy_hi : y ≤ (2 : ℝ) ^ (m + 1)) :
    |dyadicInterp η y - dyadicInterp η x| ≤ (1 / 2 : ℝ) * (y - x) := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos two_pos m
  have h_m2 : (2 : ℝ) ^ (m - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ m := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg]; norm_num; ring
  have h_m1 : (2 : ℝ) ^ (m + 1 - 2) = (1 / 2 : ℝ) * (2 : ℝ) ^ m := by
    have heq : m + 1 - 2 = m - 1 := by omega
    rw [heq, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_one]; ring
  rw [dyadicInterp_on_Icc η m hx_lo (hxy.trans hy_hi),
    dyadicInterp_on_Icc η m (hx_lo.trans hxy) hy_hi]
  have hdiff :
      ((1 - (y - (2 : ℝ) ^ m) / (2 : ℝ) ^ m) * η m +
        ((y - (2 : ℝ) ^ m) / (2 : ℝ) ^ m) * η (m + 1)) -
      ((1 - (x - (2 : ℝ) ^ m) / (2 : ℝ) ^ m) * η m +
        ((x - (2 : ℝ) ^ m) / (2 : ℝ) ^ m) * η (m + 1)) =
      ((y - x) / (2 : ℝ) ^ m) * (η (m + 1) - η m) := by
    field_simp [h2_pos.ne']
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) h2_pos.le)]
  have hη_abs : |η (m + 1) - η m| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ m := by
    have hm0 : 0 < η m := hη_pos m
    have hm1 : 0 < η (m + 1) := hη_pos (m + 1)
    have hu0 : η m ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ m := by linarith [hη_ub m, h_m2, h2_pos]
    have hu1 : η (m + 1) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ m := by simpa [h_m1] using hη_ub (m + 1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc ((y - x) / (2 : ℝ) ^ m) * |η (m + 1) - η m|
      ≤ ((y - x) / (2 : ℝ) ^ m) * ((1 / 2 : ℝ) * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hη_abs (div_nonneg (sub_nonneg.mpr hxy) h2_pos.le)
    _ = (1 / 2 : ℝ) * (y - x) := by field_simp [h2_pos.ne']

private lemma dyadicInterp_lipschitz_zpow_add {η : ℤ → ℝ}
    (hη_pos : ∀ m : ℤ, 0 < η m)
    (hη_ub : ∀ m : ℤ, η m ≤ (2 : ℝ) ^ (m - 2))
    (k : ℤ) (n : ℕ) :
    |dyadicInterp η ((2 : ℝ) ^ (k + (n : ℤ))) - dyadicInterp η ((2 : ℝ) ^ k)| ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + (n : ℤ)) - (2 : ℝ) ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmid : (2 : ℝ) ^ (k + ((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ ((k + (n : ℤ)) + 1) := by
        congr 1; omega
      have hstep : |dyadicInterp η ((2 : ℝ) ^ (k + ((n + 1 : ℕ) : ℤ))) -
          dyadicInterp η ((2 : ℝ) ^ (k + (n : ℤ)))| ≤
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + ((n + 1 : ℕ) : ℤ)) - (2 : ℝ) ^ (k + (n : ℤ))) := by
        rw [hmid]
        exact dyadicInterp_lipschitz_block hη_pos hη_ub le_rfl
          (by rw [zpow_le_zpow_iff_right₀ one_lt_two]; omega) le_rfl
      calc |dyadicInterp η ((2 : ℝ) ^ (k + ((n + 1 : ℕ) : ℤ))) - dyadicInterp η ((2 : ℝ) ^ k)|
          = |(dyadicInterp η ((2 : ℝ) ^ (k + ((n + 1 : ℕ) : ℤ))) -
                dyadicInterp η ((2 : ℝ) ^ (k + (n : ℤ)))) +
              (dyadicInterp η ((2 : ℝ) ^ (k + (n : ℤ))) - dyadicInterp η ((2 : ℝ) ^ k))| := by
            ring_nf
        _ ≤ |dyadicInterp η ((2 : ℝ) ^ (k + ((n + 1 : ℕ) : ℤ))) -
                dyadicInterp η ((2 : ℝ) ^ (k + (n : ℤ)))| +
              |dyadicInterp η ((2 : ℝ) ^ (k + (n : ℤ))) - dyadicInterp η ((2 : ℝ) ^ k)| :=
            abs_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + ((n + 1 : ℕ) : ℤ)) - (2 : ℝ) ^ (k + (n : ℤ))) +
              (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + (n : ℤ)) - (2 : ℝ) ^ k) := add_le_add hstep ih
        _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + ((n + 1 : ℕ) : ℤ)) - (2 : ℝ) ^ k) := by ring

private lemma dyadicInterp_lipschitz {η : ℤ → ℝ}
    (hη_pos : ∀ m : ℤ, 0 < η m)
    (hη_ub : ∀ m : ℤ, η m ≤ (2 : ℝ) ^ (m - 2))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |dyadicInterp η y - dyadicInterp η x| ≤ (1 / 2 : ℝ) * (y - x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rcases eq_or_lt_of_le hxy with rfl | hy_pos
    · simp
    · have h0 : dyadicInterp η 0 = 0 := by simp [dyadicInterp]
      have hpos : 0 < dyadicInterp η y := dyadicInterp_pos hη_pos hy_pos
      have hub := dyadicInterp_le_quarter hη_ub hxy
      rw [h0, sub_zero, abs_of_pos hpos]
      linarith
  · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hx_sp := dyadicIndex_spec hx_pos
    have hy_sp := dyadicIndex_spec hy_pos
    set mx := dyadicIndex x
    set my := dyadicIndex y
    have hmx_le : mx ≤ my := by
      by_contra hlt
      have hle : my + 1 ≤ mx := by omega
      have hpow : (2 : ℝ) ^ (my + 1) ≤ (2 : ℝ) ^ mx :=
        (zpow_le_zpow_iff_right₀ one_lt_two).mpr hle
      linarith [hx_sp.1, hy_sp.2]
    rcases eq_or_lt_of_le hmx_le with hEq | hLt
    · rw [← hEq] at hy_sp
      exact dyadicInterp_lipschitz_block hη_pos hη_ub hx_sp.1 hxy hy_sp.2.le
    · have hgap : mx + 1 ≤ my := hLt
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hgap)
      have hmy_eq : my = (mx + 1) + (n : ℤ) := by omega
      have hs1 := dyadicInterp_lipschitz_block hη_pos hη_ub hx_sp.1 hx_sp.2.le le_rfl
      have hs2 : |dyadicInterp η ((2 : ℝ) ^ my) - dyadicInterp η ((2 : ℝ) ^ (mx + 1))| ≤
          (1 / 2 : ℝ) * ((2 : ℝ) ^ my - (2 : ℝ) ^ (mx + 1)) := by
        rw [hmy_eq]
        exact dyadicInterp_lipschitz_zpow_add hη_pos hη_ub (mx + 1) n
      have hs3 := dyadicInterp_lipschitz_block hη_pos hη_ub le_rfl hy_sp.1 hy_sp.2.le
      calc |dyadicInterp η y - dyadicInterp η x|
          = |(dyadicInterp η y - dyadicInterp η ((2 : ℝ) ^ my)) +
              ((dyadicInterp η ((2 : ℝ) ^ my) - dyadicInterp η ((2 : ℝ) ^ (mx + 1))) +
              (dyadicInterp η ((2 : ℝ) ^ (mx + 1)) - dyadicInterp η x))| := by ring_nf
        _ ≤ |dyadicInterp η y - dyadicInterp η ((2 : ℝ) ^ my)| +
              |(dyadicInterp η ((2 : ℝ) ^ my) - dyadicInterp η ((2 : ℝ) ^ (mx + 1))) +
              (dyadicInterp η ((2 : ℝ) ^ (mx + 1)) - dyadicInterp η x)| := abs_add_le _ _
        _ ≤ |dyadicInterp η y - dyadicInterp η ((2 : ℝ) ^ my)| +
              (|dyadicInterp η ((2 : ℝ) ^ my) - dyadicInterp η ((2 : ℝ) ^ (mx + 1))| +
              |dyadicInterp η ((2 : ℝ) ^ (mx + 1)) - dyadicInterp η x|) := by
            linarith [abs_add_le
              (dyadicInterp η ((2 : ℝ) ^ my) - dyadicInterp η ((2 : ℝ) ^ (mx + 1)))
              (dyadicInterp η ((2 : ℝ) ^ (mx + 1)) - dyadicInterp η x)]
        _ ≤ (1 / 2 : ℝ) * (y - (2 : ℝ) ^ my) +
              ((1 / 2 : ℝ) * ((2 : ℝ) ^ my - (2 : ℝ) ^ (mx + 1)) +
              (1 / 2 : ℝ) * ((2 : ℝ) ^ (mx + 1) - x)) := by linarith
        _ = (1 / 2 : ℝ) * (y - x) := by ring

private lemma isClassKInf_id_add_dyadicInterp {η : ℤ → ℝ}
    (hη_pos : ∀ m : ℤ, 0 < η m)
    (hη_ub : ∀ m : ℤ, η m ≤ (2 : ℝ) ^ (m - 2)) :
    ODE.IsClassKInf (fun x ↦ x + dyadicInterp η x) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine continuousOn_id.add (Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ?_)
    refine ⟨ε, hε, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x y with hxy | hyx
    · have hlip := dyadicInterp_lipschitz hη_pos hη_ub hx hxy
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
      linarith
    · have hlip := dyadicInterp_lipschitz hη_pos hη_ub hy hyx
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist
      rw [abs_sub_comm]
      linarith
  · simp [dyadicInterp]
  · intro a ha b hb hab
    have hlip := dyadicInterp_lipschitz hη_pos hη_ub ha hab.le
    linarith [(abs_le.mp hlip).1]
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [dyadicInterp]
    · exact le_add_of_nonneg_right (dyadicInterp_pos hη_pos hx_pos).le

private lemma isClassKInf_iterate {f : ℝ → ℝ} (hf : ODE.IsClassKInf f) (n : ℕ) :
    ODE.IsClassKInf (fun x ↦ f^[n] x) := by
  induction n with
  | zero =>
      have : (fun x ↦ f^[0] x) = id := by ext x; simp
      rw [this]
      exact ODE.isClassKInf_id
  | succ n ih =>
      have : (fun x ↦ f^[n + 1] x) = f ∘ (fun x ↦ f^[n] x) := by
        ext x; rw [Function.iterate_succ_apply', Function.comp_apply]
      rw [this]
      exact hf.comp ih

private noncomputable def edgeFunMax {ι : Type*} (γ : ι → ι → ℝ → ℝ)
    (p : Option (ι × ι)) (x : ℝ) : ℝ :=
  match p with
  | none => x
  | some q => @ite ℝ (ODE.IsClassKInf (γ q.1 q.2))
      (Classical.propDecidable _) ((5 / 4 : ℝ) * γ q.1 q.2 x) x

private noncomputable def edgeFunMin {ι : Type*} (γ : ι → ι → ℝ → ℝ)
    (p : Option (ι × ι)) (x : ℝ) : ℝ :=
  match p with
  | none => x
  | some q => @ite ℝ (ODE.IsClassKInf (γ q.1 q.2))
      (Classical.propDecidable _) (γ q.1 q.2 x) x

private lemma edgeFunMax_isClassKInf {ι : Type*} (γ : ι → ι → ℝ → ℝ) (p : Option (ι × ι)) :
    ODE.IsClassKInf (edgeFunMax γ p) := by
  cases p with
  | none => exact ODE.isClassKInf_id
  | some q =>
      by_cases hK : ODE.IsClassKInf (γ q.1 q.2)
      · have heq : edgeFunMax γ (some q) = fun x ↦ (5 / 4 : ℝ) * γ q.1 q.2 x := by
          ext x; dsimp only [edgeFunMax]; split_ifs; rfl
        rw [heq]; exact hK.const_mul (by norm_num)
      · have heq : edgeFunMax γ (some q) = id := by
          ext x; dsimp only [edgeFunMax]; split_ifs; rfl
        rw [heq]; exact ODE.isClassKInf_id

private lemma edgeFunMin_isClassKInf {ι : Type*} (γ : ι → ι → ℝ → ℝ) (p : Option (ι × ι)) :
    ODE.IsClassKInf (edgeFunMin γ p) := by
  cases p with
  | none => exact ODE.isClassKInf_id
  | some q =>
      by_cases hK : ODE.IsClassKInf (γ q.1 q.2)
      · have heq : edgeFunMin γ (some q) = γ q.1 q.2 := by
          ext x; dsimp only [edgeFunMin]; split_ifs; rfl
        rw [heq]; exact hK
      · have heq : edgeFunMin γ (some q) = id := by
          ext x; dsimp only [edgeFunMin]; split_ifs; rfl
        rw [heq]; exact ODE.isClassKInf_id

private noncomputable def edgeMax {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  (Finset.univ : Finset (Option (ι × ι))).sup' ⟨none, Finset.mem_univ none⟩
    (fun p ↦ edgeFunMax γ p x)

private noncomputable def edgeMin {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  (Finset.univ : Finset (Option (ι × ι))).inf' ⟨none, Finset.mem_univ none⟩
    (fun p ↦ edgeFunMin γ p x)

private lemma edgeMax_isClassKInf {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ → ℝ) : ODE.IsClassKInf (edgeMax γ) := by
  classical
  have hs_KInf : ∀ s : Finset (Option (ι × ι)), ∀ hs : s.Nonempty,
      ODE.IsClassKInf (fun x ↦ s.sup' hs (fun p ↦ edgeFunMax γ p x)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
        rcases Finset.eq_empty_or_nonempty s with rfl | hne
        · simpa using edgeFunMax_isClassKInf γ a
        · have heq : (fun x ↦ (insert a s).sup' hs (fun p ↦ edgeFunMax γ p x)) =
              fun x ↦ Max.max (edgeFunMax γ a x) (s.sup' hne (fun p ↦ edgeFunMax γ p x)) := by
            ext x; exact Finset.sup'_insert hne _
          rw [heq]
          exact (edgeFunMax_isClassKInf γ a).max (ih hne)
  exact hs_KInf Finset.univ ⟨none, Finset.mem_univ none⟩

private lemma edgeMin_isClassKInf {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ → ℝ) : ODE.IsClassKInf (edgeMin γ) := by
  classical
  have hs_KInf : ∀ s : Finset (Option (ι × ι)), ∀ hs : s.Nonempty,
      ODE.IsClassKInf (fun x ↦ s.inf' hs (fun p ↦ edgeFunMin γ p x)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
        rcases Finset.eq_empty_or_nonempty s with rfl | hne
        · simpa using edgeFunMin_isClassKInf γ a
        · have heq : (fun x ↦ (insert a s).inf' hs (fun p ↦ edgeFunMin γ p x)) =
              fun x ↦ min (edgeFunMin γ a x) (s.inf' hne (fun p ↦ edgeFunMin γ p x)) := by
            ext x; exact Finset.inf'_insert hne _
          rw [heq]
          exact (edgeFunMin_isClassKInf γ a).min (ih hne)
  exact hs_KInf Finset.univ ⟨none, Finset.mem_univ none⟩

private lemma self_le_edgeMax {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ → ℝ) (x : ℝ) : x ≤ edgeMax γ x :=
  Finset.le_sup' (fun p ↦ edgeFunMax γ p x) (Finset.mem_univ (none : Option (ι × ι)))

private lemma edgeMin_le_self {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ → ℝ) (x : ℝ) : edgeMin γ x ≤ x :=
  Finset.inf'_le (fun p ↦ edgeFunMin γ p x) (Finset.mem_univ (none : Option (ι × ι)))

private lemma mul_gamma_le_edgeMax {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ → ℝ) {i j : ι} (hK : ODE.IsClassKInf (γ i j)) (x : ℝ) :
    (5 / 4 : ℝ) * γ i j x ≤ edgeMax γ x := by
  have h1 := Finset.le_sup' (fun p ↦ edgeFunMax γ p x) (Finset.mem_univ (some (i, j)))
  dsimp only [edgeFunMax] at h1
  split_ifs at h1
  exact h1

private lemma edgeMin_le_gamma {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ → ℝ) {i j : ι} (hK : ODE.IsClassKInf (γ i j)) (x : ℝ) :
    edgeMin γ x ≤ γ i j x := by
  have h1 := Finset.inf'_le (fun p ↦ edgeFunMin γ p x) (Finset.mem_univ (some (i, j)))
  dsimp only [edgeFunMin] at h1
  split_ifs at h1
  exact h1

private lemma iter_edgeMax_mono {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ → ℝ) {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    (edgeMax γ)^[m] x ≤ (edgeMax γ)^[n] x := by
  have hstep : ∀ k : ℕ, (edgeMax γ)^[k] x ≤ (edgeMax γ)^[k + 1] x := fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact self_le_edgeMax γ _
  exact monotone_nat_of_le_succ hstep hmn

private lemma iter_edgeMin_antitone {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ → ℝ) {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    (edgeMin γ)^[n] x ≤ (edgeMin γ)^[m] x := by
  have hstep : ∀ k : ℕ, (edgeMin γ)^[k + 1] x ≤ (edgeMin γ)^[k] x := fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact edgeMin_le_self γ _
  exact (antitone_nat_of_succ_le (f := fun k ↦ (edgeMin γ)^[k] x) hstep) hmn

private def allEdgesKInf {ι : Type*} (γ : ι → ι → ℝ → ℝ) : ι → List ι → Prop
  | _, [] => True
  | a, b :: rest => ODE.IsClassKInf (γ a b) ∧ allEdgesKInf γ b rest

private lemma walkGain_zero_of_not_allEdgesKInf {ι : Type*}
    {γ : ι → ι → ℝ → ℝ} (hγ : ∀ i j : ι, IsClassKInfOrZero (γ i j))
    (ρ : ℝ → ℝ) (hρ0 : ρ 0 = 0) (hρ_nn : ∀ u ≥ (0 : ℝ), 0 ≤ ρ u) :
    ∀ (a : ι) (w : List ι), ¬ allEdgesKInf γ a w →
      ∀ s ≥ (0 : ℝ), walkGain (fun i j ↦ ρ ∘ γ i j) a w s = 0 := by
  have hnn_walk : ∀ (a : ι) (w : List ι) (s : ℝ), 0 ≤ s →
      0 ≤ walkGain (fun i j ↦ ρ ∘ γ i j) a w s := by
    intro a w s hs
    induction w generalizing a with
    | nil => simpa using hs
    | cons b rest ih =>
        rw [walkGain_cons, Function.comp_apply, Function.comp_apply]
        exact hρ_nn _ ((hγ a b).nonneg (ih b))
  intro a w hnot s hs
  induction w generalizing a with
  | nil => exact absurd trivial hnot
  | cons b rest ih =>
      simp only [allEdgesKInf, not_and] at hnot
      rw [walkGain_cons, Function.comp_apply, Function.comp_apply]
      by_cases hab : ODE.IsClassKInf (γ a b)
      · have hrest : walkGain (fun i j ↦ ρ ∘ γ i j) b rest s = 0 := ih b (hnot hab)
        rw [hrest, (hγ a b).map_zero, hρ0]
      · have hzero : ∀ u ≥ (0 : ℝ), γ a b u = 0 := (hγ a b).resolve_left hab
        rw [hzero _ (hnn_walk b rest s hs), hρ0]

private lemma walkGain_phi_bounds {ι : Type*} [Fintype ι]
    {γ : ι → ι → ℝ → ℝ}
    {φ : ℝ → ℝ} (hφ_nn : ∀ u ≥ (0 : ℝ), 0 ≤ φ u)
    (hφ_q : ∀ u ≥ (0 : ℝ), φ u ≤ (1 / 4 : ℝ) * u)
    {k : ℤ} {δ : ℝ}
    (hφ_δ : ∀ u ∈ Icc ((edgeMin γ)^[Fintype.card ι] ((2 : ℝ) ^ k))
        ((edgeMax γ)^[Fintype.card ι] ((2 : ℝ) ^ (k + 1))), φ u ≤ δ)
    {s : ℝ} (hs_lo : (2 : ℝ) ^ k ≤ s) (hs_hi : s ≤ (2 : ℝ) ^ (k + 1)) :
    ∀ (a : ι) (w : List ι), allEdgesKInf γ a w → w.length ≤ Fintype.card ι →
      (edgeMin γ)^[w.length] ((2 : ℝ) ^ k) ≤
          walkGain (fun i j y ↦ γ i j y + φ (γ i j y)) a w s ∧
        walkGain (fun i j y ↦ γ i j y + φ (γ i j y)) a w s ≤
          (edgeMax γ)^[w.length] ((2 : ℝ) ^ (k + 1)) ∧
        walkGain (fun i j y ↦ γ i j y + φ (γ i j y)) a w s ≤
          walkGain (fun i j y ↦ γ i j y + δ) a w s := by
  have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := (zpow_pos two_pos k).le
  have h2k1_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := (zpow_pos two_pos (k + 1)).le
  intro a w hK hlen
  induction w generalizing a with
  | nil =>
      simp only [walkGain_nil, List.length_nil, Function.iterate_zero, id_eq]
      exact ⟨hs_lo, hs_hi, le_rfl⟩
  | cons b rest ih =>
      simp only [allEdgesKInf] at hK
      have hrest_len : rest.length ≤ Fintype.card ι := (Nat.le_succ _).trans hlen
      obtain ⟨ih_lo, ih_hi, ih_δ⟩ := ih b hK.2 hrest_len
      set yφ := walkGain (fun i j y ↦ γ i j y + φ (γ i j y)) b rest s
      set yδ := walkGain (fun i j y ↦ γ i j y + δ) b rest s
      have hmin_nn : (0 : ℝ) ≤ (edgeMin γ)^[rest.length] ((2 : ℝ) ^ k) :=
        (isClassKInf_iterate (edgeMin_isClassKInf γ) rest.length).isClassK.nonneg h2k_nn
      have hyφ_nn : 0 ≤ yφ := hmin_nn.trans ih_lo
      have hmax_nn : (0 : ℝ) ≤ (edgeMax γ)^[rest.length] ((2 : ℝ) ^ (k + 1)) :=
        (isClassKInf_iterate (edgeMax_isClassKInf γ) rest.length).isClassK.nonneg h2k1_nn
      have hg_nn : 0 ≤ γ a b yφ := hK.1.isClassK.nonneg hyφ_nn
      have hlo : (edgeMin γ)^[rest.length + 1] ((2 : ℝ) ^ k) ≤ γ a b yφ := by
        rw [Function.iterate_succ_apply']
        have h1 : edgeMin γ ((edgeMin γ)^[rest.length] ((2 : ℝ) ^ k)) ≤ edgeMin γ yφ :=
          (edgeMin_isClassKInf γ).isClassK.monotoneOn hmin_nn hyφ_nn ih_lo
        exact h1.trans (edgeMin_le_gamma γ hK.1 yφ)
      have hhi : γ a b yφ + φ (γ a b yφ) ≤ (edgeMax γ)^[rest.length + 1] ((2 : ℝ) ^ (k + 1)) := by
        rw [Function.iterate_succ_apply']
        have h1 : γ a b yφ + φ (γ a b yφ) ≤ (5 / 4 : ℝ) * γ a b yφ := by
          linarith [hφ_q (γ a b yφ) hg_nn]
        have h2 : (5 / 4 : ℝ) * γ a b yφ ≤ edgeMax γ yφ := mul_gamma_le_edgeMax γ hK.1 yφ
        have h3 : edgeMax γ yφ ≤ edgeMax γ ((edgeMax γ)^[rest.length] ((2 : ℝ) ^ (k + 1))) :=
          (edgeMax_isClassKInf γ).isClassK.monotoneOn hyφ_nn hmax_nn ih_hi
        exact (h1.trans h2).trans h3
      have h_mem : γ a b yφ ∈ Icc ((edgeMin γ)^[Fintype.card ι] ((2 : ℝ) ^ k))
          ((edgeMax γ)^[Fintype.card ι] ((2 : ℝ) ^ (k + 1))) := by
        refine ⟨(iter_edgeMin_antitone γ hlen _).trans hlo, ?_⟩
        have hge : γ a b yφ ≤ γ a b yφ + φ (γ a b yφ) := le_add_of_nonneg_right (hφ_nn _ hg_nn)
        exact (hge.trans hhi).trans (iter_edgeMax_mono γ hlen _)
      have h_lo_full : (edgeMin γ)^[(b :: rest).length] ((2 : ℝ) ^ k) ≤
          walkGain (fun i j y ↦ γ i j y + φ (γ i j y)) a (b :: rest) s := by
        simpa [walkGain_cons] using hlo.trans (le_add_of_nonneg_right (hφ_nn _ hg_nn))
      have h_hi_full : walkGain (fun i j y ↦ γ i j y + φ (γ i j y)) a (b :: rest) s ≤
          (edgeMax γ)^[(b :: rest).length] ((2 : ℝ) ^ (k + 1)) := by
        simpa [walkGain_cons] using hhi
      have h_δ_full : walkGain (fun i j y ↦ γ i j y + φ (γ i j y)) a (b :: rest) s ≤
          walkGain (fun i j y ↦ γ i j y + δ) a (b :: rest) s := by
        rw [walkGain_cons, Function.comp_apply, walkGain_cons, Function.comp_apply]
        have hmono : γ a b yφ ≤ γ a b yδ :=
          hK.1.isClassK.monotoneOn hyφ_nn (hyφ_nn.trans ih_δ) ih_δ
        exact add_le_add hmono (hφ_δ _ h_mem)
      exact ⟨h_lo_full, h_hi_full, h_δ_full⟩

private lemma walkGain_add_continuousOn {ι : Type*} {γ : ι → ι → ℝ → ℝ}
    (a : ι) (w : List ι) (hK : allEdgesKInf γ a w) :
    ContinuousOn (fun p : ℝ × ℝ ↦ walkGain (fun i j y ↦ γ i j y + p.2) a w p.1)
        (Ici 0 ×ˢ Ici 0) ∧
      MapsTo (fun p : ℝ × ℝ ↦ walkGain (fun i j y ↦ γ i j y + p.2) a w p.1)
        (Ici 0 ×ˢ Ici 0) (Ici 0) := by
  induction w generalizing a with
  | nil => exact ⟨continuousOn_fst, fun _ hp ↦ hp.1⟩
  | cons b rest ih =>
      simp only [allEdgesKInf] at hK
      obtain ⟨hc, hm⟩ := ih b hK.2
      refine ⟨(hK.1.isClassK.continuousOn.comp hc hm).add continuousOn_snd, fun p hp ↦ ?_⟩
      change 0 ≤ γ a b (walkGain (fun i j y ↦ γ i j y + p.2) b rest p.1) + p.2
      exact add_nonneg (hK.1.isClassK.nonneg (hm hp)) hp.2

private lemma exists_cycle_delta {ι : Type*} [Finite ι]
    {γ : ι → ι → ℝ → ℝ}
    (hcyc : ∀ c : List ι, c ≠ [] → c.Nodup → ∀ s > (0 : ℝ), cycleGain γ c s < s)
    (k : ℤ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ c : List ι, c ≠ [] → c.Nodup →
        (match c with | [] => True | a :: rest => allEdgesKInf γ a (rest ++ [a])) →
        ∀ s ∈ Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
          cycleGain (fun i j y ↦ γ i j y + δ) c s ≤ s := by
  let _inst := Fintype.ofFinite ι
  classical
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
    (zpow_le_zpow_iff_right₀ one_lt_two).mpr (by omega)
  let I_k : Set ℝ := Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))
  have hIk_comp : IsCompact I_k := isCompact_Icc
  have hIk_ne : I_k.Nonempty := ⟨(2 : ℝ) ^ k, ⟨le_rfl, h2k_le⟩⟩
  have hsingle : ∀ p : (Σ n : Fin (Fintype.card ι + 1), Fin n.1 → ι),
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ((List.ofFn p.2) ≠ [] → (List.ofFn p.2).Nodup →
          (match List.ofFn p.2 with | [] => True | a :: rest => allEdgesKInf γ a (rest ++ [a])) →
          ∀ s ∈ I_k, cycleGain (fun i j y ↦ γ i j y + δ) (List.ofFn p.2) s ≤ s) := by
    intro p
    let c := List.ofFn p.2
    by_cases hcond : c ≠ [] ∧ c.Nodup ∧
        (match c with | [] => True | a :: rest => allEdgesKInf γ a (rest ++ [a]))
    · cases hc : c with
      | nil => exact absurd hc hcond.1
      | cons a rest =>
          have hnd : (a :: rest).Nodup := by simpa [hc] using hcond.2.1
          have hK : allEdgesKInf γ a (rest ++ [a]) := by simpa [hc] using hcond.2.2
          let F : ℝ × ℝ → ℝ := fun q ↦
            walkGain (fun i j y ↦ γ i j y + q.2) a (rest ++ [a]) q.1 - q.1
          have hF_cont : ContinuousOn F (Ici 0 ×ˢ Ici 0) :=
            (walkGain_add_continuousOn a (rest ++ [a]) hK).1.sub continuousOn_fst
          have hSub : I_k ×ˢ Icc (0 : ℝ) 1 ⊆ Ici 0 ×ˢ Ici 0 := fun q hq ↦
            ⟨h2k_pos.le.trans hq.1.1, hq.2.1⟩
          have hF0_cont : ContinuousOn (fun s ↦ F (s, 0)) I_k :=
            hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun s hs ↦ ⟨h2k_pos.le.trans hs.1, le_rfl⟩
          obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := hIk_comp.exists_isMaxOn hIk_ne hF0_cont
          have hF0_neg : F (s₀, 0) < 0 := by
            have hs₀_pos : 0 < s₀ := lt_of_lt_of_le h2k_pos hs₀_mem.1
            have hlt := hcyc (a :: rest) (List.cons_ne_nil _ _) hnd s₀ hs₀_pos
            simpa [F, cycleGain_cons] using sub_neg.mpr hlt
          let ε : ℝ := -(F (s₀, 0))
          have hε : 0 < ε := neg_pos.mpr hF0_neg
          have hunif : UniformContinuousOn F (I_k ×ˢ Icc 0 1) :=
            (hIk_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous (hF_cont.mono hSub)
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
          let δ : ℝ := min (δ₀ / 2) 1
          have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) one_pos
          have hδ_le : δ ≤ 1 := min_le_right _ _
          refine ⟨δ, hδ_pos, hδ_le, fun _ _ _ s hs ↦ ?_⟩
          have hdist : dist (s, δ) (s, 0) < δ₀ := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hδ_pos,
              max_eq_right hδ_pos.le]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
          have hF_diff := hδ₀ (s, δ) ⟨hs, ⟨hδ_pos.le, hδ_le⟩⟩ (s, 0) ⟨hs, ⟨le_rfl, zero_le_one⟩⟩
            hdist
          rw [Real.dist_eq] at hF_diff
          have hFs0 : F (s, 0) ≤ -ε := by
            simpa [ε] using isMaxOn_iff.mp hs₀_max s hs
          have hF_nonpos : F (s, δ) ≤ 0 := by linarith [(abs_lt.mp hF_diff).2]
          have hcyc_eq : cycleGain (fun i j y ↦ γ i j y + δ) (List.ofFn p.2) s - s = F (s, δ) := by
            simpa [F, cycleGain_cons] using congrArg
              (fun l ↦ cycleGain (fun i j y ↦ γ i j y + δ) l s - s) hc
          linarith
    · refine ⟨1, one_pos, le_rfl, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hcond⟩
  let δfun : (Σ n : Fin (Fintype.card ι + 1), Fin n.1 → ι) → ℝ := fun p ↦
    (hsingle p).choose
  let p₀ : (Σ n : Fin (Fintype.card ι + 1), Fin n.1 → ι) := ⟨0, Fin.elim0⟩
  let δ_min : ℝ := Finset.univ.inf' ⟨p₀, Finset.mem_univ p₀⟩ δfun
  have hδ_pos : 0 < δ_min :=
    (Finset.lt_inf'_iff _).mpr fun p _ ↦ (hsingle p).choose_spec.1
  have hδ_le1 : δ_min ≤ 1 :=
    (Finset.inf'_le δfun (Finset.mem_univ p₀)).trans (hsingle p₀).choose_spec.2.1
  refine ⟨δ_min, hδ_pos, hδ_le1, fun c hc_ne hc_nd hcK s hs ↦ ?_⟩
  have hlen : c.length < Fintype.card ι + 1 := by
    have h1 : c.length = c.toFinset.card := (List.toFinset_card_of_nodup hc_nd).symm
    have h2 : c.toFinset.card ≤ Fintype.card ι := Finset.card_le_univ _
    omega
  let p : (Σ n : Fin (Fintype.card ι + 1), Fin n.1 → ι) :=
    ⟨⟨c.length, hlen⟩, fun j ↦ c.get ⟨j.1, j.2⟩⟩
  have hp_c : List.ofFn p.2 = c := List.ofFn_get c
  have htarget : cycleGain (fun i j y ↦ γ i j y + δfun p) c s ≤ s := by
    have hraw := (hsingle p).choose_spec.2.2 (hp_c ▸ hc_ne) (hp_c ▸ hc_nd) (hp_c ▸ hcK) s hs
    exact (congrArg (fun l ↦ cycleGain (fun i j y ↦ γ i j y + δfun p) l s ≤ s) hp_c).mp hraw
  have hle_δ : δ_min ≤ δfun p := Finset.inf'_le δfun (Finset.mem_univ p)
  cases hc : c with
  | nil => exact absurd hc hc_ne
  | cons a rest =>
      have hmono : walkGain (fun i j y ↦ γ i j y + δ_min) a (rest ++ [a]) s ≤
          walkGain (fun i j y ↦ γ i j y + δfun p) a (rest ++ [a]) s := by
        have hk' : allEdgesKInf γ a (rest ++ [a]) := by simpa [hc] using hcK
        have hs_nn : 0 ≤ s := h2k_pos.le.trans hs.1
        have h_gen : ∀ (w : List ι) (a₀ : ι), allEdgesKInf γ a₀ w →
            walkGain (fun i j y ↦ γ i j y + δ_min) a₀ w s ≤
              walkGain (fun i j y ↦ γ i j y + δfun p) a₀ w s := by
          intro w
          induction w with
          | nil => intro _ _; exact le_rfl
          | cons b ws ihw =>
              intro a₀ hk₀
              simp only [allEdgesKInf] at hk₀
              rw [walkGain_cons, Function.comp_apply, walkGain_cons, Function.comp_apply]
              have h_ih := ihw b hk₀.2
              have hnn1 : 0 ≤ walkGain (fun i j y ↦ γ i j y + δ_min) b ws s :=
                (walkGain_add_continuousOn b ws hk₀.2).2
                  (show (s, δ_min) ∈ Ici 0 ×ˢ Ici 0 from ⟨hs_nn, hδ_pos.le⟩)
              have hnn2 : 0 ≤ walkGain (fun i j y ↦ γ i j y + δfun p) b ws s :=
                hnn1.trans h_ih
              exact add_le_add (hk₀.1.isClassK.monotoneOn hnn1 hnn2 h_ih) hle_δ
        exact h_gen (rest ++ [a]) a hk'
      rw [hc, cycleGain_cons] at htarget
      rw [cycleGain_cons]
      exact hmono.trans htarget

/-- **Constructive strict dyadic dilation preserving cyclic contraction**: given a cyclic
small-gain matrix `γ`, there exists `ρ ∈ K_∞` with `ρ s > s` for all `s > 0` such that
`cycleGain (fun i j ↦ ρ ∘ γ i j) c s ≤ s` for every simple cycle `c` and all `s ≥ 0`. -/
theorem exists_strict_dilation_preserving_cyclicSmallGain {ι : Type*} [Finite ι]
    {γ : ι → ι → ℝ → ℝ} (hγ : IsCyclicSmallGain γ) :
    ∃ ρ : ℝ → ℝ, ODE.IsClassKInf ρ ∧ (∀ s > (0 : ℝ), s < ρ s) ∧
      ∀ c : List ι, c ≠ [] → c.Nodup → ∀ s ≥ (0 : ℝ),
        cycleGain (fun i j ↦ ρ ∘ γ i j) c s ≤ s := by
  let _inst := Fintype.ofFinite ι
  classical
  let N := Fintype.card ι
  let emin_iter : ℝ → ℝ := (edgeMin γ)^[N]
  let emax_iter : ℝ → ℝ := (edgeMax γ)^[N]
  have hemin_KInf : ODE.IsClassKInf emin_iter :=
    isClassKInf_iterate (edgeMin_isClassKInf γ) N
  have hemax_KInf : ODE.IsClassKInf emax_iter :=
    isClassKInf_iterate (edgeMax_isClassKInf γ) N
  let δ : ℤ → ℝ := fun k ↦ (exists_cycle_delta hγ.2 k).choose
  have hδ_pos : ∀ k : ℤ, 0 < δ k := fun k ↦ (exists_cycle_delta hγ.2 k).choose_spec.1
  have hδ_spec : ∀ k : ℤ, ∀ c : List ι, c ≠ [] → c.Nodup →
      (match c with | [] => True | a :: rest => allEdgesKInf γ a (rest ++ [a])) →
      ∀ s ∈ Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        cycleGain (fun i j y ↦ γ i j y + δ k) c s ≤ s :=
    fun k ↦ (exists_cycle_delta hγ.2 k).choose_spec.2.2
  have hcut_hi : ∀ m : ℤ, ∃ K₁ : ℕ, ∀ k : ℤ, (K₁ : ℤ) ≤ k →
      (2 : ℝ) ^ (m + 1) < emin_iter ((2 : ℝ) ^ k) := by
    intro m
    have hex_R : ∃ R : ℝ, ∀ r ≥ R, (2 : ℝ) ^ (m + 1) + 1 ≤ emin_iter r :=
      Filter.eventually_atTop.mp
        (hemin_KInf.tendsto_atTop.eventually_ge_atTop ((2 : ℝ) ^ (m + 1) + 1))
    obtain ⟨R, hR⟩ := hex_R
    obtain ⟨K₁, hK₁⟩ := pow_unbounded_of_one_lt R one_lt_two
    refine ⟨K₁, fun k hk ↦ ?_⟩
    have hpow_le : (2 : ℝ) ^ (K₁ : ℤ) ≤ (2 : ℝ) ^ k :=
      (zpow_le_zpow_iff_right₀ one_lt_two).mpr hk
    have hR_le : R ≤ (2 : ℝ) ^ k := hK₁.le.trans (by simpa using hpow_le)
    linarith [hR _ hR_le]
  have hcut_lo : ∀ m : ℤ, ∃ K₀ : ℕ, ∀ k : ℤ, k ≤ -(K₀ : ℤ) →
      emax_iter ((2 : ℝ) ^ (k + 1)) < (2 : ℝ) ^ (m - 1) := by
    intro m
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := zpow_pos two_pos _
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hemax_KInf.isClassK.exists_pos_forall_lt h2m_pos
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (htend.eventually_lt_const hr₀_pos)
    refine ⟨n₀ + 1, fun k hk ↦ ?_⟩
    have hk_le : k + 1 ≤ -(n₀ : ℤ) := by omega
    have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ n₀ := by
      have h1 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (-(n₀ : ℤ)) :=
        (zpow_le_zpow_iff_right₀ one_lt_two).mpr hk_le
      have h2 : (2 : ℝ) ^ (-(n₀ : ℤ)) = (1 / 2 : ℝ) ^ n₀ := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      exact h1.trans_eq h2
    have hmem : (2 : ℝ) ^ (k + 1) ∈ Ico 0 r₀ :=
      ⟨(zpow_pos two_pos _).le, hpow_le.trans_lt (hn₀ n₀ le_rfl)⟩
    exact hr₀ _ hmem
  let K₀ : ℤ → ℕ := fun m ↦ (hcut_lo m).choose
  let K₁ : ℤ → ℕ := fun m ↦ (hcut_hi m).choose
  let η : ℤ → ℝ := fun m ↦
    min ((2 : ℝ) ^ (m - 2))
      ((Finset.Icc (-(K₀ m : ℤ)) (K₁ m : ℤ)).inf'
        ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ δ)
  have hη_pos : ∀ m : ℤ, 0 < η m := fun m ↦
    lt_min (zpow_pos two_pos _) ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ_pos k)
  have hη_ub : ∀ m : ℤ, η m ≤ (2 : ℝ) ^ (m - 2) := fun m ↦ min_le_left _ _
  let φ : ℝ → ℝ := dyadicInterp η
  let ρ : ℝ → ℝ := fun x ↦ x + φ x
  have hρ_KInf : ODE.IsClassKInf ρ := isClassKInf_id_add_dyadicInterp hη_pos hη_ub
  have hρ_gt : ∀ s > (0 : ℝ), s < ρ s := fun s hs ↦
    lt_add_of_pos_right s (dyadicInterp_pos hη_pos hs)
  have hφ_nn : ∀ u ≥ (0 : ℝ), 0 ≤ φ u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [φ, dyadicInterp]
    · exact (dyadicInterp_pos hη_pos hu_pos).le
  have hφ_q : ∀ u ≥ (0 : ℝ), φ u ≤ (1 / 4 : ℝ) * u :=
    fun u hu ↦ dyadicInterp_le_quarter hη_ub hu
  have hφ_δ : ∀ (k : ℤ) (u : ℝ),
      u ∈ Icc (emin_iter ((2 : ℝ) ^ k)) (emax_iter ((2 : ℝ) ^ (k + 1))) → φ u ≤ δ k := by
    intro k u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (hemin_KInf.isClassK.pos (zpow_pos two_pos k)) hu.1
    have hsp := dyadicIndex_spec hu_pos
    set m := dyadicIndex u
    have hk_mem_m : k ∈ Finset.Icc (-(K₀ m : ℤ)) (K₁ m : ℤ) := by
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hle : k ≤ -(K₀ m : ℤ) := by omega
        have hlt_cut := (hcut_lo m).choose_spec k hle
        have hpow_le : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m :=
          (zpow_le_zpow_iff_right₀ one_lt_two).mpr (by omega)
        linarith [hu.2, hsp.1]
      · by_contra hlt
        have hle : (K₁ m : ℤ) ≤ k := by omega
        have hlt_cut := (hcut_hi m).choose_spec k hle
        linarith [hu.1, hsp.2]
    have hk_mem_m1 : k ∈ Finset.Icc (-(K₀ (m + 1) : ℤ)) (K₁ (m + 1) : ℤ) := by
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hle : k ≤ -(K₀ (m + 1) : ℤ) := by omega
        have hlt_cut := (hcut_lo (m + 1)).choose_spec k hle
        have heq : (m + 1 : ℤ) - 1 = m := by omega
        rw [heq] at hlt_cut
        linarith [hu.2, hsp.1]
      · by_contra hlt
        have hle : (K₁ (m + 1) : ℤ) ≤ k := by omega
        have hlt_cut := (hcut_hi (m + 1)).choose_spec k hle
        have hpow_le : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1 + 1) :=
          (zpow_le_zpow_iff_right₀ one_lt_two).mpr (by omega)
        linarith [hu.1, hsp.2]
    have hη_m : η m ≤ δ k :=
      (min_le_right _ _).trans (Finset.inf'_le δ hk_mem_m)
    have hη_m1 : η (m + 1) ≤ δ k :=
      (min_le_right _ _).trans (Finset.inf'_le δ hk_mem_m1)
    exact (dyadicInterp_le_max_endpoints hsp.1 hsp.2.le).trans (max_le hη_m hη_m1)
  refine ⟨ρ, hρ_KInf, hρ_gt, fun c hc_ne hc_nd s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have h_zero_comp : ∀ i j : ι, (ρ ∘ γ i j) 0 = 0 := fun i j ↦ by
      simp [(hγ.1 i j).map_zero, hρ_KInf.isClassK.map_zero]
    cases hc : c with
    | nil => exact absurd hc hc_ne
    | cons a rest =>
        rw [cycleGain_cons]
        have heq0 : walkGain (fun i j ↦ ρ ∘ γ i j) a (rest ++ [a]) 0 = 0 := by
          clear hc hc_ne hc_nd
          induction (rest ++ [a]) generalizing a with
          | nil => simp
          | cons b ws ihw =>
              rw [walkGain_cons, Function.comp_apply, Function.comp_apply, ihw b]
              exact h_zero_comp a b
        simp [heq0]
  · cases hc : c with
    | nil => exact absurd hc hc_ne
    | cons a rest =>
        by_cases hK : allEdgesKInf γ a (rest ++ [a])
        · have hsp := dyadicIndex_spec hs_pos
          set k := dyadicIndex s
          have hlen : (rest ++ [a]).length ≤ N := by
            have hnd' : (a :: rest).Nodup := by simpa [hc] using hc_nd
            have h1 : (a :: rest).length = (a :: rest).toFinset.card :=
              (List.toFinset_card_of_nodup hnd').symm
            have h2 : (a :: rest).toFinset.card ≤ N := Finset.card_le_univ _
            simpa using h1.trans_le h2
          have hwb := walkGain_phi_bounds hφ_nn hφ_q (hφ_δ k) hsp.1 hsp.2.le
            a (rest ++ [a]) hK hlen
          have hcyc_delta := hδ_spec k (a :: rest) (List.cons_ne_nil _ _)
            (by simpa [hc] using hc_nd) (by simpa using hK) s ⟨hsp.1, hsp.2.le⟩
          have heq_walk : walkGain (fun i j ↦ ρ ∘ γ i j) a (rest ++ [a]) s =
              walkGain (fun i j y ↦ γ i j y + φ (γ i j y)) a (rest ++ [a]) s := rfl
          rw [cycleGain_cons, heq_walk]
          exact hwb.2.2.trans (by simpa [cycleGain_cons] using hcyc_delta)
        · rw [cycleGain_cons]
          have h0 := walkGain_zero_of_not_allEdgesKInf hγ.1 ρ hρ_KInf.isClassK.map_zero
            (fun u hu ↦ hρ_KInf.isClassK.nonneg hu) a (rest ++ [a]) hK s hs_pos.le
          linarith [hs_pos]

/-- **Rüffer's scaling theorem** (Rüffer 2010, Theorem 5.5): if `γ : ι → ι → ℝ → ℝ` satisfies the
cyclic small-gain condition on a finite index type `ι`, then there exist individual scaling
functions `σ : ι → ℝ → ℝ` (`ODE.IsClassKInf (σ i)`) and a global contraction gain `α_sg : ℝ → ℝ`
(`ODE.IsClassKInf α_sg`, `∀ s > 0, α_sg s < s`) such that
`ODE.classKInfInv (σ i) (γ i j (σ j s)) ≤ α_sg s` (hence `< s` for `s > 0`) for all `i, j : ι` and
all `s ≥ 0`. -/
theorem exists_scaling_of_isCyclicSmallGain {ι : Type*} [Finite ι]
    {γ : ι → ι → ℝ → ℝ} (hγ : IsCyclicSmallGain γ) :
    ∃ (σ : ι → ℝ → ℝ) (α_sg : ℝ → ℝ),
      (∀ i : ι, ODE.IsClassKInf (σ i)) ∧ ODE.IsClassKInf α_sg ∧
      (∀ s > (0 : ℝ), α_sg s < s) ∧
      ∀ i j : ι, ∀ s ≥ (0 : ℝ), ODE.classKInfInv (σ i) (γ i j (σ j s)) ≤ α_sg s := by
  let _inst := Fintype.ofFinite ι
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨fun i ↦ IsEmpty.elim hEmpty i, fun s ↦ (1 / 2 : ℝ) * s,
      fun i ↦ IsEmpty.elim hEmpty i, ODE.isClassKInf_mul_left (by norm_num),
      fun s hs ↦ by linarith, fun i ↦ IsEmpty.elim hEmpty i⟩
  · obtain ⟨ρ, hρ_KInf, hρ_gt, hρ_cyc⟩ := exists_strict_dilation_preserving_cyclicSmallGain hγ
    let γtilde : ι → ι → ℝ → ℝ := fun i j ↦ ρ ∘ γ i j
    have hγtilde : ∀ i j : ι, IsClassKInfOrZero (γtilde i j) := fun i j ↦
      IsClassKInfOrZero.comp (Or.inl hρ_KInf) (hγ.1 i j)
    let AllWalks := Σ n : Fin (Fintype.card ι + 1), Fin n.1 → ι
    let p₀ : AllWalks := ⟨0, Fin.elim0⟩
    let walkKInf : ι → AllWalks → ℝ → ℝ := fun i p s ↦
      Max.max s (walkGain γtilde i (List.ofFn p.2) s)
    have hwalkKInf : ∀ i : ι, ∀ p : AllWalks, ODE.IsClassKInf (walkKInf i p) := fun i p ↦ by
      rcases walkGain_isClassKInfOrZero hγtilde i (List.ofFn p.2) with hK | hz
      · exact ODE.isClassKInf_id.max hK
      · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · exact continuousOn_id.congr fun s hs ↦ by
            change walkKInf i p s = s
            dsimp only [walkKInf]
            rw [max_eq_left (by simp [hz s hs, Set.mem_Ici.mp hs])]
        · simp [walkKInf, hz 0 le_rfl]
        · intro a ha b hb hab
          dsimp only [walkKInf]
          rw [max_eq_left (by simp [hz a ha, Set.mem_Ici.mp ha]),
            max_eq_left (by simp [hz b hb, Set.mem_Ici.mp hb])]
          exact hab
        · refine tendsto_atTop_mono' atTop ?_ tendsto_id
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          exact le_max_left _ _
    let σ : ι → ℝ → ℝ := fun i s ↦
      (Finset.univ : Finset AllWalks).sup' ⟨p₀, Finset.mem_univ p₀⟩ (fun p ↦ walkKInf i p s)
    have hσ_KInf : ∀ i : ι, ODE.IsClassKInf (σ i) := fun i ↦ by
      have hs_KInf : ∀ S : Finset AllWalks, ∀ hS : S.Nonempty,
          ODE.IsClassKInf (fun s ↦ S.sup' hS (fun p ↦ walkKInf i p s)) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => exact absurd hS Finset.not_nonempty_empty
        | insert a S ha ih =>
            rcases Finset.eq_empty_or_nonempty S with rfl | hne
            · simpa using hwalkKInf i a
            · have heq : (fun s ↦ (insert a S).sup' hS (fun p ↦ walkKInf i p s)) =
                  fun s ↦ Max.max (walkKInf i a s) (S.sup' hne (fun p ↦ walkKInf i p s)) := by
                ext s; exact Finset.sup'_insert hne _
              rw [heq]
              exact (hwalkKInf i a).max (ih hne)
      exact hs_KInf Finset.univ ⟨p₀, Finset.mem_univ p₀⟩
    have hσ_ge_id : ∀ i : ι, ∀ s ≥ (0 : ℝ), s ≤ σ i s := fun i s _ ↦
      (le_max_left s (walkGain γtilde i (List.ofFn p₀.2) s)).trans
        (Finset.le_sup' (fun p ↦ walkKInf i p s) (Finset.mem_univ p₀))
    have hσ_ge_nodup : ∀ i : ι, ∀ w : List ι, (i :: w).Nodup → ∀ s ≥ (0 : ℝ),
        walkGain γtilde i w s ≤ σ i s := fun i w hnd s hs ↦ by
      have hlen : w.length < Fintype.card ι + 1 := by
        have h1 : (i :: w).length = (i :: w).toFinset.card :=
          (List.toFinset_card_of_nodup hnd).symm
        have h2 : (i :: w).toFinset.card ≤ Fintype.card ι := Finset.card_le_univ _
        simp only [List.length_cons] at h1
        omega
      let p : AllWalks := ⟨⟨w.length, hlen⟩, fun k ↦ w.get ⟨k.1, k.2⟩⟩
      have hofFn : List.ofFn p.2 = w := List.ofFn_get w
      have h1 : walkGain γtilde i w s ≤ walkKInf i p s := by
        dsimp only [walkKInf]
        rw [hofFn]
        exact le_max_right _ _
      exact h1.trans (Finset.le_sup' (fun q ↦ walkKInf i q s) (Finset.mem_univ p))
    have hγtilde_le_σ : ∀ i j : ι, ∀ s ≥ (0 : ℝ), γtilde i j (σ j s) ≤ σ i s := by
      intro i j s hs
      have hσj_nn : 0 ≤ σ j s := hs.trans (hσ_ge_id j s hs)
      rcases (hγtilde i j) with hK_ij | hz_ij
      · have h_sup_comm : γtilde i j (σ j s) =
            (Finset.univ : Finset AllWalks).sup' ⟨p₀, Finset.mem_univ p₀⟩
              (fun p ↦ γtilde i j (walkKInf j p s)) := by
          refine le_antisymm ?_ ?_
          · obtain ⟨p_max, _, hp_max⟩ := (Finset.univ : Finset AllWalks).exists_mem_eq_sup'
              ⟨p₀, Finset.mem_univ p₀⟩ (fun p ↦ walkKInf j p s)
            change σ j s = walkKInf j p_max s at hp_max
            rw [hp_max]
            exact Finset.le_sup' (fun p ↦ γtilde i j (walkKInf j p s)) (Finset.mem_univ p_max)
          · refine Finset.sup'_le _ _ fun p _ ↦ ?_
            have hp_nn : 0 ≤ walkKInf j p s := hs.trans (le_max_left _ _)
            exact hK_ij.isClassK.monotoneOn hp_nn hσj_nn
              (Finset.le_sup' (fun q ↦ walkKInf j q s) (Finset.mem_univ p))
        rw [h_sup_comm]
        refine Finset.sup'_le _ _ fun p _ ↦ ?_
        have hw_nn : 0 ≤ walkGain γtilde j (List.ofFn p.2) s :=
          walkGain_nonneg hγtilde j (List.ofFn p.2) hs
        rcases le_total s (walkGain γtilde j (List.ofFn p.2) s) with hle | hle
        · have hwalk_eq : walkKInf j p s = walkGain γtilde j (List.ofFn p.2) s :=
            max_eq_right hle
          rw [hwalk_eq]
          have hcons_eq : γtilde i j (walkGain γtilde j (List.ofFn p.2) s) =
              walkGain γtilde i (j :: List.ofFn p.2) s := by rfl
          rw [hcons_eq]
          obtain ⟨w', hw'_nd, hw'_le⟩ := walkGain_le_simple_walkGain hγtilde hρ_cyc i
            (j :: List.ofFn p.2).length (j :: List.ofFn p.2) le_rfl s hs
          exact hw'_le.trans (hσ_ge_nodup i w' hw'_nd s hs)
        · have hwalk_eq : walkKInf j p s = s := max_eq_left hle
          rw [hwalk_eq]
          have hcons_eq : γtilde i j s = walkGain γtilde i [j] s := by simp
          rw [hcons_eq]
          obtain ⟨w', hw'_nd, hw'_le⟩ := walkGain_le_simple_walkGain hγtilde hρ_cyc i [j].length
            [j] le_rfl s hs
          exact hw'_le.trans (hσ_ge_nodup i w' hw'_nd s hs)
      · rw [hz_ij _ hσj_nn]
        exact (hσ_KInf i).isClassK.nonneg hs
    have hinv_lt : ∀ i j : ι, ∀ s > (0 : ℝ),
        ODE.classKInfInv (σ i) (γ i j (σ j s)) < s := by
      intro i j s hs
      have hσj_pos : 0 < σ j s := lt_of_lt_of_le hs (hσ_ge_id j s hs.le)
      rw [← not_le, ODE.le_classKInfInv_iff (hσ_KInf i) hs.le ((hγ.1 i j).nonneg hσj_pos.le),
        not_le]
      rcases hγ.1 i j with hK_ij | hz_ij
      · have hpos : 0 < γ i j (σ j s) := hK_ij.isClassK.pos hσj_pos
        have h1 : γ i j (σ j s) < ρ (γ i j (σ j s)) := hρ_gt _ hpos
        have h2 : ρ (γ i j (σ j s)) ≤ σ i s := hγtilde_le_σ i j s hs.le
        exact h1.trans_le h2
      · rw [hz_ij _ hσj_pos.le]
        exact (hσ_KInf i).isClassK.pos hs
    let edgeGain : ι × ι → ℝ → ℝ := fun q s ↦
      if ODE.IsClassKInf (γ q.1 q.2) then ODE.classKInfInv (σ q.1) (γ q.1 q.2 (σ q.2 s))
      else (1 / 2 : ℝ) * s
    have hedgeGain_KInf : ∀ q : ι × ι, ODE.IsClassKInf (edgeGain q) := fun q ↦ by
      dsimp only [edgeGain]
      split_ifs with hK
      · exact (ODE.isClassKInf_classKInfInv (hσ_KInf q.1)).comp (hK.comp (hσ_KInf q.2))
      · exact ODE.isClassKInf_mul_left (by norm_num)
    have hq_ne : (Finset.univ : Finset (ι × ι)).Nonempty :=
      ⟨(Classical.arbitrary ι, Classical.arbitrary ι), Finset.mem_univ _⟩
    let α_sg : ℝ → ℝ := fun s ↦
      Max.max ((1 / 2 : ℝ) * s)
        ((Finset.univ : Finset (ι × ι)).sup' hq_ne (fun q ↦ edgeGain q s))
    have hα_sg_KInf : ODE.IsClassKInf α_sg := by
      have hs_KInf : ∀ S : Finset (ι × ι), ∀ hS : S.Nonempty,
          ODE.IsClassKInf (fun s ↦ S.sup' hS (fun q ↦ edgeGain q s)) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => exact absurd hS Finset.not_nonempty_empty
        | insert a S ha ih =>
            rcases Finset.eq_empty_or_nonempty S with rfl | hne
            · simpa using hedgeGain_KInf a
            · have heq : (fun s ↦ (insert a S).sup' hS (fun q ↦ edgeGain q s)) =
                  fun s ↦ Max.max (edgeGain a s) (S.sup' hne (fun q ↦ edgeGain q s)) := by
                ext s; exact Finset.sup'_insert hne _
              rw [heq]
              exact (hedgeGain_KInf a).max (ih hne)
      exact (ODE.isClassKInf_mul_left (by norm_num)).max (hs_KInf Finset.univ hq_ne)
    have hα_sg_lt : ∀ s > (0 : ℝ), α_sg s < s := fun s hs ↦ by
      refine max_lt (by linarith) ?_
      rw [Finset.sup'_lt_iff]
      intro q _
      dsimp only [edgeGain]
      split_ifs with hK
      · exact hinv_lt q.1 q.2 s hs
      · linarith
    have h_bound : ∀ i j : ι, ∀ s ≥ (0 : ℝ),
        ODE.classKInfInv (σ i) (γ i j (σ j s)) ≤ α_sg s := fun i j s hs ↦ by
      have hle1 : ODE.classKInfInv (σ i) (γ i j (σ j s)) ≤ edgeGain (i, j) s := by
        dsimp only [edgeGain]
        split_ifs with hK
        · exact le_rfl
        · have hz := (hγ.1 i j).resolve_left hK
          have hσj_nn : 0 ≤ σ j s := (hσ_KInf j).isClassK.nonneg hs
          rw [hz _ hσj_nn, ODE.classKInfInv_zero (hσ_KInf i)]
          linarith
      exact hle1.trans ((Finset.le_sup' (fun q ↦ edgeGain q s)
        (Finset.mem_univ (i, j))).trans (le_max_right _ _))
    exact ⟨σ, α_sg, hσ_KInf, hα_sg_KInf, hα_sg_lt, h_bound⟩

end RufferScaling

/-! ## 3. Non-Vacuity and Cycle-Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: a two-agent linear gain graph with `γ 0 1 s = 2 * s` (strictly
exceeding `id`), `γ 1 0 s = (1 / 4) * s`, and zero diagonal entries satisfies `IsCyclicSmallGain γ`
and admits explicit scaling `σ 0 s = 3 * s`, `σ 1 s = s` contracting every scaled edge gain to at
most `(3 / 4) * s < s`. -/
theorem exists_twoAgent_linear_cyclicSmallGain_witness :
    let γ : Fin 2 → Fin 2 → ℝ → ℝ := fun i j s ↦
      match i, j with
      | 0, 1 => 2 * s
      | 1, 0 => (1 / 4 : ℝ) * s
      | _, _ => 0
    IsCyclicSmallGain γ ∧ (∀ s > (0 : ℝ), s < γ 0 1 s) ∧
      ∃ σ : Fin 2 → ℝ → ℝ, (∀ i, ODE.IsClassKInf (σ i)) ∧
        ∀ i j : Fin 2, ∀ s ≥ (0 : ℝ),
          ODE.classKInfInv (σ i) (γ i j (σ j s)) ≤ (3 / 4 : ℝ) * s := by
  let γ : Fin 2 → Fin 2 → ℝ → ℝ := fun i j s ↦
    match i, j with
    | 0, 1 => 2 * s
    | 1, 0 => (1 / 4 : ℝ) * s
    | _, _ => 0
  have hγ_ent : ∀ i j : Fin 2, IsClassKInfOrZero (γ i j) := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact Or.inr fun _ _ ↦ rfl
    · exact Or.inl (ODE.isClassKInf_mul_left two_pos)
    · exact Or.inl (ODE.isClassKInf_mul_left (by norm_num))
    · exact Or.inr fun _ _ ↦ rfl
  have hγ00 : ∀ t, γ 0 0 t = 0 := fun _ ↦ rfl
  have hγ01 : ∀ t, γ 0 1 t = 2 * t := fun _ ↦ rfl
  have hγ10 : ∀ t, γ 1 0 t = (1 / 4 : ℝ) * t := fun _ ↦ rfl
  have hγ11 : ∀ t, γ 1 1 t = 0 := fun _ ↦ rfl
  have hcyc : ∀ c : List (Fin 2), c ≠ [] → c.Nodup → ∀ s > (0 : ℝ), cycleGain γ c s < s := by
    intro c hne hnd s hs
    match c with
    | [] => exact absurd rfl hne
    | [a] =>
        fin_cases a
        · change γ 0 0 s < s; rw [hγ00]; exact hs
        · change γ 1 1 s < s; rw [hγ11]; exact hs
    | [a, b] =>
        fin_cases a <;> fin_cases b
        · simp at hnd
        · change γ 0 1 (γ 1 0 s) < s; rw [hγ10, hγ01]; linarith
        · change γ 1 0 (γ 0 1 s) < s; rw [hγ01, hγ10]; linarith
        · simp at hnd
    | a :: b :: d :: rest =>
        have h1 : (a :: b :: d :: rest).length = (a :: b :: d :: rest).toFinset.card :=
          (List.toFinset_card_of_nodup hnd).symm
        have h2 : (a :: b :: d :: rest).toFinset.card ≤ Fintype.card (Fin 2) :=
          Finset.card_le_univ _
        simp only [List.length_cons, Fintype.card_fin] at h1 h2
        omega
  let σ : Fin 2 → ℝ → ℝ := fun i s ↦ match i with | 0 => 3 * s | 1 => s
  have hσ : ∀ i : Fin 2, ODE.IsClassKInf (σ i) := fun i ↦ by
    fin_cases i
    · exact ODE.isClassKInf_mul_left (by norm_num)
    · exact ODE.isClassKInf_id
  have hσ0 : ∀ t, σ 0 t = 3 * t := fun _ ↦ rfl
  have hσ1 : ∀ t, σ 1 t = t := fun _ ↦ rfl
  refine ⟨⟨hγ_ent, hcyc⟩, fun s hs ↦ by change s < γ 0 1 s; rw [hγ01]; linarith,
    σ, hσ, fun i j s hs ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · change ODE.classKInfInv (σ 0) (γ 0 0 (σ 0 s)) ≤ (3 / 4 : ℝ) * s
    rw [hγ00, ODE.classKInfInv_zero (hσ 0)]; linarith
  · change ODE.classKInfInv (σ 0) (γ 0 1 (σ 1 s)) ≤ (3 / 4 : ℝ) * s
    have hval : γ 0 1 (σ 1 s) = σ 0 ((2 / 3 : ℝ) * s) := by rw [hγ01, hσ1, hσ0]; ring
    rw [hval, ODE.classKInfInv_apply (hσ 0) (by linarith)]
    linarith
  · change ODE.classKInfInv (σ 1) (γ 1 0 (σ 0 s)) ≤ (3 / 4 : ℝ) * s
    have hval : γ 1 0 (σ 0 s) = σ 1 ((3 / 4 : ℝ) * s) := by rw [hγ10, hσ0, hσ1]; ring
    rw [hval, ODE.classKInfInv_apply (hσ 1) (by linarith)]
  · change ODE.classKInfInv (σ 1) (γ 1 1 (σ 1 s)) ≤ (3 / 4 : ℝ) * s
    rw [hγ11, ODE.classKInfInv_zero (hσ 1)]; linarith

/-- **Cycle-sharpness witness**: when `γ 0 1 s = 2 * s` and `γ 1 0 s = (1 / 2) * s`, the cycle
product equals `id` (`IsCyclicSmallGain γ` fails), and no scaling `σ : Fin 2 → ℝ → ℝ` in
$\mathcal{K}_\infty$ can satisfy `σ_i⁻¹(γ_{ij}(σ_j(s))) < s` for all `s > 0`. -/
theorem exists_cyclicSmallGain_cycle_sharpness_witness :
    let γ : Fin 2 → Fin 2 → ℝ → ℝ := fun i j s ↦
      match i, j with
      | 0, 1 => 2 * s
      | 1, 0 => (1 / 2 : ℝ) * s
      | _, _ => 0
    ¬ IsCyclicSmallGain γ ∧
      ¬ ∃ σ : Fin 2 → ℝ → ℝ, (∀ i, ODE.IsClassKInf (σ i)) ∧
        ∀ i j : Fin 2, ∀ s > (0 : ℝ), ODE.classKInfInv (σ i) (γ i j (σ j s)) < s := by
  let γ : Fin 2 → Fin 2 → ℝ → ℝ := fun i j s ↦
    match i, j with
    | 0, 1 => 2 * s
    | 1, 0 => (1 / 2 : ℝ) * s
    | _, _ => 0
  have hγ01 : ∀ t, γ 0 1 t = 2 * t := fun _ ↦ rfl
  have hγ10 : ∀ t, γ 1 0 t = (1 / 2 : ℝ) * t := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · intro ⟨_, hcyc⟩
    have hlt := hcyc [0, 1] (by decide) (by decide) 1 one_pos
    have hval : cycleGain γ [0, 1] 1 = 1 := by simp [γ]
    linarith
  · rintro ⟨σ, hσ, hlt⟩
    have h01 : ODE.classKInfInv (σ 0) (γ 0 1 (σ 1 1)) < 1 := hlt 0 1 1 one_pos
    have h10 : ODE.classKInfInv (σ 1) (γ 1 0 (σ 0 1)) < 1 := hlt 1 0 1 one_pos
    have hσ0_pos : 0 < σ 0 1 := (hσ 0).isClassK.pos one_pos
    have hσ1_pos : 0 < σ 1 1 := (hσ 1).isClassK.pos one_pos
    rw [hγ01, ← not_le, ODE.le_classKInfInv_iff (hσ 0) zero_le_one (by linarith),
      not_le] at h01
    rw [hγ10, ← not_le, ODE.le_classKInfInv_iff (hσ 1) zero_le_one (by linarith),
      not_le] at h10
    linarith

end Witnesses

end Dynamics
