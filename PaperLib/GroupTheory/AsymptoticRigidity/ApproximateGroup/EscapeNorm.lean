module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.UltraModel
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

/-!
# Escape Norm and One-Parameter Subgroups on No-Small-Subgroups Groups

This module develops the escape norm relative to a symmetric identity neighborhood and proves
the (under standard Lean axioms) existence of nontrivial continuous one-parameter subgroups on
locally compact
Hausdorff topological groups without small subgroups, using ultralimits along `Group.ultraFilter`.

## Main declarations

* `Group.escapeNorm`: escape norm `‖g‖_U = 1 / n` where `n` is the smallest natural number with
  `g ^ n ∉ U` (or `0` if all powers lie in `U`).
* `Group.escapeNorm_eq_zero_iff`, `Group.escapeNorm_inv`, `Group.escapeNorm_pow_le`,
  `Group.exists_escapeNorm_lt_imp_mem_of_nss`, `Group.tendsto_escapeNorm_nhds_one`: basic
  properties and uniform smallness under compact NSS neighborhoods.
* `Group.OneParam`: continuous one-parameter subgroups `ℝ → G`.
* `Group.exists_oneParam_of_tendsto_one`: ultrafilter extraction of a nontrivial continuous
  one-parameter subgroup from any sequence `g n → 1` (`g n ≠ 1`) in a Hausdorff group with a
  compact symmetric NSS identity neighborhood.
* `Group.exists_oneParam_of_not_discrete`: every non-discrete locally compact Hausdorff
  first-countable group with no small subgroups admits a nontrivial continuous one-parameter
  subgroup.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology

namespace Group

/-! ### Escape Norm -/

section EscapeNorm

variable {G : Type*} [Group G]

/-- Escape norm `‖g‖_U` of `g : G` relative to a subset `U ⊆ G`: equals `1 / n` where `n` is the
least natural number with `g ^ n ∉ U`, or `0` if `g ^ k ∈ U` for all `k : ℕ`. -/
noncomputable def escapeNorm (U : Set G) (g : G) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, g ^ k ∉ U then (1 : ℝ) / (Nat.find h : ℝ) else 0

/-- The escape norm is always nonnegative. -/
theorem escapeNorm_nonneg (U : Set G) (g : G) : 0 ≤ escapeNorm U g := by
  classical
  unfold escapeNorm
  split_ifs with h
  · positivity
  · exact le_rfl

/-- If `1 ∈ U`, then `escapeNorm U g ≤ 1`. -/
theorem escapeNorm_le_one {U : Set G} (h1 : (1 : G) ∈ U) (g : G) : escapeNorm U g ≤ 1 := by
  classical
  unfold escapeNorm
  split_ifs with h
  · have hpos : 1 ≤ Nat.find h := by
      rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
      · exfalso
        have hspec := Nat.find_spec h
        rw [h0, pow_zero] at hspec
        exact hspec h1
      · exact hpos
    have hge : (1 : ℝ) ≤ (Nat.find h : ℝ) := by exact_mod_cast hpos
    exact (div_le_one (by linarith)).mpr hge
  · exact zero_le_one

/-- If `1 ∈ U`, then `escapeNorm U 1 = 0`. -/
@[simp] theorem escapeNorm_one {U : Set G} (h1 : (1 : G) ∈ U) : escapeNorm U 1 = 0 := by
  classical
  unfold escapeNorm
  have hnot : ¬ ∃ k : ℕ, (1 : G) ^ k ∉ U := by
    rintro ⟨k, hk⟩
    rw [one_pow] at hk
    exact hk h1
  rw [dite_eq_right hnot]

/-- `escapeNorm U g = 0` iff every nonnegative power `g ^ k` belongs to `U`. -/
theorem escapeNorm_eq_zero_iff {U : Set G} (h1 : (1 : G) ∈ U) (g : G) :
    escapeNorm U g = 0 ↔ ∀ k : ℕ, g ^ k ∈ U := by
  classical
  unfold escapeNorm
  split_ifs with h
  · have hpos : 0 < Nat.find h := by
      rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
      · exfalso
        have hspec := Nat.find_spec h
        rw [h0, pow_zero] at hspec
        exact hspec h1
      · exact hpos
    have hne : (1 : ℝ) / (Nat.find h : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (Nat.find h : ℝ) := by exact_mod_cast hpos
      exact ne_of_gt (one_div_pos.mpr this)
    constructor
    · intro hz; exact (hne hz).elim
    · intro hall; rcases h with ⟨k, hk⟩; exact (hk (hall k)).elim
  · constructor
    · intro _ k; by_contra hk; exact h ⟨k, hk⟩
    · intro _; rfl

/-- For a symmetric set `U` containing `1`, `escapeNorm U g = 0` iff every integer power `g ^ k`
belongs to `U`. -/
theorem escapeNorm_eq_zero_iff_zpow {U : Set G} (h1 : (1 : G) ∈ U) (hinv : U⁻¹ = U) (g : G) :
    escapeNorm U g = 0 ↔ ∀ k : ℤ, g ^ k ∈ U := by
  rw [escapeNorm_eq_zero_iff h1]
  constructor
  · intro h k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using h n
    · rw [zpow_neg, zpow_natCast, ← Set.mem_inv, hinv]
      exact h n
  · intro h k
    simpa using h k

/-- Symmetry of the escape norm for symmetric `U`. -/
theorem escapeNorm_inv {U : Set G} (hinv : U⁻¹ = U) (g : G) :
    escapeNorm U g⁻¹ = escapeNorm U g := by
  classical
  have hmem : ∀ k : ℕ, (g⁻¹) ^ k ∈ U ↔ g ^ k ∈ U := fun k ↦ by
    rw [inv_pow, ← Set.mem_inv, hinv]
  unfold escapeNorm
  by_cases h : ∃ k : ℕ, g ^ k ∉ U
  · have h' : ∃ k : ℕ, (g⁻¹) ^ k ∉ U := by
      rcases h with ⟨k, hk⟩
      exact ⟨k, fun hmem' ↦ hk ((hmem k).mp hmem')⟩
    rw [dite_eq_left h', dite_eq_left h]
    congr 2
    exact le_antisymm
      (Nat.find_min' h' fun hmem' ↦ Nat.find_spec h ((hmem _).mp hmem'))
      (Nat.find_min' h fun hmem' ↦ Nat.find_spec h' ((hmem _).mpr hmem'))
  · have h' : ¬ ∃ k : ℕ, (g⁻¹) ^ k ∉ U := by
      rintro ⟨k, hk⟩
      exact h ⟨k, fun hmem' ↦ hk ((hmem k).mpr hmem')⟩
    rw [dite_eq_right h', dite_eq_right h]

/-- Monotonicity of the escape norm in `U`: enlarging `U` decreases `escapeNorm`. -/
theorem escapeNorm_mono {U V : Set G} (h1U : (1 : G) ∈ U) (hUV : U ⊆ V) (g : G) :
    escapeNorm V g ≤ escapeNorm U g := by
  classical
  unfold escapeNorm
  split_ifs with hV hU
  · have hle : Nat.find hU ≤ Nat.find hV :=
      Nat.find_min' hU fun hmem ↦ Nat.find_spec hV (hUV hmem)
    have hpos : (0 : ℝ) < (Nat.find hU : ℝ) := by
      rcases Nat.eq_zero_or_pos (Nat.find hU) with h0 | hp
      · exfalso; have hs := Nat.find_spec hU; rw [h0, pow_zero] at hs; exact hs h1U
      · exact_mod_cast hp
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
  · exfalso
    rcases hV with ⟨k, hk⟩
    exact hU ⟨k, fun hmem ↦ hk (hUV hmem)⟩
  · positivity
  · exact le_rfl

/-- If `g ^ j ∈ U` for all `j < k` (`0 < k`), then `escapeNorm U g ≤ 1 / k`. -/
theorem escapeNorm_le_inv_of_forall_lt {U : Set G} {g : G} {k : ℕ} (hk : 0 < k)
    (hmem : ∀ j : ℕ, j < k → g ^ j ∈ U) :
    escapeNorm U g ≤ (1 : ℝ) / (k : ℝ) := by
  classical
  unfold escapeNorm
  split_ifs with h
  · have hge : k ≤ Nat.find h := by
      by_contra hlt
      exact Nat.find_spec h (hmem _ (Nat.lt_of_not_ge hlt))
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact one_div_le_one_div_of_le hkpos (by exact_mod_cast hge)
  · positivity

/-- If `1 ∈ U` and `escapeNorm U g < 1 / k` (`0 < k`), then `g ^ j ∈ U` for all `j ≤ k`. -/
theorem pow_mem_of_escapeNorm_lt {U : Set G} (h1 : (1 : G) ∈ U) {g : G} {k : ℕ} (hk : 0 < k)
    (hlt : escapeNorm U g < (1 : ℝ) / (k : ℝ)) :
    ∀ j : ℕ, j ≤ k → g ^ j ∈ U := by
  classical
  intro j hj
  unfold escapeNorm at hlt
  split_ifs at hlt with h
  · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hpos : (0 : ℝ) < (Nat.find h : ℝ) := by
      rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hp
      · exfalso; have hs := Nat.find_spec h; rw [h0, pow_zero] at hs; exact hs h1
      · exact_mod_cast hp
    have hlt' : (k : ℝ) < (Nat.find h : ℝ) := by
      rwa [one_div_lt_one_div hpos hkpos] at hlt
    have hklt : k < Nat.find h := by exact_mod_cast hlt'
    by_contra hnot
    exact Nat.find_min h (lt_of_le_of_lt hj hklt) hnot
  · by_contra hnot
    exact h ⟨j, hnot⟩

/-- Power scaling bound: `escapeNorm U (g ^ m) ≤ m * escapeNorm U g` for `1 ∈ U`. -/
theorem escapeNorm_pow_le {U : Set G} (h1 : (1 : G) ∈ U) (g : G) (m : ℕ) :
    escapeNorm U (g ^ m) ≤ (m : ℝ) * escapeNorm U g := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [escapeNorm_one h1]
  unfold escapeNorm
  split_ifs with hgm hg
  · have hnge : Nat.find hg ≤ m * Nat.find hgm := by
      refine Nat.find_min' hg ?_
      rw [pow_mul]
      exact Nat.find_spec hgm
    have hpos_g : (0 : ℝ) < (Nat.find hg : ℝ) := by
      rcases Nat.eq_zero_or_pos (Nat.find hg) with h0 | hp
      · exfalso; have hs := Nat.find_spec hg; rw [h0, pow_zero] at hs; exact hs h1
      · exact_mod_cast hp
    have hpos_gm : (0 : ℝ) < (Nat.find hgm : ℝ) := by
      rcases Nat.eq_zero_or_pos (Nat.find hgm) with h0 | hp
      · exfalso; have hs := Nat.find_spec hgm; rw [h0, pow_zero] at hs; exact hs h1
      · exact_mod_cast hp
    have hreal : (Nat.find hg : ℝ) ≤ (m : ℝ) * (Nat.find hgm : ℝ) := by exact_mod_cast hnge
    rw [div_le_iff₀ hpos_gm]
    calc (1 : ℝ) = (Nat.find hg : ℝ) * ((1 : ℝ) / (Nat.find hg : ℝ)) := by
          field_simp [ne_of_gt hpos_g]
      _ ≤ ((m : ℝ) * (Nat.find hgm : ℝ)) * ((1 : ℝ) / (Nat.find hg : ℝ)) :=
          mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = (m : ℝ) * ((1 : ℝ) / (Nat.find hg : ℝ)) * (Nat.find hgm : ℝ) := by ring
  · exfalso
    rcases hgm with ⟨k, hk⟩
    exact hg ⟨m * k, by rwa [pow_mul]⟩
  · positivity
  · positivity

end EscapeNorm

/-! ### NSS Uniform Smallness and Ultrafilter Convergence in Compact Hausdorff Sets -/

section NSSUniform

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [Group G] [IsTopologicalGroup G] in
/-- Every sequence eventually lying in a compact set `K` converges along `ultraFilter` to a point
of `K`. -/
theorem exists_tendsto_ultraFilter_of_isCompact {K : Set G} (hK : IsCompact K)
    {x : ℕ → G} (hx : ∀ᶠ n in (ultraFilter : Filter ℕ), x n ∈ K) :
    ∃ a ∈ K, Tendsto x (ultraFilter : Filter ℕ) (𝓝 a) := by
  have hle : Filter.map x (ultraFilter : Filter ℕ) ≤ 𝓟 K := by
    rw [Filter.le_principal_iff]
    exact hx
  obtain ⟨a, haK, hclu⟩ := hK hle
  have hne : ((Ultrafilter.map x ultraFilter : Filter G) ⊓ 𝓝 a).NeBot := by
    have h1 : (𝓝 a ⊓ Filter.map x (ultraFilter : Filter ℕ)).NeBot := hclu
    rwa [inf_comm] at h1
  have hle_nhds : Filter.map x (ultraFilter : Filter ℕ) ≤ 𝓝 a :=
    (Ultrafilter.map x ultraFilter).le_of_inf_neBot hne
  exact ⟨a, haK, hle_nhds⟩

/-- **NSS uniform smallness**: if `U₀` is a compact symmetric set containing `1` and no
nontrivial subgroup of a Hausdorff topological group `G`, then for every `V ∈ 𝓝 1` there exists
`δ > 0` such that `escapeNorm U₀ g < δ → g ∈ V`. -/
theorem exists_escapeNorm_lt_imp_mem_of_nss [T2Space G] {U₀ : Set G} (hU₀c : IsCompact U₀)
    (h1U₀ : (1 : G) ∈ U₀) (hU₀inv : U₀⁻¹ = U₀)
    (hnss : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ → H = ⊥) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : G, escapeNorm U₀ g < δ → g ∈ V := by
  obtain ⟨W, hWV, hWo, h1W⟩ := mem_nhds_iff.mp hV
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ g : G, escapeNorm U₀ g < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ∧ g ∉ V := fun n ↦
    hnot ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) (by positivity)
  choose g hg_norm hg_notV using hex
  have hgU₀ : ∀ n : ℕ, g n ∈ U₀ := fun n ↦ by
    have hpow := pow_mem_of_escapeNorm_lt h1U₀ (Nat.succ_pos n) (hg_norm n) 1 (Nat.succ_le_succ
      (Nat.zero_le n))
    simpa using hpow
  have hcomp : IsCompact (U₀ ∩ Wᶜ) := hU₀c.inter_right hWo.isClosed_compl
  have hg_mem : ∀ n : ℕ, g n ∈ U₀ ∩ Wᶜ := fun n ↦ ⟨hgU₀ n, fun hw ↦ hg_notV n (hWV hw)⟩
  obtain ⟨a, ⟨haU₀, haW⟩, ha_lim⟩ :=
    exists_tendsto_ultraFilter_of_isCompact hcomp (Filter.Eventually.of_forall hg_mem)
  have hapow : ∀ k : ℕ, a ^ k ∈ U₀ := fun k ↦ by
    have hlim_pow : Tendsto (fun n ↦ g n ^ k) (ultraFilter : Filter ℕ) (𝓝 (a ^ k)) :=
      (continuous_pow k).continuousAt.tendsto.comp ha_lim
    have hev : ∀ᶠ n in (ultraFilter : Filter ℕ), g n ^ k ∈ U₀ := by
      have hge : ∀ᶠ n in (ultraFilter : Filter ℕ), k ≤ n + 1 := by
        refine Filter.hyperfilter_le_cofinite ?_
        rw [Filter.mem_cofinite]
        exact (Set.finite_lt_nat k).subset fun n hn ↦ by simp at hn ⊢; omega
      exact hge.mono fun n hn ↦ pow_mem_of_escapeNorm_lt h1U₀ (Nat.succ_pos n) (hg_norm n) k hn
    exact hU₀c.isClosed.mem_of_tendsto hlim_pow hev
  have hsub : (Subgroup.zpowers a : Set G) ⊆ U₀ := by
    rintro _ ⟨k, rfl⟩
    exact (escapeNorm_eq_zero_iff_zpow h1U₀ hU₀inv a).mp
      ((escapeNorm_eq_zero_iff h1U₀ a).mpr hapow) k
  have ha1 : a = 1 := by
    have hbot := hnss (Subgroup.zpowers a) hsub
    exact Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers a)
  exact haW (ha1 ▸ h1W)

/-- On any topological group, if `U₀ ∈ 𝓝 1`, then `escapeNorm U₀ g → 0` as `g → 1`. -/
theorem tendsto_escapeNorm_nhds_one {U₀ : Set G} (hU₀ : U₀ ∈ 𝓝 (1 : G)) :
    Tendsto (escapeNorm U₀) (𝓝 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / ε)
  have hkpos : 0 < k + 1 := Nat.succ_pos k
  have hklt : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε := by
    have h1 : (1 : ℝ) / ε < ((k + 1 : ℕ) : ℝ) := by
      have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      linarith
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hkpos
    rwa [div_lt_iff₀ hpos, mul_comm, ← div_lt_iff₀ hε]
  have hpow_nhds : ∀ j : ℕ, (fun g : G ↦ g ^ j) ⁻¹' U₀ ∈ 𝓝 (1 : G) := fun j ↦
    (continuous_pow j).continuousAt.preimage_mem_nhds (by simpa using hU₀)
  have hall : (⋂ j ∈ Finset.range (k + 1), (fun g : G ↦ g ^ j) ⁻¹' U₀) ∈ 𝓝 (1 : G) :=
    (Filter.biInter_finset_mem (Finset.range (k + 1))).mpr fun j _ ↦ hpow_nhds j
  refine Filter.mem_of_superset hall fun g hg ↦ ?_
  have hmem : ∀ j : ℕ, j < k + 1 → g ^ j ∈ U₀ := fun j hj ↦
    Set.mem_iInter₂.mp hg j (Finset.mem_range.mpr hj)
  have hle := escapeNorm_le_inv_of_forall_lt hkpos hmem
  change dist (escapeNorm U₀ g) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (escapeNorm_nonneg U₀ g)]
  exact lt_of_le_of_lt hle hklt

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Conjugation monotonicity for `escapeNorm`: if `1 ∈ W` and `k * W * k⁻¹ ⊆ U`, then
`escapeNorm U (k * g * k⁻¹) ≤ escapeNorm W g`. -/
theorem escapeNorm_conj_le {U W : Set G} (h1W : (1 : G) ∈ W) {k : G}
    (hsub : ∀ w ∈ W, k * w * k⁻¹ ∈ U) (g : G) :
    escapeNorm U (k * g * k⁻¹) ≤ escapeNorm W g := by
  classical
  simp only [escapeNorm]
  split_ifs with hU hW hW
  · have hle : Nat.find hW ≤ Nat.find hU := by
      refine Nat.find_min' hW fun hmem ↦ Nat.find_spec hU ?_
      rw [conj_pow]
      exact hsub _ hmem
    have hpos : 0 < Nat.find hW := Nat.pos_of_ne_zero fun h0 ↦ by
      have hspec := Nat.find_spec hW
      rw [h0, pow_zero] at hspec
      exact hspec h1W
    exact one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast hle)
  · exfalso
    obtain ⟨n, hn⟩ := hU
    apply hW
    refine ⟨n, fun hmem ↦ hn ?_⟩
    rw [conj_pow]
    exact hsub _ hmem
  · positivity
  · exact le_rfl

/-- **Escape-norm comparability under NSS**: if `U₀` is a compact symmetric NSS identity
neighborhood in a Hausdorff topological group `G`, then for any `V ∈ 𝓝 1` there exists `C ≥ 1`
such that `escapeNorm V g ≤ C * escapeNorm U₀ g` for all `g : G`. -/
theorem exists_escapeNorm_le_mul_of_nss [T2Space G] {U₀ : Set G} (hU₀c : IsCompact U₀)
    (h1U₀ : (1 : G) ∈ U₀) (hU₀inv : U₀⁻¹ = U₀)
    (hnss : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ → H = ⊥) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : G, escapeNorm V g ≤ C * escapeNorm U₀ g := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_escapeNorm_lt_imp_mem_of_nss hU₀c h1U₀ hU₀inv hnss hV
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / δ)
  let m : ℕ := k + 1
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hminv : (1 : ℝ) / (m : ℝ) < δ := by
    have hlt : (1 : ℝ) / δ < (m : ℝ) := by
      have : (k : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      linarith
    rwa [div_lt_iff₀ hmpos, mul_comm, ← div_lt_iff₀ hδpos]
  refine ⟨(m : ℝ), hm1, fun g ↦ ?_⟩
  rcases eq_or_lt_of_le (escapeNorm_nonneg U₀ g) with h0 | hpos
  · have hzero : escapeNorm U₀ g = 0 := h0.symm
    have hVmem : ∀ j : ℕ, g ^ j ∈ V := fun j ↦ by
      refine hδ (g ^ j) ?_
      calc escapeNorm U₀ (g ^ j) ≤ (j : ℝ) * escapeNorm U₀ g := escapeNorm_pow_le h1U₀ g j
        _ = 0 := by rw [hzero, mul_zero]
        _ < δ := hδpos
    have hVzero : escapeNorm V g = 0 :=
      (escapeNorm_eq_zero_iff (mem_of_mem_nhds hV) g).mpr hVmem
    rw [hVzero, hzero, mul_zero]
  · let r : ℝ := escapeNorm U₀ g
    have hrpos : 0 < r := hpos
    let M : ℕ := Nat.ceil ((1 : ℝ) / ((m : ℝ) * r))
    have hMpos : 0 < M := Nat.ceil_pos.mpr (by positivity)
    have hMge : (1 : ℝ) / ((m : ℝ) * r) ≤ (M : ℝ) := Nat.le_ceil _
    have hmem : ∀ j : ℕ, j < M → g ^ j ∈ V := fun j hj ↦ by
      have hjlt : (j : ℝ) < (1 : ℝ) / ((m : ℝ) * r) := Nat.lt_ceil.mp hj
      have hjm : (j : ℝ) * ((m : ℝ) * r) < 1 := (lt_div_iff₀ (by positivity)).mp hjlt
      have hjr : (j : ℝ) * r < (1 : ℝ) / (m : ℝ) := by
        rw [lt_div_iff₀ hmpos]
        linarith
      refine hδ (g ^ j) ?_
      exact lt_trans (lt_of_le_of_lt (escapeNorm_pow_le h1U₀ g j) hjr) hminv
    have hle := escapeNorm_le_inv_of_forall_lt hMpos hmem
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hinv_le : (1 : ℝ) / (M : ℝ) ≤ (m : ℝ) * r := by
      rw [div_le_iff₀ hMposR]
      have := (div_le_iff₀ (by positivity)).mp hMge
      linarith
    exact le_trans hle hinv_le

end NSSUniform

/-! ### Continuous One-Parameter Subgroups -/

section OneParam

/-- A continuous one-parameter subgroup `γ : ℝ → G` (`γ(s + t) = γ(s) * γ(t)`). -/
structure OneParam (G : Type*) [Group G] [TopologicalSpace G] where
  /-- Underlying map `ℝ → G`. -/
  toFun : ℝ → G
  /-- Additivity law `γ(s + t) = γ(s) * γ(t)`. -/
  map_add' : ∀ s t : ℝ, toFun (s + t) = toFun s * toFun t
  /-- Continuity of `γ`. -/
  continuous' : Continuous toFun

instance instFunLikeOneParam {G : Type*} [Group G] [TopologicalSpace G] :
    FunLike (OneParam G) ℝ G where
  coe := OneParam.toFun
  coe_injective f g h := by cases f; cases g; congr

variable {G : Type*} [Group G] [TopologicalSpace G]

@[simp] theorem OneParam.map_add (γ : OneParam G) (s t : ℝ) : γ (s + t) = γ s * γ t :=
  γ.map_add' s t

theorem OneParam.continuous (γ : OneParam G) : Continuous γ := γ.continuous'

@[simp] theorem OneParam.map_zero (γ : OneParam G) : γ 0 = 1 := by
  have h : γ 0 * γ 0 = γ 0 := by
    rw [← γ.map_add, add_zero]
  simpa using mul_right_cancel (h.trans (one_mul (γ 0)).symm)

@[simp] theorem OneParam.map_neg (γ : OneParam G) (t : ℝ) : γ (-t) = (γ t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← γ.map_add, neg_add_cancel, γ.map_zero]

theorem OneParam.map_nat_mul (γ : OneParam G) (k : ℕ) (t : ℝ) : γ ((k : ℝ) * t) = (γ t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, γ.map_add, ih, pow_succ]

theorem OneParam.map_int_mul (γ : OneParam G) (k : ℤ) (t : ℝ) : γ ((k : ℝ) * t) = (γ t) ^ k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using γ.map_nat_mul n t
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, γ.map_neg, γ.map_nat_mul, zpow_neg, zpow_natCast]

/-- Rescaling a continuous one-parameter subgroup by `c : ℝ`. -/
def OneParam.scale (γ : OneParam G) (c : ℝ) : OneParam G where
  toFun t := γ (c * t)
  map_add' s t := by rw [mul_add, γ.map_add]
  continuous' := γ.continuous.comp (continuous_const.mul continuous_id)

@[simp] theorem OneParam.scale_apply (γ : OneParam G) (c t : ℝ) : γ.scale c t = γ (c * t) := rfl

/-- **Ultrafilter Extraction of One-Parameter Subgroups**: given a Hausdorff topological group
`G`, a compact symmetric NSS identity neighborhood `U₀ ∈ 𝓝 1`, and a sequence `g : ℕ → G` with
`g n ≠ 1` and `g n → 1`, there exist natural numbers `N : ℕ → ℕ` (the escape steps of `g n`) and
a continuous one-parameter subgroup `γ : OneParam G` such that:
- `g n ^ ⌊t * N n⌋ → γ t` along `ultraFilter` for every `t : ℝ`,
- `γ t ∈ U₀` for all `t ∈ [-1, 1]`,
- `γ 1 ∉ interior U₀` (hence `γ 1 ≠ 1`). -/
theorem exists_oneParam_of_tendsto_one [IsTopologicalGroup G] [T2Space G] {U₀ : Set G}
    (hU₀c : IsCompact U₀) (hU₀nhds : U₀ ∈ 𝓝 (1 : G)) (hU₀inv : U₀⁻¹ = U₀)
    (hnss : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ → H = ⊥)
    {g : ℕ → G} (hgne : ∀ n, g n ≠ 1) (hglim : Tendsto g atTop (𝓝 1)) :
    ∃ (N : ℕ → ℕ) (γ : OneParam G),
      (∀ n, 1 ≤ N n) ∧
      (∀ n, ∀ k : ℕ, k < N n → g n ^ k ∈ U₀) ∧
      (∀ n, g n ^ (N n) ∉ U₀) ∧
      (∀ t : ℝ, Tendsto (fun n ↦ g n ^ (⌊t * (N n : ℝ)⌋ : ℤ))
        (ultraFilter : Filter ℕ) (𝓝 (γ t))) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, γ t ∈ U₀) ∧
      γ 1 ∉ interior U₀ := by
  classical
  have h1U₀ : (1 : G) ∈ U₀ := mem_of_mem_nhds hU₀nhds
  have hex : ∀ n : ℕ, ∃ k : ℕ, g n ^ k ∉ U₀ := fun n ↦ by
    by_contra hall
    push Not at hall
    have hsub : (Subgroup.zpowers (g n) : Set G) ⊆ U₀ := by
      rintro _ ⟨k, rfl⟩
      exact (escapeNorm_eq_zero_iff_zpow h1U₀ hU₀inv (g n)).mp
        ((escapeNorm_eq_zero_iff h1U₀ (g n)).mpr hall) k
    have h1 : g n = 1 := Subgroup.mem_bot.mp (hnss _ hsub ▸ Subgroup.mem_zpowers (g n))
    exact hgne n h1
  let N : ℕ → ℕ := fun n ↦ Nat.find (hex n)
  have hNge1 : ∀ n, 1 ≤ N n := fun n ↦ by
    rcases Nat.eq_zero_or_pos (N n) with h0 | hp
    · exfalso
      have hs : g n ^ (N n) ∉ U₀ := Nat.find_spec (hex n)
      rw [h0, pow_zero] at hs
      exact hs h1U₀
    · exact hp
  have hNlt : ∀ n, ∀ k : ℕ, k < N n → g n ^ k ∈ U₀ := fun n k hk ↦ by
    by_contra hnot
    exact Nat.find_min (hex n) hk hnot
  have hNnot : ∀ n, g n ^ (N n) ∉ U₀ := fun n ↦ Nat.find_spec (hex n)
  have hNzpow : ∀ n, ∀ k : ℤ, k.natAbs < N n → g n ^ k ∈ U₀ := fun n k hk ↦ by
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · simpa using hNlt n m (by simpa using hk)
    · rw [zpow_neg, zpow_natCast, ← Set.mem_inv, hU₀inv]
      exact hNlt n m (by simpa using hk)
  have huf_le_atTop : (ultraFilter : Filter ℕ) ≤ atTop :=
    Nat.cofinite_eq_atTop ▸ Filter.hyperfilter_le_cofinite
  have hglim_uf : Tendsto g (ultraFilter : Filter ℕ) (𝓝 1) :=
    hglim.mono_left huf_le_atTop
  have hN_tendsto : Tendsto N atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    have hpow_nhds : ∀ j ∈ Finset.range M, (fun x : G ↦ x ^ j) ⁻¹' U₀ ∈ 𝓝 (1 : G) := fun j _ ↦
      (continuous_pow j).continuousAt.preimage_mem_nhds (by simpa using hU₀nhds)
    have hall : (⋂ j ∈ Finset.range M, (fun x : G ↦ x ^ j) ⁻¹' U₀) ∈ 𝓝 (1 : G) :=
      (Filter.biInter_finset_mem (Finset.range M)).mpr hpow_nhds
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hglim.eventually hall)
    refine ⟨n₀, fun n hn ↦ ?_⟩
    by_contra hlt
    exact hNnot n (Set.mem_iInter₂.mp (hn₀ n hn) (N n)
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
  have hpow_comp : ∀ m : ℕ, IsCompact (U₀ ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; exact ih.mul hU₀c
  have hgn_U₀ : ∀ᶠ n in (ultraFilter : Filter ℕ), g n ∈ U₀ := hglim_uf.eventually hU₀nhds
  have hconv_pt : ∀ t : ℝ, ∃ a : G,
      Tendsto (fun n ↦ g n ^ (⌊t * (N n : ℝ)⌋ : ℤ)) (ultraFilter : Filter ℕ) (𝓝 a) := fun t ↦ by
    let M : ℕ := Nat.ceil |t| + 2
    have hK : IsCompact (U₀ ^ (2 * M)) := hpow_comp (2 * M)
    have hmem : ∀ᶠ n in (ultraFilter : Filter ℕ), g n ^ (⌊t * (N n : ℝ)⌋ : ℤ) ∈ U₀ ^ (2 * M) := by
      refine hgn_U₀.mono fun n hgn ↦ ?_
      have habs : (⌊t * (N n : ℝ)⌋.natAbs : ℝ) ≤ (M : ℝ) * (N n : ℝ) := by
        have h1 : |((⌊t * (N n : ℝ)⌋ : ℤ) : ℝ)| ≤ |t * (N n : ℝ)| + 1 := by
          have hfl := Int.floor_le (t * (N n : ℝ))
          have hlt := Int.lt_floor_add_one (t * (N n : ℝ))
          rw [abs_le]
          constructor <;> linarith [neg_abs_le (t * (N n : ℝ)), le_abs_self (t * (N n : ℝ))]
        have h2 : |t * (N n : ℝ)| = |t| * (N n : ℝ) := by
          rw [abs_mul, Nat.abs_cast]
        have h3 : (1 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hNge1 n
        have h4 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
        have h5 : ((⌊t * (N n : ℝ)⌋.natAbs : ℕ) : ℝ) = |((⌊t * (N n : ℝ)⌋ : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h5]
        have hMcast : (M : ℝ) = (Nat.ceil |t| : ℝ) + 2 := by simp [M]
        rw [hMcast]
        nlinarith
      have hnat : ⌊t * (N n : ℝ)⌋.natAbs ≤ M * N n := by exact_mod_cast habs
      have hstepN : g n ^ (N n) ∈ U₀ ^ 2 := by
        have hNsub : N n = (N n - 1) + 1 := by have := hNge1 n; omega
        rw [pow_two, hNsub, pow_succ]
        exact Set.mul_mem_mul (hNlt n (N n - 1) (by omega)) hgn
      have hchunk : ∀ q : ℕ, q ≤ M * N n → g n ^ q ∈ U₀ ^ (2 * M) := by
        intro q hq
        have hNpos : 0 < N n := hNge1 n
        let a : ℕ := q / N n
        let b : ℕ := q % N n
        have hqeq : q = N n * a + b := (Nat.div_add_mod q (N n)).symm
        have hb : b < N n := Nat.mod_lt q hNpos
        have ha : a ≤ M := by
          by_contra hgt
          have haM : M + 1 ≤ a := Nat.lt_of_not_ge hgt
          have h1 : N n * (M + 1) ≤ N n * a := Nat.mul_le_mul_left (N n) haM
          have h2 : N n * M + N n ≤ q := by nlinarith
          nlinarith
        have hpart1 : g n ^ (N n * a) ∈ U₀ ^ (2 * a) := by
          rw [pow_mul, pow_mul]
          exact Set.pow_mem_pow hstepN
        by_cases haeq : a = M
        · have hb0 : b = 0 := by nlinarith
          have hqM : q = N n * M := by rw [hqeq, haeq, hb0, add_zero]
          rw [hqM, pow_mul, pow_mul]
          exact Set.pow_mem_pow hstepN
        · have halt : a < M := lt_of_le_of_ne ha haeq
          have hpart2 : g n ^ b ∈ U₀ := hNlt n b hb
          have hprod : g n ^ q ∈ U₀ ^ (2 * a + 1) := by
            rw [hqeq, pow_add, pow_add, pow_one]
            exact Set.mul_mem_mul hpart1 hpart2
          exact Set.pow_subset_pow_right h1U₀ (by omega) hprod
      rcases Int.eq_nat_or_neg ⌊t * (N n : ℝ)⌋ with ⟨q, hq | hq⟩
      · rw [hq, zpow_natCast]
        exact hchunk q (by simpa [hq] using hnat)
      · rw [hq, zpow_neg, zpow_natCast, ← Set.mem_inv, ← inv_pow, hU₀inv]
        exact hchunk q (by simpa [hq] using hnat)
    obtain ⟨a, -, ha⟩ := exists_tendsto_ultraFilter_of_isCompact hK hmem
    exact ⟨a, ha⟩
  choose γfun hγlim using hconv_pt
  have hadd : ∀ s t : ℝ, γfun (s + t) = γfun s * γfun t := fun s t ↦ by
    have hfl_err : ∀ n : ℕ, ⌊(s + t) * (N n : ℝ)⌋ = ⌊s * (N n : ℝ)⌋ + ⌊t * (N n : ℝ)⌋ ∨
        ⌊(s + t) * (N n : ℝ)⌋ = ⌊s * (N n : ℝ)⌋ + ⌊t * (N n : ℝ)⌋ + 1 := fun n ↦ by
      have h1 := Int.floor_le (s * (N n : ℝ))
      have h2 := Int.lt_floor_add_one (s * (N n : ℝ))
      have h3 := Int.floor_le (t * (N n : ℝ))
      have h4 := Int.lt_floor_add_one (t * (N n : ℝ))
      have hge : ⌊s * (N n : ℝ)⌋ + ⌊t * (N n : ℝ)⌋ ≤ ⌊(s + t) * (N n : ℝ)⌋ := by
        rw [Int.le_floor, Int.cast_add, add_mul]; linarith
      have hlt : ⌊(s + t) * (N n : ℝ)⌋ < ⌊s * (N n : ℝ)⌋ + ⌊t * (N n : ℝ)⌋ + 2 := by
        have hltR : ((⌊(s + t) * (N n : ℝ)⌋ : ℤ) : ℝ) <
            ((⌊s * (N n : ℝ)⌋ + ⌊t * (N n : ℝ)⌋ + 2 : ℤ) : ℝ) := by
          have := Int.floor_le ((s + t) * (N n : ℝ))
          push_cast; linarith
        exact_mod_cast hltR
      omega
    have hlim_err : Tendsto (fun n ↦ g n ^ (⌊(s + t) * (N n : ℝ)⌋ -
        (⌊s * (N n : ℝ)⌋ + ⌊t * (N n : ℝ)⌋) : ℤ)) (ultraFilter : Filter ℕ) (𝓝 1) := by
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro W hW
      have h1W : (1 : G) ∈ W := mem_of_mem_nhds hW
      refine (hglim_uf.eventually hW).mono fun n hgn ↦ ?_
      rcases hfl_err n with h0 | h1
      · rw [h0, sub_self, zpow_zero]; exact h1W
      · rw [h1, add_sub_cancel_left, zpow_one]; exact hgn
    have hprod_lim : Tendsto (fun n ↦ g n ^ (⌊(s + t) * (N n : ℝ)⌋ : ℤ))
        (ultraFilter : Filter ℕ) (𝓝 (γfun s * γfun t)) := by
      have hmul := ((hγlim s).mul (hγlim t)).mul hlim_err
      rw [mul_one] at hmul
      refine hmul.congr fun n ↦ ?_
      rw [← zpow_add, ← zpow_add]
      congr 1; omega
    exact tendsto_nhds_unique (hγlim (s + t)) hprod_lim
  have hmem_Ioo : ∀ t : ℝ, |t| < 1 → γfun t ∈ U₀ := fun t ht ↦ by
    have hev : ∀ᶠ n in (ultraFilter : Filter ℕ), g n ^ (⌊t * (N n : ℝ)⌋ : ℤ) ∈ U₀ := by
      have hNbig : ∀ᶠ n in (ultraFilter : Filter ℕ), (1 : ℝ) / (1 - |t|) < (N n : ℝ) := by
        obtain ⟨M, hM⟩ := exists_nat_gt ((1 : ℝ) / (1 - |t|))
        have huf : ∀ᶠ n in (ultraFilter : Filter ℕ), M ≤ N n :=
          (hN_tendsto.eventually (Filter.eventually_ge_atTop M)).filter_mono huf_le_atTop
        exact huf.mono fun n hn ↦ lt_of_lt_of_le hM (by exact_mod_cast hn)
      refine hNbig.mono fun n hN ↦ hNzpow n _ ?_
      have hpos : 0 < 1 - |t| := by linarith
      have h1 : (1 : ℝ) < (N n : ℝ) * (1 - |t|) := (div_lt_iff₀ hpos).mp hN
      have hfl := Int.floor_le (t * (N n : ℝ))
      have hlt := Int.lt_floor_add_one (t * (N n : ℝ))
      have habs : ((⌊t * (N n : ℝ)⌋.natAbs : ℕ) : ℝ) < (N n : ℝ) := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, abs_lt]
        have htm : |t * (N n : ℝ)| = |t| * (N n : ℝ) := by
          rw [abs_mul, Nat.abs_cast]
        constructor <;> nlinarith [neg_abs_le (t * (N n : ℝ)), le_abs_self (t * (N n : ℝ))]
      exact_mod_cast habs
    exact hU₀c.isClosed.mem_of_tendsto (hγlim t) hev
  have hcont0 : Tendsto γfun (𝓝 0) (𝓝 1) := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro V hV
    obtain ⟨δ, hδpos, hδ⟩ := exists_escapeNorm_lt_imp_mem_of_nss hU₀c h1U₀ hU₀inv hnss hV
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / δ)
    have hkpos : 0 < k + 1 := Nat.succ_pos k
    have hinv_lt : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < δ := by
      have h1 : (1 : ℝ) / δ < ((k + 1 : ℕ) : ℝ) := by
        have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        linarith
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hkpos
      rwa [div_lt_iff₀ hpos, mul_comm, ← div_lt_iff₀ hδpos]
    have hball : Metric.ball (0 : ℝ) ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (by positivity)
    refine Filter.mem_of_superset hball fun t ht ↦ hδ (γfun t) ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hpow_add : ∀ j : ℕ, γfun t ^ j = γfun ((j : ℝ) * t) := fun j ↦ by
      induction j with
      | zero =>
        have h0 : γfun 0 = 1 := by
          have h := hadd 0 0; rw [add_zero] at h
          exact mul_right_cancel (h.symm.trans (one_mul _).symm)
        simp [h0]
      | succ j ih =>
        rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hadd]
    have hmem_j : ∀ j : ℕ, j < k + 1 → γfun t ^ j ∈ U₀ := fun j hj ↦ by
      rw [hpow_add j]
      refine hmem_Ioo ((j : ℝ) * t) ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
      have hjle : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast le_of_lt hj
      have hkposR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hkpos
      calc (j : ℝ) * |t| ≤ ((k + 1 : ℕ) : ℝ) * |t| :=
            mul_le_mul_of_nonneg_right hjle (abs_nonneg t)
        _ < ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
            mul_lt_mul_of_pos_left ht hkposR
        _ = 1 := mul_one_div_cancel (ne_of_gt hkposR)
    exact lt_of_le_of_lt (escapeNorm_le_inv_of_forall_lt hkpos hmem_j) hinv_lt
  have hcont : Continuous γfun := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hshift : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
      have h : ContinuousAt (fun t : ℝ ↦ t - t₀) t₀ :=
        (continuous_id.sub continuous_const).continuousAt
      simpa using h.tendsto
    have hcomp : Tendsto (fun t : ℝ ↦ γfun t₀ * γfun (t - t₀)) (𝓝 t₀) (𝓝 (γfun t₀ * 1)) :=
      (continuous_const_mul (γfun t₀)).continuousAt.tendsto.comp (hcont0.comp hshift)
    rw [mul_one] at hcomp
    refine hcomp.congr fun t ↦ ?_
    rw [← hadd, add_sub_cancel]
  let γ : OneParam G := ⟨γfun, hadd, hcont⟩
  have hIcc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, γ t ∈ U₀ := fun t ht ↦ by
    have hlim_seq : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * t)
        atTop (𝓝 t) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun m ↦ ?_
        simp only [Function.comp_apply]
        push_cast; ring
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ))
          atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub h0
      rw [sub_zero] at h1
      have h2 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
        refine h1.congr fun m ↦ ?_
        have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        push_cast; ring
      simpa [one_mul] using h2.mul_const t
    have hγseq : Tendsto (fun m : ℕ ↦ γ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * t))
        atTop (𝓝 (γ t)) :=
      γ.continuous.continuousAt.tendsto.comp hlim_seq
    refine hU₀c.isClosed.mem_of_tendsto hγseq (Filter.Eventually.of_forall fun m ↦ ?_)
    refine hmem_Ioo _ ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hfrac : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast Nat.lt_succ_self (m + 1)
    have htabs : |t| ≤ 1 := abs_le.mpr ht
    calc ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * |t|
        ≤ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left htabs (by positivity)
      _ < 1 := by linarith
  have h1notint : γ 1 ∉ interior U₀ := by
    have hlim1 : Tendsto (fun n ↦ g n ^ (N n)) (ultraFilter : Filter ℕ) (𝓝 (γ 1)) := by
      refine (hγlim 1).congr fun n ↦ ?_
      rw [one_mul, Int.floor_natCast, zpow_natCast]
    have hev : ∀ᶠ n in (ultraFilter : Filter ℕ), g n ^ (N n) ∈ (interior U₀)ᶜ :=
      Filter.Eventually.of_forall fun n hmem ↦ hNnot n (interior_subset hmem)
    exact isOpen_interior.isClosed_compl.mem_of_tendsto hlim1 hev
  exact ⟨N, γ, hNge1, hNlt, hNnot, hγlim, hIcc, h1notint⟩

/-- Every non-discrete locally compact Hausdorff first-countable topological group with no small
subgroups admits a nontrivial continuous one-parameter subgroup. -/
theorem exists_oneParam_of_not_discrete [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [FirstCountableTopology G] (hnss : TopologicalGroup.HasNoSmallSubgroups G)
    (hnd : ¬ DiscreteTopology G) :
    ∃ γ : OneParam G, γ 1 ≠ 1 := by
  obtain ⟨U, hU, hUbot⟩ := hnss
  obtain ⟨W, hWU, hWo, h1W⟩ := mem_nhds_iff.mp hU
  obtain ⟨K, hKc, h1intK, hKW⟩ := exists_compact_subset hWo h1W
  let U₀ : Set G := K ∩ K⁻¹
  have hU₀c : IsCompact U₀ := hKc.inter_right hKc.inv.isClosed
  have hU₀nhds : U₀ ∈ 𝓝 (1 : G) :=
    Filter.inter_mem (isOpen_interior.mem_nhds h1intK |> Filter.mem_of_superset <| interior_subset)
      (continuous_inv.continuousAt.preimage_mem_nhds
        (by simpa using (Filter.mem_of_superset (isOpen_interior.mem_nhds h1intK) interior_subset)))
  have hU₀inv : U₀⁻¹ = U₀ := by ext x; simp [U₀, and_comm]
  have hU₀nss : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ → H = ⊥ := fun H hH ↦
    hUbot H (hH.trans (Set.inter_subset_left.trans (hKW.trans hWU)))
  have hnot_open : ¬ IsOpen ({1} : Set G) := fun ho ↦ hnd <| by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have h := (Homeomorph.mulLeft x).isOpenMap {1} ho
    simpa using h
  obtain ⟨b, hb⟩ := Filter.exists_antitone_basis (𝓝 (1 : G))
  have hex : ∀ n : ℕ, ∃ x ∈ b n, x ≠ 1 := fun n ↦ by
    by_contra hall
    push Not at hall
    apply hnot_open
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain rfl : y = 1 := hy
    exact Filter.mem_of_superset (hb.mem_of_mem trivial) hall
  choose g hgmem hgne using hex
  have hglim : Tendsto g atTop (𝓝 1) := by
    rw [hb.tendsto_right_iff]
    intro n _
    exact Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hb.antitone hm (hgmem m)⟩
  obtain ⟨_, γ, -, -, -, -, -, h1notint⟩ :=
    exists_oneParam_of_tendsto_one hU₀c hU₀nhds hU₀inv hU₀nss hgne hglim
  exact ⟨γ, fun h1 ↦ h1notint (h1 ▸ mem_interior_iff_mem_nhds.mpr hU₀nhds)⟩

end OneParam

end Group
