module

public import PaperLib.Geometry.Complex.KStability
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Filtrations, Compatible Bases, Valuative Stability Thresholds, and K-Stability

This file develops finite-dimensional filtrations, compatible bases, $m$-basis
type averages, refinement $S$-invariance, volume $S$-invariants, $0 < S(v)$-guarded global, local,
pointwise, and degree-$m$ valuative stability thresholds, Fujita–Li test-configuration equivalences
with `AlgebraicGeometry.IsKSemistableOn` / `AlgebraicGeometry.IsUniformlyKStableOn`, and concrete
`[Nontrivial]` witnesses.

## Main declarations

- `Submodule.IsBoundedFiltration`, `Submodule.filtrationOrder`, `Submodule.filtrationStrict`,
  `Submodule.filtrationGradedDim`, `Submodule.IsCompatibleBasis`, `Submodule.refinedFiltration`,
  `Submodule.filtrationSWeight`, `Submodule.filtrationSInvariant`,
  `Submodule.basisTypeOrderAverage`, `Submodule.mem_filtration_iff_le_filtrationOrder`,
  `Submodule.finite_filtrationJumpSet`, `Submodule.sum_filtrationGradedDim_eq_finrank`,
  `Submodule.exists_isCompatibleBasis_two`, `Submodule.exists_isCompatibleBasis`,
  `Submodule.filtrationSWeight_eq_sum_basis`, `Submodule.sum_filtrationOrder_le_filtrationSWeight`,
  `Submodule.basisTypeOrderAverage_le_filtrationSInvariant`,
  `Submodule.basisTypeOrderAverage_eq_filtrationSInvariant_of_isCompatibleBasis`,
  `Submodule.exists_basis_basisTypeOrderAverage_eq_filtrationSInvariant`,
  `Submodule.isBoundedFiltration_refinedFiltration`, `Submodule.filtrationSWeight_eq_sum_refined`,
  `Submodule.finrank_eq_sum_finrank_quotient`, `Submodule.filtrationSInvariant_eq_refined`,
  `Submodule.filtrationSWeight_le_of_le`, `Submodule.filtrationSInvariant_le_of_le`,
  `Submodule.tendsto_filtrationSInvariant_iff_refined`,
  `Submodule.le_of_tendsto_filtrationSInvariant`.
- `TauCeti.AlgebraicGeometry.volumeSInvariant`, `TauCeti.AlgebraicGeometry.ennrealDeltaThreshold`,
  `TauCeti.AlgebraicGeometry.deltaThreshold`,
  `TauCeti.AlgebraicGeometry.localEnnrealDeltaThreshold`,
  `TauCeti.AlgebraicGeometry.pointEnnrealDeltaThreshold`, `TauCeti.AlgebraicGeometry.ennrealDeltaM`,
  `TauCeti.AlgebraicGeometry.deltaM`, `TauCeti.AlgebraicGeometry.localEnnrealDeltaM`,
  `TauCeti.AlgebraicGeometry.pointEnnrealDeltaM`,
  `TauCeti.AlgebraicGeometry.ComputesDeltaThreshold`,
  `TauCeti.AlgebraicGeometry.IsDeltaKSemistable`,
  `TauCeti.AlgebraicGeometry.IsDeltaUniformlyKStable`,
  `TauCeti.AlgebraicGeometry.ennrealDeltaThreshold_insert_of_nonpos_S`,
  `TauCeti.AlgebraicGeometry.deltaThreshold_eq_sInf`,
  `TauCeti.AlgebraicGeometry.deltaThreshold_eq_sInf_of_pos`,
  `TauCeti.AlgebraicGeometry.isKSemistableOn_iff_isDeltaKSemistable_of_betaCorrespondence`,
  `isUniformlyKStableOn_iff_isDeltaUniformlyKStable_of_betaCorrespondence` (in
  `TauCeti.AlgebraicGeometry`).
- `Submodule.exists_filtration_refinement_witness_rat`,
  `TauCeti.AlgebraicGeometry.exists_deltaThreshold_separation_witness`.
-/

@[expose] public section

open scoped ENNReal

/-! ### Part 1: Finite-Dimensional Filtrations, Compatible Bases, and Refinement $S$-Invariance -/

namespace Submodule

section FiltrationDefs

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- A real-indexed decreasing filtration `ℱ` is **bounded** if it is antitone, exhaustive,
separated, and left-continuous (`∀ t, ℱ t = ⨅ s < t, ℱ s`). -/
def IsBoundedFiltration (ℱ : ℝ → Submodule k V) : Prop :=
  Antitone ℱ ∧ (∃ C₁ : ℝ, ℱ C₁ = ⊤) ∧ (∃ C₂ : ℝ, ℱ C₂ = ⊥) ∧ (∀ t : ℝ, ℱ t = ⨅ s < t, ℱ s)
theorem isBoundedFiltration_def (ℱ : ℝ → Submodule k V) : IsBoundedFiltration ℱ =
    (Antitone ℱ ∧ (∃ C₁, ℱ C₁ = ⊤) ∧ (∃ C₂, ℱ C₂ = ⊥) ∧ (∀ t, ℱ t = ⨅ s < t, ℱ s)) := rfl
@[grind =] theorem isBoundedFiltration_iff (ℱ : ℝ → Submodule k V) : IsBoundedFiltration ℱ ↔
    Antitone ℱ ∧ (∃ C₁, ℱ C₁ = ⊤) ∧ (∃ C₂, ℱ C₂ = ⊥) ∧ (∀ t, ℱ t = ⨅ s < t, ℱ s) := Iff.rfl
/-- The **filtration jumping order** $\sup \{t \mid v \in \mathcal{F}^t V\}$. -/
noncomputable def filtrationOrder (ℱ : ℝ → Submodule k V) (v : V) : ℝ := sSup {t : ℝ | v ∈ ℱ t}
theorem filtrationOrder_def (ℱ : ℝ → Submodule k V) (v : V) :
    filtrationOrder ℱ v = sSup {t : ℝ | v ∈ ℱ t} := rfl
/-- The **strict filtration step** $\mathcal{F}^{> t} V := \bigsqcup_{s > t} \mathcal{F}^s V$. -/
def filtrationStrict (ℱ : ℝ → Submodule k V) (t : ℝ) : Submodule k V := ⨆ s > t, ℱ s
theorem filtrationStrict_def (ℱ : ℝ → Submodule k V) (t : ℝ) :
    filtrationStrict ℱ t = ⨆ s > t, ℱ s := rfl
/-- The **graded jump dimension** $\dim_k(\mathcal{F}^t V) - \dim_k(\mathcal{F}^{> t} V)$. -/
noncomputable def filtrationGradedDim (ℱ : ℝ → Submodule k V) (t : ℝ) : ℕ :=
  Module.finrank k (ℱ t) - Module.finrank k (filtrationStrict ℱ t)
theorem filtrationGradedDim_def (ℱ : ℝ → Submodule k V) (t : ℝ) : filtrationGradedDim ℱ t =
    Module.finrank k (ℱ t) - Module.finrank k (filtrationStrict ℱ t) := rfl
/-- A basis `b` is **compatible** with `ℱ` if every step `ℱ t` is spanned by its basis elements. -/
def IsCompatibleBasis (ℱ : ℝ → Submodule k V) {ι : Type*} (b : Module.Basis ι k V) : Prop :=
  ∀ t : ℝ, ℱ t = Submodule.span k (b '' {i : ι | b i ∈ ℱ t})
theorem isCompatibleBasis_def (ℱ : ℝ → Submodule k V) {ι : Type*} (b : Module.Basis ι k V) :
    IsCompatibleBasis ℱ b = (∀ t : ℝ, ℱ t = Submodule.span k (b '' {i : ι | b i ∈ ℱ t})) := rfl
@[grind =] theorem isCompatibleBasis_iff (ℱ : ℝ → Submodule k V) {ι : Type*}
    (b : Module.Basis ι k V) : IsCompatibleBasis ℱ b ↔
      ∀ t : ℝ, ℱ t = Submodule.span k (b '' {i : ι | b i ∈ ℱ t}) := Iff.rfl
/-- The **refined filtration** induced by `ℱ` on $\mathcal{G}_j / \mathcal{G}_{j+1}$. -/
def refinedFiltration (ℱ : ℝ → Submodule k V) (𝒢 : ℕ → Submodule k V) (j : ℕ) (t : ℝ) :
    Submodule k ((𝒢 j) ⧸ Submodule.comap (𝒢 j).subtype (𝒢 (j + 1))) :=
  Submodule.map (Submodule.mkQ (Submodule.comap (𝒢 j).subtype (𝒢 (j + 1))))
    (Submodule.comap (𝒢 j).subtype (ℱ t ⊓ 𝒢 j))
theorem refinedFiltration_def (ℱ : ℝ → Submodule k V) (𝒢 : ℕ → Submodule k V) (j : ℕ) (t : ℝ) :
    refinedFiltration ℱ 𝒢 j t = Submodule.map
      (Submodule.mkQ (Submodule.comap (𝒢 j).subtype (𝒢 (j + 1))))
      (Submodule.comap (𝒢 j).subtype (ℱ t ⊓ 𝒢 j)) := rfl
/-- The **total filtration $S$-weight** $\sum_{t} t \cdot \dim_k \mathrm{gr}^t_{\mathcal{F}} V$. -/
noncomputable def filtrationSWeight (ℱ : ℝ → Submodule k V) : ℝ :=
  ∑ᶠ t : ℝ, t * (filtrationGradedDim ℱ t : ℝ)
theorem filtrationSWeight_def (ℱ : ℝ → Submodule k V) :
    filtrationSWeight ℱ = ∑ᶠ t : ℝ, t * (filtrationGradedDim ℱ t : ℝ) := rfl
/-- The **normalized degree-$m$ filtration $S$-invariant** $S_m(\mathcal{F})$, guarded to `0`
when `m = 0` or `Module.finrank k V = 0`. -/
noncomputable def filtrationSInvariant (m : ℕ) (ℱ : ℝ → Submodule k V) : ℝ :=
  if m = 0 ∨ Module.finrank k V = 0 then 0
  else filtrationSWeight ℱ / ((m : ℝ) * (Module.finrank k V : ℝ))
theorem filtrationSInvariant_def (m : ℕ) (ℱ : ℝ → Submodule k V) : filtrationSInvariant m ℱ =
    if m = 0 ∨ Module.finrank k V = 0 then 0
    else filtrationSWeight ℱ / ((m : ℝ) * (Module.finrank k V : ℝ)) := rfl
@[simp] theorem filtrationSInvariant_zero_left (ℱ : ℝ → Submodule k V) :
    filtrationSInvariant 0 ℱ = 0 := by simp [filtrationSInvariant_def]
@[simp] theorem filtrationSInvariant_of_finrank_zero (m : ℕ) (ℱ : ℝ → Submodule k V)
    (hV : Module.finrank k V = 0) : filtrationSInvariant m ℱ = 0 := by
  simp [filtrationSInvariant_def, hV]
theorem filtrationSInvariant_of_pos {m : ℕ} (hm : 0 < m) (hV : 0 < Module.finrank k V)
    (ℱ : ℝ → Submodule k V) : filtrationSInvariant m ℱ =
      filtrationSWeight ℱ / ((m : ℝ) * (Module.finrank k V : ℝ)) := by
  simp [filtrationSInvariant_def, hm.ne', hV.ne']
/-- The **$m$-basis type filtration order average**
$\frac{1}{m \dim_k V} \sum_{i \in \iota} \mathrm{ord}_{\mathcal{F}}(b_i)$, guarded to `0` when
`m = 0` or `Module.finrank k V = 0`. -/
noncomputable def basisTypeOrderAverage (m : ℕ) (ℱ : ℝ → Submodule k V)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) : ℝ :=
  if m = 0 ∨ Module.finrank k V = 0 then 0
  else (∑ i : ι, filtrationOrder ℱ (b i)) / ((m : ℝ) * (Module.finrank k V : ℝ))
theorem basisTypeOrderAverage_def (m : ℕ) (ℱ : ℝ → Submodule k V) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k V) : basisTypeOrderAverage m ℱ b =
      if m = 0 ∨ Module.finrank k V = 0 then 0
      else (∑ i : ι, filtrationOrder ℱ (b i)) / ((m : ℝ) * (Module.finrank k V : ℝ)) := rfl
@[simp] theorem basisTypeOrderAverage_zero_left (ℱ : ℝ → Submodule k V) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k V) : basisTypeOrderAverage 0 ℱ b = 0 := by
  simp [basisTypeOrderAverage_def]
@[simp] theorem basisTypeOrderAverage_of_finrank_zero (m : ℕ) (ℱ : ℝ → Submodule k V)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (hV : Module.finrank k V = 0) :
    basisTypeOrderAverage m ℱ b = 0 := by simp [basisTypeOrderAverage_def, hV]
theorem basisTypeOrderAverage_of_pos {m : ℕ} (hm : 0 < m) (hV : 0 < Module.finrank k V)
    (ℱ : ℝ → Submodule k V) {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) :
    basisTypeOrderAverage m ℱ b = (∑ i : ι, filtrationOrder ℱ (b i)) /
      ((m : ℝ) * (Module.finrank k V : ℝ)) := by simp [basisTypeOrderAverage_def, hm.ne', hV.ne']

/-- For any antitone filtration `ℱ`, `filtrationStrict ℱ t ≤ ℱ t`. -/
theorem filtrationStrict_le {ℱ : ℝ → Submodule k V} (hanti : Antitone ℱ) (t : ℝ) :
    filtrationStrict ℱ t ≤ ℱ t := iSup₂_le fun _ hs ↦ hanti hs.le

/-- Membership characterization via `filtrationOrder`: `v ∈ ℱ t ↔ t ≤ filtrationOrder ℱ v`. -/
theorem mem_filtration_iff_le_filtrationOrder {ℱ : ℝ → Submodule k V}
    (hF : IsBoundedFiltration ℱ) {v : V} (hv : v ≠ 0) (t : ℝ) :
    v ∈ ℱ t ↔ t ≤ filtrationOrder ℱ v := by
  obtain ⟨hanti, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, hlcont⟩ := hF
  have hne : {s : ℝ | v ∈ ℱ s}.Nonempty := ⟨C₁, show v ∈ ℱ C₁ by rw [hC₁]; trivial⟩
  have hbdd : BddAbove {s : ℝ | v ∈ ℱ s} := ⟨C₂, fun s hs ↦ by
    by_contra hlt; exact hv ((Submodule.mem_bot k).mp (hC₂ ▸ hanti (not_le.mp hlt).le hs))⟩
  refine ⟨fun hvF ↦ le_csSup hbdd hvF, fun hle ↦ ?_⟩
  rw [hlcont t, Submodule.mem_iInf]; intro s; rw [Submodule.mem_iInf]; intro hst
  obtain ⟨r, hr, hsr⟩ := (lt_csSup_iff hbdd hne).mp (lt_of_lt_of_le hst hle); exact hanti hsr.le hr

/-- Reindexing a compatible basis along an equivalence preserves `IsCompatibleBasis`. -/
theorem IsCompatibleBasis.reindex {ℱ : ℝ → Submodule k V} {ι ι' : Type*}
    {b : Module.Basis ι k V} (hb : IsCompatibleBasis ℱ b) (e : ι ≃ ι') :
    IsCompatibleBasis ℱ (b.reindex e) := fun t ↦ by
  have hset : (b.reindex e) '' {j : ι' | (b.reindex e) j ∈ ℱ t} = b '' {i : ι | b i ∈ ℱ t} := by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Module.Basis.reindex_apply]
    exact ⟨fun ⟨j, hj, hv⟩ ↦ ⟨e.symm j, hj, hv⟩,
      fun ⟨i, hi, hv⟩ ↦ ⟨e i, by simpa using hi, by simpa using hv⟩⟩
  rw [hset, ← hb t]

private lemma existsUnique_nat_step {𝒢 : ℕ → Submodule k V} (hG_anti : Antitone 𝒢)
    (hG_top : 𝒢 0 = ⊤) {N : ℕ} (hG_bot : 𝒢 N = ⊥) {v : V} (hv : v ≠ 0) :
    ∃! j : ℕ, j < N ∧ v ∈ 𝒢 j ∧ v ∉ 𝒢 (j + 1) := by
  classical
  have hN : v ∉ 𝒢 N := fun h ↦ hv ((Submodule.mem_bot k).mp (hG_bot ▸ h))
  have hex : ∃ n : ℕ, v ∉ 𝒢 n := ⟨N, hN⟩
  let m₀ : ℕ := Nat.find hex; have hm₀_not : v ∉ 𝒢 m₀ := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0; exact hm₀_not (by rw [show m₀ = 0 by omega, hG_top]; trivial)
  have hm₀_le : m₀ ≤ N := Nat.find_min' hex hN
  have hm1 : v ∈ 𝒢 (m₀ - 1) := by by_contra hnot; exact Nat.find_min hex (by omega) hnot
  refine ⟨m₀ - 1, ⟨by omega, hm1, by rwa [Nat.sub_add_cancel hm₀_pos]⟩, fun j hj ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hj.2.2 (hG_anti (by omega) hm1)
  · exact hm₀_not (hG_anti (by omega) hj.2.1)

private lemma basis_repr_eq_zero_of_notMem_span {ι : Type*} {b : Module.Basis ι k V}
    {S : Set ι} {v : V} (hv : v ∈ Submodule.span k (b '' S)) {i : ι} (hi : i ∉ S) :
    b.repr v i = 0 := by
  refine Submodule.span_induction (p := fun x _ ↦ b.repr x i = 0) ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by simp [map_add, hx, hy]) (fun _ _ _ hx ↦ by simp [map_smul, hx]) hv
  rintro _ ⟨j, hj, rfl⟩; simp [Module.Basis.repr_self, show j ≠ i from fun h ↦ hi (h ▸ hj)]

private lemma isBoundedFiltration_of_nat {𝒢 : ℕ → Submodule k V}
    (hanti : Antitone 𝒢) (htop : 𝒢 0 = ⊤) (hbot : ∃ N : ℕ, 𝒢 N = ⊥) :
    IsBoundedFiltration (fun t : ℝ ↦ if t ≤ 0 then ⊤ else 𝒢 ⌈t⌉₊) := by
  have hmono : Antitone (fun t : ℝ ↦ if t ≤ 0 then (⊤ : Submodule k V) else 𝒢 ⌈t⌉₊) := by
    intro _ _ hle; dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact hanti (Nat.ceil_mono hle) | linarith
  refine ⟨hmono, ⟨0, by simp⟩, ?_, fun t ↦ le_antisymm (le_iInf₂ fun _ hs ↦ hmono hs.le) ?_⟩
  · obtain ⟨N, hN⟩ := hbot; refine ⟨(N : ℝ), ?_⟩
    by_cases hN0 : N = 0
    · subst hN0; simpa using htop.symm.trans hN
    · simp [not_le.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)), hN]
  · by_cases ht : t ≤ 0
    · simp only [ht, ↓reduceIte]; exact le_top
    · push Not at ht; simp only [not_le.mpr ht, ↓reduceIte]
      let n : ℕ := ⌈t⌉₊; let s : ℝ := (((n - 1 : ℕ) : ℝ) + t) / 2
      have hn_lt : ((n - 1 : ℕ) : ℝ) < t := by
        by_contra hle; have := Nat.ceil_le.mpr (not_lt.mp hle); have := Nat.ceil_pos.mpr ht; omega
      have hs_gt : ((n - 1 : ℕ) : ℝ) < s := by dsimp [s]; linarith
      have hs_ceil : ⌈s⌉₊ = n := by
        have := Nat.lt_ceil.mpr hs_gt; have := Nat.ceil_mono (by dsimp [s]; linarith : s ≤ t); omega
      refine iInf₂_le_of_le s (by dsimp [s]; linarith) ?_
      simp [not_le.mpr (lt_of_le_of_lt (Nat.cast_nonneg (n - 1)) hs_gt), hs_ceil, n]

end FiltrationDefs

section FieldHelpers

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private lemma exists_complement_in {M N : Submodule k V} (hNM : N ≤ M) :
    ∃ W : Submodule k V, W ≤ M ∧ W ⊔ N = M ∧ W ⊓ N = ⊥ := by
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (Submodule.comap M.subtype N)
  have hNmap : Submodule.map M.subtype (Submodule.comap M.subtype N) = N := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hNM]
  exact ⟨Submodule.map M.subtype W', Submodule.map_subtype_le M W',
    by rw [← hNmap, ← Submodule.map_sup, sup_comm, hW'.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype],
    by rw [← hNmap, ← Submodule.map_inf _ M.injective_subtype, inf_comm, hW'.inf_eq_bot,
      Submodule.map_bot]⟩

private lemma sum_fin_sub_antitone : ∀ {r : ℕ} (d : Fin (r + 1) → ℕ), Antitone d →
    ∑ i : Fin r, (d i.castSucc - d i.succ) = d 0 - d (Fin.last r)
  | 0, _, _ => by simp
  | r + 1, d, hd => by
    rw [Fin.sum_univ_castSucc]
    have hih := sum_fin_sub_antitone (fun i : Fin (r + 1) ↦ d i.castSucc)
      (fun _ _ hij ↦ hd (Fin.castSucc_le_castSucc_iff.mpr hij))
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih ⊢; rw [hih]
    have := hd (Fin.le_last (Fin.last r).castSucc); have := hd (Fin.zero_le (Fin.last r).castSucc)
    change (d 0 - d (Fin.last r).castSucc) + (d (Fin.last r).castSucc - d (Fin.last (r + 1))) =
      d 0 - d (Fin.last (r + 1)); omega

private lemma sum_abel_fin : ∀ {m : ℕ} (e : Fin (m + 1) → ℝ) (Δ : Fin (m + 2) → ℝ),
    ∑ j : Fin (m + 1), e j * (Δ j.castSucc - Δ j.succ) =
      e 0 * Δ 0 - e (Fin.last m) * Δ (Fin.last (m + 1)) +
        ∑ j : Fin m, (e j.succ - e j.castSucc) * Δ j.succ.castSucc
  | 0, _, _ => by simp; ring
  | m + 1, e, Δ => by
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hih := sum_abel_fin (fun j : Fin (m + 1) ↦ e j.castSucc)
      (fun j : Fin (m + 2) ↦ Δ j.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last] at hih ⊢; linarith

private lemma two_flag_grid_decomp {p q : ℕ} {F : Fin (p + 1) → Submodule k V}
    {G : Fin (q + 1) → Submodule k V} (hF_anti : Antitone F) (hF_last : F (Fin.last p) = ⊥)
    (hG_anti : Antitone G) (hG_last : G (Fin.last q) = ⊥) :
    ∃ W : Fin p × Fin q → Submodule k V,
      (∀ x, W x ≤ F x.1.castSucc ⊓ G x.2.castSucc) ∧
      (∀ (i₀ : Fin (p + 1)) (j₀ : Fin (q + 1)),
        F i₀ ⊓ G j₀ = ⨆ (x : Fin p × Fin q) (_ : i₀ ≤ x.1.castSucc ∧ j₀ ≤ x.2.castSucc), W x) ∧
      (∀ w : Fin p × Fin q → V, (∀ x, w x ∈ W x) → ∑ x, w x = 0 → ∀ x, w x = 0) := by
  classical
  let N : Fin p → Fin q → Submodule k V := fun i j ↦
    (F i.succ ⊓ G j.castSucc) ⊔ (F i.castSucc ⊓ G j.succ)
  choose W hW_le hW_sup hW_inf using fun x : Fin p × Fin q ↦
    exists_complement_in (sup_le (inf_le_inf_right _ (hF_anti (Fin.castSucc_le_succ x.1)))
      (inf_le_inf_left _ (hG_anti (Fin.castSucc_le_succ x.2))))
  have hspan_grid : ∀ i₀ j₀, F i₀ ⊓ G j₀ =
      ⨆ (x : Fin p × Fin q) (_ : i₀ ≤ x.1.castSucc ∧ j₀ ≤ x.2.castSucc), W x := by
    have haux : ∀ d i₀ j₀, (p - i₀.val) + (q - j₀.val) = d → F i₀ ⊓ G j₀ =
        ⨆ (x : Fin p × Fin q) (_ : i₀ ≤ x.1.castSucc ∧ j₀ ≤ x.2.castSucc), W x := fun d ↦ by
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i₀ j₀ hd; refine le_antisymm ?_
          (iSup₂_le fun x hx ↦ (hW_le x).trans (inf_le_inf (hF_anti hx.1) (hG_anti hx.2)))
        by_cases hi : i₀.val < p
        · by_cases hj : j₀.val < q
          · let i : Fin p := ⟨i₀.val, hi⟩; let j : Fin q := ⟨j₀.val, hj⟩
            rw [show i₀ = i.castSucc from Fin.ext rfl, show j₀ = j.castSucc from Fin.ext rfl,
              ← hW_sup (i, j)]
            refine sup_le (le_iSup₂_of_le (i, j) ⟨le_rfl, le_rfl⟩ le_rfl) (sup_le ?_ ?_)
            · rw [ih _ (by simp [i, j]; omega) i.succ j.castSucc rfl]
              exact iSup₂_le fun x hx ↦
                le_iSup₂_of_le x ⟨(Fin.castSucc_le_succ i).trans hx.1, hx.2⟩ le_rfl
            · rw [ih _ (by simp [i, j]; omega) i.castSucc j.succ rfl]
              exact iSup₂_le fun x hx ↦
                le_iSup₂_of_le x ⟨hx.1, (Fin.castSucc_le_succ j).trans hx.2⟩ le_rfl
          · rw [show j₀ = Fin.last q from Fin.ext (by rw [Fin.val_last]; omega), hG_last]
            simp
        · rw [show i₀ = Fin.last p from Fin.ext (by rw [Fin.val_last]; omega), hF_last]; simp
    exact fun i₀ j₀ ↦ haux _ i₀ j₀ rfl
  refine ⟨W, hW_le, hspan_grid, fun w hw hsum ↦ ?_⟩
  have haux : ∀ m : ℕ, ∀ x : Fin p × Fin q, x.1.val * q + x.2.val = m → w x = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx
      have hlt0 : ∀ y : Fin p × Fin q, y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 < x.2) → w y = 0 := fun y hy ↦
        ih (y.1.val * q + y.2.val) (by
          rw [← hx]; rcases hy with h1 | ⟨h1, h2⟩
          · have : y.1.val + 1 ≤ x.1.val := h1; have : y.2.val < q := y.2.isLt; nlinarith
          · rw [h1]; exact Nat.add_lt_add_left h2 _) y rfl
      let u : V := ∑ y ∈ Finset.univ.filter (fun y : Fin p × Fin q ↦ y.1 = x.1 ∧ x.2 < y.2), w y
      let v : V := ∑ y ∈ Finset.univ.filter (fun y : Fin p × Fin q ↦ x.1 < y.1), w y
      have hsplit : w x + u + v = 0 := by
        rw [← hsum, show w x = ∑ y : Fin p × Fin q, if y = x then w y else 0 by simp]
        simp only [u, v, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rcases lt_trichotomy y.1 x.1 with h1 | h1 | h1
        · simp [hlt0 y (Or.inl h1), show y ≠ x from fun h ↦ ne_of_lt h1 (congrArg Prod.fst h),
            ne_of_lt h1, not_lt_of_gt h1]
        · rcases lt_trichotomy y.2 x.2 with h2 | h2 | h2
          · simp [hlt0 y (Or.inr ⟨h1, h2⟩),
              show y ≠ x from fun h ↦ ne_of_lt h2 (congrArg Prod.snd h), h1, not_lt_of_gt h2]
          · simp [Prod.ext h1 h2]
          · simp [show y ≠ x from fun h ↦ ne_of_gt h2 (congrArg Prod.snd h), h1, h2]
        · simp [show y ≠ x from fun h ↦ ne_of_gt h1 (congrArg Prod.fst h), ne_of_gt h1, h1]
      have hu_mem : u ∈ F x.1.castSucc ⊓ G x.2.succ := Submodule.sum_mem _ fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
        exact ⟨hy1 ▸ (hW_le y (hw y)).1,
          hG_anti (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hy2)) (hW_le y (hw y)).2⟩
      have hv_F : v ∈ F x.1.succ := Submodule.sum_mem _ fun y hy ↦
        hF_anti (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Finset.mem_filter.mp hy).2))
          (hW_le y (hw y)).1
      have hv_G : v ∈ G x.2.castSucc := eq_neg_of_add_eq_zero_right hsplit ▸ Submodule.neg_mem _
        (Submodule.add_mem _ (hW_le x (hw x)).2 (hG_anti (Fin.castSucc_le_succ x.2) hu_mem.2))
      have hwx_N : w x ∈ N x.1 x.2 :=
        eq_neg_of_add_eq_zero_left (by rwa [← add_assoc] : w x + (u + v) = 0) ▸ Submodule.neg_mem _
          (Submodule.add_mem _ (Submodule.mem_sup_right hu_mem)
            (Submodule.mem_sup_left ⟨hv_F, hv_G⟩))
      exact (Submodule.mem_bot k).mp (hW_inf x ▸ ⟨hw x, hwx_N⟩)
  exact fun x ↦ haux _ x rfl

end FieldHelpers

section FiniteDimFiltrations

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private lemma exists_gt_eq_filtrationStrict {ℱ : ℝ → Submodule k V}
    (hF : IsBoundedFiltration ℱ) (t : ℝ) :
    ∃ s₀ : ℝ, t < s₀ ∧ ∀ s : ℝ, t < s → s ≤ s₀ → ℱ s = filtrationStrict ℱ t := by
  let S : Set ℕ := Set.range fun s : {s : ℝ // t < s} ↦ Module.finrank k (ℱ s.1)
  have hSne : S.Nonempty := ⟨Module.finrank k (ℱ (t + 1)), ⟨t + 1, by linarith⟩, rfl⟩
  have hSbdd : BddAbove S := ⟨Module.finrank k V, fun _ ⟨_, h⟩ ↦ h ▸ Submodule.finrank_le _⟩
  obtain ⟨⟨s₀, hs₀⟩, hmax⟩ := Nat.sSup_mem hSne hSbdd; dsimp only at hmax
  have hle_s₀ : ∀ s : ℝ, t < s → ℱ s ≤ ℱ s₀ := fun s hs ↦ (le_or_gt s s₀).elim
    (fun hle ↦ (Submodule.eq_of_le_of_finrank_le (hF.1 hle)
      (hmax.symm ▸ le_csSup hSbdd ⟨⟨s, hs⟩, rfl⟩)).symm.le) (fun hgt ↦ hF.1 hgt.le)
  have hstrict : filtrationStrict ℱ t = ℱ s₀ :=
    le_antisymm (iSup₂_le hle_s₀) (le_iSup₂_of_le s₀ hs₀ le_rfl)
  exact ⟨s₀, hs₀, fun s hts hss₀ ↦ hstrict ▸ le_antisymm (hle_s₀ s hts) (hF.1 hss₀)⟩

private lemma exists_lt_eq_filtration {ℱ : ℝ → Submodule k V}
    (hF : IsBoundedFiltration ℱ) (t : ℝ) :
    ∃ s₁ : ℝ, s₁ < t ∧ ∀ s : ℝ, s₁ ≤ s → s ≤ t → ℱ s = ℱ t := by
  let S : Set ℕ := Set.range fun s : {s : ℝ // s < t} ↦ Module.finrank k (ℱ s.1)
  have hSne : S.Nonempty := ⟨Module.finrank k (ℱ (t - 1)), ⟨t - 1, by linarith⟩, rfl⟩
  obtain ⟨⟨s₁, hs₁⟩, hmin⟩ := Nat.sInf_mem hSne; dsimp only at hmin
  have hs₁_le : ∀ s : ℝ, s < t → ℱ s₁ ≤ ℱ s := fun s hs ↦ (le_or_gt s₁ s).elim
    (fun hle ↦ (Submodule.eq_of_le_of_finrank_le (hF.1 hle)
      (hmin.symm ▸ Nat.sInf_le ⟨⟨s, hs⟩, rfl⟩)).symm.le) (fun hgt ↦ hF.1 hgt.le)
  have hft : ℱ t = ℱ s₁ := le_antisymm (hF.1 hs₁.le) (hF.2.2.2 t ▸ le_iInf₂ hs₁_le)
  exact ⟨s₁, hs₁, fun s hs₁s hst ↦ le_antisymm (hft.symm ▸ hF.1 hs₁s) (hF.1 hst)⟩

private lemma finrank_filtration_lt_of_lt_jump {ℱ : ℝ → Submodule k V}
    (hF : IsBoundedFiltration ℱ) {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (hjump : 0 < filtrationGradedDim ℱ t₁) : Module.finrank k (ℱ t₂) < Module.finrank k (ℱ t₁) := by
  obtain ⟨s₀, hs₀, hseq⟩ := exists_gt_eq_filtrationStrict hF t₁
  have hle : ℱ t₂ ≤ filtrationStrict ℱ t₁ :=
    (hseq (min s₀ t₂) (lt_min hs₀ hlt) (min_le_left s₀ t₂)) ▸ hF.1 (min_le_right s₀ t₂)
  have := Submodule.finrank_mono hle; rw [filtrationGradedDim_def] at hjump; omega

/-- **Finiteness of the jump set**: every bounded filtration `ℱ` on a finite-dimensional vector
space has finitely many jump points `{t : ℝ | 0 < filtrationGradedDim ℱ t}`. -/
theorem finite_filtrationJumpSet {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ) :
    {t : ℝ | 0 < filtrationGradedDim ℱ t}.Finite := by
  have hinj : Set.InjOn (fun t : ℝ ↦ Module.finrank k (ℱ t))
      {t : ℝ | 0 < filtrationGradedDim ℱ t} := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_gt (finrank_filtration_lt_of_lt_jump hF hlt ht₁))
    · rfl
    · exact absurd heq (ne_of_lt (finrank_filtration_lt_of_lt_jump hF hgt ht₂))
  exact Set.Finite.of_finite_image ((Set.finite_Iic (Module.finrank k V)).subset
    (fun _ ⟨_, _, h⟩ ↦ h ▸ Submodule.finrank_le _)) hinj

private lemma filtration_eq_of_no_jump {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ)
    {a b : ℝ} (hab : a ≤ b) (hno : ∀ t ∈ Set.Ico a b, filtrationGradedDim ℱ t = 0) :
    ℱ b = ℱ a := by
  let S : Set ℝ := {x ∈ Set.Icc a b | ℱ x = ℱ a}
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, rfl⟩; have hSbdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  set c : ℝ := sSup S; have hac : a ≤ c := le_csSup hSbdd haS
  have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun _ hx ↦ hx.1.2
  have hcS : c ∈ S := ⟨⟨hac, hcb⟩, by
    by_cases hca : a = c
    · rw [← hca]
    · obtain ⟨s₁, hs₁, hleft⟩ := exists_lt_eq_filtration hF c
      obtain ⟨x, hxS, hs₁x⟩ := (lt_csSup_iff hSbdd ⟨a, haS⟩).mp hs₁
      rw [← hleft x hs₁x.le (le_csSup hSbdd hxS), hxS.2]⟩
  have hcb_eq : c = b := by
    by_contra hne; have hlt : c < b := lt_of_le_of_ne hcb hne
    have hdim0 : Module.finrank k (ℱ c) - Module.finrank k (filtrationStrict ℱ c) = 0 :=
      hno c ⟨hac, hlt⟩
    have hstrict_eq : filtrationStrict ℱ c = ℱ c :=
      Submodule.eq_of_le_of_finrank_le (filtrationStrict_le hF.1 c) (by omega)
    obtain ⟨s₀, hs₀, hright⟩ := exists_gt_eq_filtrationStrict hF c
    have hcx : c < min s₀ b := lt_min hs₀ hlt
    exact not_lt_of_ge (le_csSup hSbdd ⟨⟨hac.trans hcx.le, min_le_right _ _⟩,
      by rw [hright (min s₀ b) hcx (min_le_left _ _), hstrict_eq, hcS.2]⟩) hcx
  exact hcb_eq ▸ hcS.2

private lemma exists_flag_of_isBoundedFiltration {ℱ : ℝ → Submodule k V}
    (hF : IsBoundedFiltration ℱ) :
    ∃ (r : ℕ) (e : Fin r ↪o ℝ) (F : Fin (r + 1) → Submodule k V),
      Antitone F ∧ F 0 = ⊤ ∧ F (Fin.last r) = ⊥ ∧
      (∀ t : ℝ, 0 < filtrationGradedDim ℱ t ↔ t ∈ Set.range e) ∧
      (∀ i : Fin r, ℱ (e i) = F i.castSucc ∧ filtrationStrict ℱ (e i) = F i.succ) ∧
      (∀ t : ℝ, ∃ i : Fin (r + 1), ℱ t = F i) := by
  classical
  let J : Finset ℝ := (finite_filtrationJumpSet hF).toFinset
  let r : ℕ := J.card; let iso : Fin r ≃o J := J.orderIsoOfFin rfl
  let e : Fin r ↪o ℝ := iso.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let F : Fin (r + 1) → Submodule k V := fun i ↦ if h : i.val < r then ℱ (e ⟨i.val, h⟩) else ⊥
  have hrange : ∀ t : ℝ, 0 < filtrationGradedDim ℱ t ↔ t ∈ Set.range e := fun t ↦ by
    rw [show 0 < filtrationGradedDim ℱ t ↔ t ∈ J by simp [J]]
    exact ⟨fun ht ↦ ⟨iso.symm ⟨t, ht⟩, by simp [e]⟩, fun ⟨i, hi⟩ ↦ hi ▸ (iso i).2⟩
  have hnoJump : ∀ {a b : ℝ}, a ≤ b → (∀ l : Fin r, e l ∉ Set.Ico a b) → ℱ b = ℱ a :=
    fun hab h ↦ filtration_eq_of_no_jump hF hab fun t ht ↦ by
      by_contra hne; obtain ⟨l, hl⟩ := (hrange t).mp (Nat.pos_of_ne_zero hne); exact h l (hl ▸ ht)
  have hF_anti : Antitone F := fun i j hij ↦ by
    by_cases hj : j.val < r <;> by_cases hi : i.val < r <;> simp only [F, hi, hj, ↓reduceDIte]
    · exact hF.1 (e.monotone (Fin.mk_le_mk.mpr hij))
    · exfalso; have : i.val ≤ j.val := hij; omega
    · exact bot_le
    · exact le_rfl
  obtain ⟨C₁, hC₁⟩ := hF.2.1; obtain ⟨C₂, hC₂⟩ := hF.2.2.1
  have hbot_of : ∀ x : ℝ, ℱ (max x C₂) = ⊥ := fun x ↦ bot_unique (hC₂ ▸ hF.1 (le_max_right _ _))
  have hF_zero : F 0 = ⊤ := by
    by_cases hr : 0 < r <;> simp only [F, Fin.val_zero, hr, ↓reduceDIte]
    · exact (hnoJump (min_le_right _ _) fun l hl ↦
        not_le_of_gt hl.2 (e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))).trans
        (top_unique (hC₁ ▸ hF.1 (min_le_left _ _)))
    · have heq := hnoJump (le_max_left C₁ C₂) fun l _ ↦ absurd l.isLt (by omega)
      rwa [hbot_of C₁, hC₁] at heq
  have hF_step : ∀ i : Fin r, ℱ (e i) = F i.castSucc ∧ filtrationStrict ℱ (e i) = F i.succ := by
    intro i; refine ⟨by simp [F, i.isLt], ?_⟩
    obtain ⟨s₀, hs₀, hright⟩ := exists_gt_eq_filtrationStrict hF (e i)
    by_cases hnext : i.val + 1 < r <;> simp only [F, Fin.val_succ, hnext, ↓reduceDIte]
    · have ha_gt : e i < min s₀ (e ⟨i.val + 1, hnext⟩) :=
        lt_min hs₀ (e.strictMono (Fin.mk_lt_mk.mpr (by omega)))
      have heq := hnoJump (min_le_right _ _) fun l hl ↦ by
        have h1 : i.val < l.val := e.lt_iff_lt.mp (lt_of_lt_of_le ha_gt hl.1)
        have h2 : l.val < i.val + 1 := e.lt_iff_lt.mp hl.2; omega
      rw [hright _ ha_gt (min_le_left _ _)] at heq; exact heq.symm
    · have heq := hnoJump (le_max_left s₀ C₂) fun l hl ↦ by
        have := e.lt_iff_lt.mp (lt_of_lt_of_le hs₀ hl.1); have := l.isLt; omega
      rw [hbot_of s₀, hright s₀ hs₀ le_rfl] at heq; exact heq.symm
  have hF_surj : ∀ t : ℝ, ∃ i : Fin (r + 1), ℱ t = F i := fun t ↦ by
    by_cases hex : ∃ j : Fin r, t ≤ e j
    · let Sfin : Finset (Fin r) := Finset.univ.filter fun j ↦ t ≤ e j
      have hSne : Sfin.Nonempty := let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨by simp, hj⟩⟩
      let j₀ : Fin r := Sfin.min' hSne
      refine ⟨j₀.castSucc, (hF_step j₀).1 ▸
        (hnoJump (Finset.mem_filter.mp (Finset.min'_mem Sfin hSne)).2 fun l hl ↦
          not_lt_of_ge (Finset.min'_le Sfin l (Finset.mem_filter.mpr ⟨by simp, hl.1⟩))
            (e.lt_iff_lt.mp hl.2)).symm⟩
    · push Not at hex
      exact ⟨Fin.last r, by rw [show F (Fin.last r) = ⊥ by simp [F], ← hbot_of t]
                            exact (hnoJump (le_max_left t C₂) fun l hl ↦
                              not_lt_of_ge hl.1 (hex l)).symm⟩
  exact ⟨r, e, F, hF_anti, hF_zero, by simp [F], hrange, hF_step, hF_surj⟩

/-- **Graded dimension sum formula**: the graded jump dimensions of any bounded filtration `ℱ`
sum to `Module.finrank k V`. -/
theorem sum_filtrationGradedDim_eq_finrank {ℱ : ℝ → Submodule k V}
    (hF : IsBoundedFiltration ℱ) : ∑ᶠ t : ℝ, filtrationGradedDim ℱ t = Module.finrank k V := by
  classical
  obtain ⟨r, e, F, hF_anti, hF_zero, hF_last, hrange, hF_step, _⟩ :=
    exists_flag_of_isBoundedFiltration hF
  have hsupp : Function.support (filtrationGradedDim ℱ) = (Finset.univ.image e : Set ℝ) := by
    ext t; simp [Nat.ne_zero_iff_zero_lt, hrange]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image e) (by rw [hsupp]),
    Finset.sum_image (fun _ _ _ _ hab ↦ e.injective hab)]
  simp_rw [fun i : Fin r ↦ show filtrationGradedDim ℱ (e i) =
      Module.finrank k (F i.castSucc) - Module.finrank k (F i.succ) by
    rw [filtrationGradedDim_def, (hF_step i).1, (hF_step i).2]]
  rw [sum_fin_sub_antitone (fun i ↦ Module.finrank k (F i))
    (fun _ _ hij ↦ Submodule.finrank_mono (hF_anti hij)), hF_zero, hF_last, finrank_top,
    finrank_bot, Nat.sub_zero]

/-- **Simultaneous compatible basis for two bounded filtrations** (Abban--Zhuang): any two bounded
filtrations `ℱ, 𝒢` on a finite-dimensional space `V` admit a common compatible basis. -/
theorem exists_isCompatibleBasis_two {ℱ 𝒢 : ℝ → Submodule k V}
    (hF : IsBoundedFiltration ℱ) (hG : IsBoundedFiltration 𝒢) :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V,
      IsCompatibleBasis ℱ b ∧ IsCompatibleBasis 𝒢 b := by
  classical
  obtain ⟨p, _, F, hF_anti, hF_zero, hF_last, _, _, hF_surj⟩ :=
    exists_flag_of_isBoundedFiltration hF
  obtain ⟨q, _, G, hG_anti, hG_zero, hG_last, _, _, hG_surj⟩ :=
    exists_flag_of_isBoundedFiltration hG
  obtain ⟨W, hW_le, hspan_grid, hindep⟩ := two_flag_grid_decomp hF_anti hF_last hG_anti hG_last
  let bx := fun x : Fin p × Fin q ↦ Module.finBasis k (W x)
  let ι := Σ x : Fin p × Fin q, Fin (Module.finrank k (W x))
  let vec : ι → V := fun ⟨x, l⟩ ↦ (bx x l : V)
  have hlin : LinearIndependent k vec := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hpiece := hindep _
      (fun x ↦ Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (bx x l).2)
      ((Fintype.sum_sigma (fun p : ι ↦ c p • vec p)).symm.trans hc)
    rintro ⟨x, l⟩
    have hsub : ∑ l' : Fin (Module.finrank k (W x)), c ⟨x, l'⟩ • bx x l' = 0 := Subtype.ext <| by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, vec] using hpiece x
    exact Fintype.linearIndependent_iff.mp (bx x).linearIndependent (fun l' ↦ c ⟨x, l'⟩) hsub l
  have hW_span_le : ∀ (S : Submodule k V) (x : Fin p × Fin q),
      W x ≤ S → W x ≤ Submodule.span k (vec '' {idx : ι | vec idx ∈ S}) := fun S x hWS v hv ↦ by
    have hmap : Submodule.map (W x).subtype (Submodule.span k (Set.range (bx x))) ≤
        Submodule.span k (vec '' {idx : ι | vec idx ∈ S}) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨⟨x, l⟩, hWS (bx x l).2, rfl⟩
    exact hmap ⟨⟨v, hv⟩, by rw [(bx x).span_eq]; trivial, rfl⟩
  have hspan_top : Submodule.span k (Set.range vec) = ⊤ := top_unique <| by
    have h00 := hspan_grid 0 0; rw [hF_zero, hG_zero, top_inf_eq] at h00; rw [h00]
    exact iSup₂_le fun x _ ↦
      (hW_span_le ⊤ x le_top).trans (Submodule.span_mono (Set.image_subset_range _ _))
  let B : Module.Basis ι k V := Module.Basis.mk hlin hspan_top.ge
  have hB_eq : (B : ι → V) = vec := by ext idx; simp [B]
  let eFin : ι ≃ Fin (Module.finrank k V) :=
    Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis B])
  have hcomp_grid : ∀ (S : Submodule k V) (i₀ : Fin (p + 1)) (j₀ : Fin (q + 1)),
      S = F i₀ ⊓ G j₀ → S = Submodule.span k (B '' {idx : ι | B idx ∈ S}) := fun S i₀ j₀ hS ↦ by
    refine le_antisymm ?_ (Submodule.span_le.mpr (fun _ ⟨_, h, heq⟩ ↦ heq ▸ h))
    rw [hB_eq]; conv_lhs => rw [hS, hspan_grid i₀ j₀]
    exact iSup₂_le fun x hx ↦
      hW_span_le S x (hS.symm ▸ (hW_le x).trans (inf_le_inf (hF_anti hx.1) (hG_anti hx.2)))
  exact ⟨B.reindex eFin,
    IsCompatibleBasis.reindex (fun t ↦ let ⟨i₀, hi₀⟩ := hF_surj t
      hcomp_grid (ℱ t) i₀ 0 (by rw [hG_zero, inf_top_eq, hi₀])) eFin,
    IsCompatibleBasis.reindex (fun s ↦ let ⟨j₀, hj₀⟩ := hG_surj s
      hcomp_grid (𝒢 s) 0 j₀ (by rw [hF_zero, top_inf_eq, hj₀])) eFin⟩

/-- Every bounded filtration on a finite-dimensional vector space admits a compatible basis. -/
theorem exists_isCompatibleBasis {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ) :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V, IsCompatibleBasis ℱ b :=
  let ⟨b, hb, _⟩ := exists_isCompatibleBasis_two hF hF; ⟨b, hb⟩

private lemma filtrationSWeight_vs_sum_basis {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) :
    (∑ i : ι, filtrationOrder ℱ (b i) ≤ filtrationSWeight ℱ) ∧
      (IsCompatibleBasis ℱ b → filtrationSWeight ℱ = ∑ i : ι, filtrationOrder ℱ (b i)) := by
  classical
  obtain ⟨r, e, F, hF_anti, hF_zero, hF_last, hrange, hF_step, _⟩ :=
    exists_flag_of_isBoundedFiltration hF
  have hord_range : ∀ i : ι, filtrationOrder ℱ (b i) ∈ Set.range e := fun i ↦ by
    set t := filtrationOrder ℱ (b i); rw [← hrange t, filtrationGradedDim_def]
    obtain ⟨s₀, hs₀, hright⟩ := exists_gt_eq_filtrationStrict hF t
    have hlt : filtrationStrict ℱ t < ℱ t := lt_of_le_of_ne (filtrationStrict_le hF.1 t) fun heq ↦
      not_le_of_gt hs₀ ((mem_filtration_iff_le_filtrationOrder hF (b.ne_zero i) s₀).mp
        (by rw [hright s₀ hs₀ le_rfl, heq]
            exact (mem_filtration_iff_le_filtrationOrder hF (b.ne_zero i) t).mpr le_rfl))
    have := Submodule.finrank_lt_finrank_of_lt hlt; omega
  cases r with
  | zero =>
    have : IsEmpty ι := ⟨fun i ↦ b.ne_zero i
      ((Submodule.mem_bot k).mp ((hF_zero.symm.trans hF_last) ▸ Submodule.mem_top))⟩
    have h0 : ∀ t : ℝ, filtrationGradedDim ℱ t = 0 := fun t ↦ by
      by_contra hne; exact Fin.elim0 ((hrange t).mp (Nat.pos_of_ne_zero hne)).choose
    simp [filtrationSWeight_def, h0]
  | succ m =>
    let c : Fin (m + 1 + 1) → ℕ := Fin.lastCases 0 fun j ↦
      (Finset.univ.filter fun i : ι ↦ e j ≤ filtrationOrder ℱ (b i)).card
    let d : Fin (m + 1 + 1) → ℕ := fun j ↦ Module.finrank k (F j)
    have hcd_le : ∀ j : Fin (m + 1 + 1), c j ≤ d j := Fin.lastCases (by simp [c]) fun j ↦ by
      simp only [c, Fin.lastCases_castSucc, d]; rw [← (hF_step j).1]
      have hcard : (Finset.univ.filter fun i : ι ↦ e j ≤ filtrationOrder ℱ (b i)).card =
          Fintype.card {i : ι // b i ∈ ℱ (e j)} := by
        rw [Fintype.card_subtype]; congr 1; ext i
        simpa using (mem_filtration_iff_le_filtrationOrder hF (b.ne_zero i) (e j)).symm
      rw [hcard]
      exact (LinearIndependent.of_comp (ℱ (e j)).subtype
        (b.linearIndependent.comp Subtype.val Subtype.val_injective) :
          LinearIndependent k (fun i : {i : ι // b i ∈ ℱ (e j)} ↦ (⟨b i.1, i.2⟩ : ℱ (e j)))
        ).fintype_card_le_finrank
    have hcd_eq : IsCompatibleBasis ℱ b → ∀ j : Fin (m + 1 + 1), c j = d j := fun hb ↦
      Fin.lastCases (by simp only [c, Fin.lastCases_last, d]; rw [hF_last, finrank_bot]) fun j ↦ by
        simp only [c, Fin.lastCases_castSucc, d]; rw [← (hF_step j).1]
        have hset : (b '' {i : ι | b i ∈ ℱ (e j)}) = Set.range
            (b ∘ (Subtype.val : {i : ι // e j ≤ filtrationOrder ℱ (b i)} → ι)) := by
          ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply,
            Subtype.exists, exists_prop]
          exact exists_congr fun i ↦
            and_congr_left fun _ ↦ mem_filtration_iff_le_filtrationOrder hF (b.ne_zero i) (e j)
        rw [hb (e j), hset,
          finrank_span_eq_card (b.linearIndependent.comp Subtype.val Subtype.val_injective),
          Fintype.card_subtype]
    have hc0 : c 0 = d 0 := by
      dsimp only [c, d]
      rw [show (0 : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc from rfl,
        Fin.lastCases_castSucc, Fin.castSucc_zero, hF_zero, finrank_top]
      have hall : (Finset.univ.filter fun i : ι ↦ e 0 ≤ filtrationOrder ℱ (b i)) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [← mem_filtration_iff_le_filtrationOrder hF (b.ne_zero i), (hF_step 0).1,
          Fin.castSucc_zero, hF_zero]; trivial
      rw [hall, Finset.card_univ, ← Module.finrank_eq_card_basis b]
    have hcfib : ∀ j : Fin (m + 1),
        ((Finset.univ.filter fun i : ι ↦ filtrationOrder ℱ (b i) = e j).card : ℝ) =
          (c j.castSucc : ℝ) - (c j.succ : ℝ) := fun j ↦ by
      have hdisj : Disjoint (Finset.univ.filter fun i : ι ↦ filtrationOrder ℱ (b i) = e j)
          (Finset.univ.filter fun i : ι ↦ e j < filtrationOrder ℱ (b i)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h2) h1.symm
      have hunion : (Finset.univ.filter fun i : ι ↦ e j ≤ filtrationOrder ℱ (b i)) =
          (Finset.univ.filter fun i : ι ↦ filtrationOrder ℱ (b i) = e j) ∪
            (Finset.univ.filter fun i : ι ↦ e j < filtrationOrder ℱ (b i)) := by
        ext i; simp [le_iff_eq_or_lt, eq_comm]
      have hsucc : (Finset.univ.filter fun i : ι ↦ e j < filtrationOrder ℱ (b i)).card =
          c j.succ := by
        by_cases hlt : j.val + 1 < m + 1
        · rw [show j.succ = (⟨j.val + 1, hlt⟩ : Fin (m + 1)).castSucc from Fin.ext rfl]
          simp only [c, Fin.lastCases_castSucc]; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨l, hl⟩ := hord_range i; rw [← hl, e.lt_iff_lt, e.le_iff_le]; exact Iff.rfl
        · rw [show j.succ = Fin.last (m + 1) from Fin.ext (by simp; omega)]
          simp only [c, Fin.lastCases_last, Finset.card_eq_zero]
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          obtain ⟨l, hl⟩ := hord_range i; rw [← hl, e.le_iff_le]; have := l.isLt; omega
      have hnat : (Finset.univ.filter fun i : ι ↦ filtrationOrder ℱ (b i) = e j).card + c j.succ =
          c j.castSucc := by
        rw [← hsucc, ← Finset.card_union_of_disjoint hdisj, ← hunion]; simp [c]
      have : ((Finset.univ.filter fun i : ι ↦ filtrationOrder ℱ (b i) = e j).card : ℝ) +
          (c j.succ : ℝ) = (c j.castSucc : ℝ) := by exact_mod_cast hnat
      linarith
    have hsum_b : ∑ i : ι, filtrationOrder ℱ (b i) =
        ∑ j : Fin (m + 1), e j * ((c j.castSucc : ℝ) - (c j.succ : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image e)
          (g := fun i : ι ↦ filtrationOrder ℱ (b i)) (fun i _ ↦ let ⟨j, hj⟩ := hord_range i
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩) (fun i ↦ filtrationOrder ℱ (b i)),
        Finset.sum_image (fun _ _ _ _ hab ↦ e.injective hab)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2), Finset.sum_const,
          nsmul_eq_mul, mul_comm, hcfib j]
    have hsum_S : filtrationSWeight ℱ =
        ∑ j : Fin (m + 1), e j * ((d j.castSucc : ℝ) - (d j.succ : ℝ)) := by
      have hsupp : Function.support (fun t : ℝ ↦ t * (filtrationGradedDim ℱ t : ℝ)) ⊆
          (Finset.univ.image e : Set ℝ) := fun t ht ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or] at ht
        obtain ⟨j, hj⟩ := (hrange t).mp (Nat.pos_of_ne_zero ht.2)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
      rw [filtrationSWeight_def, finsum_eq_sum_of_support_subset _ hsupp,
        Finset.sum_image (fun _ _ _ _ hab ↦ e.injective hab)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [filtrationGradedDim_def, (hF_step j).1, (hF_step j).2,
          Nat.cast_sub (Submodule.finrank_mono (hF_anti (Fin.castSucc_le_succ j)))]
    let Δ : Fin (m + 1 + 1) → ℝ := fun j ↦ (d j : ℝ) - (c j : ℝ)
    have hdiff : filtrationSWeight ℱ - ∑ i : ι, filtrationOrder ℱ (b i) =
        ∑ j : Fin m, (e j.succ - e j.castSucc) * Δ j.succ.castSucc := by
      have hsub : filtrationSWeight ℱ - ∑ i : ι, filtrationOrder ℱ (b i) =
          ∑ j : Fin (m + 1), e j * (Δ j.castSucc - Δ j.succ) := by
        rw [hsum_S, hsum_b, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [Δ]; ring
      have hΔlast : Δ (Fin.last (m + 1)) = 0 := by
        simp only [Δ, c, Fin.lastCases_last, d]; rw [hF_last, finrank_bot]; ring
      rw [hsub, sum_abel_fin e Δ, show Δ 0 = 0 by dsimp [Δ]; rw [hc0, sub_self], hΔlast]; ring
    refine ⟨sub_nonneg.mp (hdiff ▸ Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (sub_nonneg.mpr (e.monotone (Fin.castSucc_le_succ j)))
        (sub_nonneg.mpr (Nat.cast_le.mpr (hcd_le j.succ.castSucc)))),
      fun hb ↦ sub_eq_zero.mp (hdiff ▸ Finset.sum_eq_zero fun j _ ↦ by simp [Δ, hcd_eq hb])⟩

/-- **Basis evaluation of `filtrationSWeight`** on any `ℱ`-compatible finite basis `b`. -/
theorem filtrationSWeight_eq_sum_basis {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ)
    {ι : Type*} [Fintype ι] {b : Module.Basis ι k V} (hb : IsCompatibleBasis ℱ b) :
    filtrationSWeight ℱ = ∑ i : ι, filtrationOrder ℱ (b i) :=
  (filtrationSWeight_vs_sum_basis hF b).2 hb
/-- **Basis-type upper bound on filtration order sums** for every finite basis `b`. -/
theorem sum_filtrationOrder_le_filtrationSWeight {ℱ : ℝ → Submodule k V}
    (hF : IsBoundedFiltration ℱ) {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) :
    ∑ i : ι, filtrationOrder ℱ (b i) ≤ filtrationSWeight ℱ :=
  (filtrationSWeight_vs_sum_basis hF b).1
/-- Any finite basis `b` has $m$-basis type order average `≤ filtrationSInvariant m ℱ`. -/
theorem basisTypeOrderAverage_le_filtrationSInvariant (m : ℕ) {ℱ : ℝ → Submodule k V}
    (hF : IsBoundedFiltration ℱ) {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) :
    basisTypeOrderAverage m ℱ b ≤ filtrationSInvariant m ℱ := by
  rw [basisTypeOrderAverage_def, filtrationSInvariant_def]
  split_ifs; · exact le_rfl
  · exact div_le_div_of_nonneg_right (sum_filtrationOrder_le_filtrationSWeight hF b) (by positivity)
/-- Every `ℱ`-compatible basis attains `filtrationSInvariant m ℱ`. -/
theorem basisTypeOrderAverage_eq_filtrationSInvariant_of_isCompatibleBasis (m : ℕ)
    {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ) {ι : Type*} [Fintype ι]
    {b : Module.Basis ι k V} (hb : IsCompatibleBasis ℱ b) :
    basisTypeOrderAverage m ℱ b = filtrationSInvariant m ℱ := by
  rw [basisTypeOrderAverage_def, filtrationSInvariant_def]; split_ifs
  · rfl
  · rw [filtrationSWeight_eq_sum_basis hF hb]
/-- There exists a finite basis of `V` attaining `filtrationSInvariant m ℱ`. -/
theorem exists_basis_basisTypeOrderAverage_eq_filtrationSInvariant (m : ℕ)
    {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ) :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V,
      basisTypeOrderAverage m ℱ b = filtrationSInvariant m ℱ :=
  let ⟨b, hb⟩ := exists_isCompatibleBasis hF
  ⟨b, basisTypeOrderAverage_eq_filtrationSInvariant_of_isCompatibleBasis m hF hb⟩

private lemma exists_refined_basis_data {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ)
    {𝒢 : ℕ → Submodule k V} (hG_anti : Antitone 𝒢) (hG_top : 𝒢 0 = ⊤) (hG_bot : ∃ N, 𝒢 N = ⊥) :
    ∃ (b : Module.Basis (Fin (Module.finrank k V)) k V), IsCompatibleBasis ℱ b ∧
      (∀ j : ℕ, ∃ bj : Module.Basis
          {i : Fin (Module.finrank k V) // b i ∈ 𝒢 j ∧ b i ∉ 𝒢 (j + 1)} k
          ((𝒢 j) ⧸ Submodule.comap (𝒢 j).subtype (𝒢 (j + 1))),
        IsBoundedFiltration (refinedFiltration ℱ 𝒢 j) ∧
        IsCompatibleBasis (refinedFiltration ℱ 𝒢 j) bj ∧
        ∀ i, filtrationOrder (refinedFiltration ℱ 𝒢 j) (bj i) = filtrationOrder ℱ (b i.1)) := by
  classical
  let 𝒢R : ℝ → Submodule k V := fun t ↦ if t ≤ 0 then ⊤ else 𝒢 ⌈t⌉₊
  have hGR_nat : ∀ m : ℕ, 𝒢R (m : ℝ) = 𝒢 m := fun m ↦ by
    cases m with
    | zero => simp [𝒢R, hG_top]
    | succ m =>
      simp only [𝒢R, not_le.mpr (Nat.cast_pos.mpr (Nat.succ_pos m)), ↓reduceIte, Nat.ceil_natCast]
  have hGR_bdd : IsBoundedFiltration 𝒢R := isBoundedFiltration_of_nat hG_anti hG_top hG_bot
  obtain ⟨b, hbF, hbG⟩ := exists_isCompatibleBasis_two hF hGR_bdd
  refine ⟨b, hbF, fun j ↦ ?_⟩
  let Q := (𝒢 j) ⧸ Submodule.comap (𝒢 j).subtype (𝒢 (j + 1))
  let π : 𝒢 j →ₗ[k] Q := Submodule.mkQ (Submodule.comap (𝒢 j).subtype (𝒢 (j + 1)))
  let I := {i : Fin (Module.finrank k V) // b i ∈ 𝒢 j ∧ b i ∉ 𝒢 (j + 1)}
  let qvec : I → Q := fun i ↦ π ⟨b i.1, i.2.1⟩
  have hlin : LinearIndependent k qvec := Fintype.linearIndependent_iff.mpr fun c hc i₀ ↦ by
    have hmemG1 : (∑ i : I, c i • b i.1) ∈ 𝒢R ((j + 1 : ℕ) : ℝ) := by
      rw [hGR_nat]
      have hker : (∑ i : I, c i • (⟨b i.1, i.2.1⟩ : 𝒢 j)) ∈
          Submodule.comap (𝒢 j).subtype (𝒢 (j + 1)) := by
        rw [← Submodule.ker_mkQ (Submodule.comap (𝒢 j).subtype (𝒢 (j + 1))), LinearMap.mem_ker,
          map_sum]; simpa only [map_smul, π, qvec] using hc
      simpa only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sum,
        Submodule.coe_smul] using hker
    have h0 := basis_repr_eq_zero_of_notMem_span (hbG ((j + 1 : ℕ) : ℝ) ▸ hmemG1)
      (by rw [Set.mem_ofPred_eq, hGR_nat]; exact i₀.2.2)
    have hsum : (b.repr (∑ i : I, c i • b i.1)) i₀.1 = ∑ i : I, (b.repr (c i • b i.1)) i₀.1 := by
      rw [map_sum]; exact map_sum (Finsupp.lapply (R := k) i₀.1) _ _
    rw [hsum, Finset.sum_eq_single i₀] at h0
    · simpa [Module.Basis.repr_self] using h0
    · exact fun i _ hne ↦ by
        simp [map_smul, Module.Basis.repr_self, show i.1 ≠ i₀.1 from fun h ↦ hne (Subtype.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  have hmkQ_span : ∀ (S : Submodule k V) (v : V) (hvG : v ∈ 𝒢 j),
      (∀ i, b i ∉ S → b.repr v i = 0) →
      π ⟨v, hvG⟩ ∈ Submodule.span k (qvec '' {i : I | b i.1 ∈ S}) := fun S v hvG hvS ↦ by
    have hvG_repr : ∀ i, b i ∉ 𝒢 j → b.repr v i = 0 := fun i hi ↦
      basis_repr_eq_zero_of_notMem_span (hbG (j : ℝ) ▸ (hGR_nat j).symm ▸ hvG)
        (by rwa [Set.mem_ofPred_eq, hGR_nat])
    have hv_eq : (⟨v, hvG⟩ : 𝒢 j) = ∑ i : Fin (Module.finrank k V),
        if h : b i ∈ 𝒢 j then b.repr v i • (⟨b i, h⟩ : 𝒢 j) else 0 := Subtype.ext <| by
      rw [Submodule.coe_sum]; change v = _; conv_lhs => rw [← b.sum_repr v]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hbi : b i ∈ 𝒢 j <;> simp [hbi, hvG_repr i]
    rw [hv_eq, map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hbi : b i ∈ 𝒢 j
    · simp only [hbi, ↓reduceDIte, map_smul]; by_cases hbi1 : b i ∈ 𝒢 (j + 1)
      · simp [show π ⟨b i, hbi⟩ = 0 by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hbi1]
      · by_cases hbiS : b i ∈ S
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hbi, hbi1⟩, hbiS, rfl⟩)
        · simp [hvS i hbiS]
    · simp [hbi]
  have hspan_top : Submodule.span k (Set.range qvec) = ⊤ := top_unique fun q _ ↦ by
    obtain ⟨⟨v, hvG⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    have hmem := hmkQ_span ⊤ v hvG (fun _ h ↦ absurd trivial h)
    rwa [show qvec '' {i : I | b i.1 ∈ (⊤ : Submodule k V)} = Set.range qvec by ext; simp] at hmem
  let bj : Module.Basis I k Q := Module.Basis.mk hlin hspan_top.ge
  have hbj_eq : (bj : I → Q) = qvec := by ext i; simp [bj]
  have href_span : ∀ t : ℝ,
      refinedFiltration ℱ 𝒢 j t = Submodule.span k (bj '' {i : I | b i.1 ∈ ℱ t}) := fun t ↦
    le_antisymm (by
      rintro _ ⟨⟨v, hvG⟩, ⟨hvF, _⟩, rfl⟩; rw [hbj_eq]
      exact hmkQ_span (ℱ t) v hvG (fun i hi ↦ basis_repr_eq_zero_of_notMem_span (hbF t ▸ hvF) hi))
      (Submodule.span_le.mpr fun _ ⟨i, hiF, h⟩ ↦
        h ▸ hbj_eq.symm ▸ ⟨⟨b i.1, i.2.1⟩, ⟨hiF, i.2.1⟩, rfl⟩)
  have hmem_iff : ∀ (i : I) (t : ℝ), bj i ∈ refinedFiltration ℱ 𝒢 j t ↔ b i.1 ∈ ℱ t := fun i t ↦ by
    rw [href_span t]; refine ⟨fun hmem ↦ ?_, fun hiF ↦ Submodule.subset_span ⟨i, hiF, rfl⟩⟩
    by_contra hnot
    have h0 := basis_repr_eq_zero_of_notMem_span hmem hnot; simp [Module.Basis.repr_self] at h0
  obtain ⟨hanti, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, hlcont⟩ := hF
  refine ⟨bj, ⟨fun _ _ hle ↦ Submodule.map_mono (Submodule.comap_mono
        (inf_le_inf_right _ (hanti hle))),
      ⟨C₁, by rw [href_span C₁, hC₁]; simp [bj.span_eq]⟩,
      ⟨C₂, by rw [href_span C₂, hC₂, show {i : I | b i.1 ∈ (⊥ : Submodule k V)} = ∅ by
          ext i; simp [b.ne_zero i.1], Set.image_empty, Submodule.span_empty]⟩,
      fun t ↦ le_antisymm (le_iInf₂ fun _ hs ↦
          Submodule.map_mono (Submodule.comap_mono (inf_le_inf_right _ (hanti hs.le))))
        fun q hq ↦ by
          rw [href_span t, ← bj.sum_repr q]; refine Submodule.sum_mem _ fun i _ ↦ ?_
          by_cases hci : bj.repr q i = 0
          · simp [hci]
          · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
            change b i.1 ∈ ℱ t; rw [hlcont t, Submodule.mem_iInf]; intro s
            rw [Submodule.mem_iInf]; intro hst
            have hqs : q ∈ refinedFiltration ℱ 𝒢 j s := by
              simp only [Submodule.mem_iInf] at hq; exact hq s hst
            by_contra hnot
            exact hci (basis_repr_eq_zero_of_notMem_span (href_span s ▸ hqs) hnot)⟩,
    fun t ↦ (href_span t).trans (by congr 2; ext i; exact (hmem_iff i t).symm),
    fun i ↦ by rw [filtrationOrder_def, filtrationOrder_def]; congr 1; ext t; exact hmem_iff i t⟩

/-- `refinedFiltration ℱ 𝒢 j` on $\mathcal{G}_j / \mathcal{G}_{j+1}$ is a bounded filtration. -/
theorem isBoundedFiltration_refinedFiltration {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ)
    {𝒢 : ℕ → Submodule k V} (hG_anti : Antitone 𝒢) (hG_top : 𝒢 0 = ⊤) (hG_bot : ∃ N, 𝒢 N = ⊥)
    (j : ℕ) : IsBoundedFiltration (refinedFiltration ℱ 𝒢 j) :=
  ((exists_refined_basis_data hF hG_anti hG_top hG_bot).choose_spec.2 j).choose_spec.1

/-- **Exact graded dimension sum along a finite-length $\mathbb{N}$-filtration**. -/
theorem finrank_eq_sum_finrank_quotient {𝒢 : ℕ → Submodule k V}
    (hG_anti : Antitone 𝒢) (hG_top : 𝒢 0 = ⊤) (hG_bot : ∃ N, 𝒢 N = ⊥) :
    Module.finrank k V =
      ∑ᶠ j : ℕ, Module.finrank k ((𝒢 j) ⧸ Submodule.comap (𝒢 j).subtype (𝒢 (j + 1))) := by
  classical
  obtain ⟨N, hN⟩ := hG_bot
  have hsupp : Function.support (fun j : ℕ ↦
      Module.finrank k ((𝒢 j) ⧸ Submodule.comap (𝒢 j).subtype (𝒢 (j + 1)))) ⊆
      (Finset.range N : Set ℕ) := fun j hj ↦ by
    simp only [Function.mem_support, ne_eq] at hj; simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hGj : 𝒢 j = ⊥ := bot_unique (hN ▸ hG_anti (not_lt.mp hge))
    have : Subsingleton (𝒢 j) := by rw [hGj]; infer_instance
    have := Function.Surjective.subsingleton (Submodule.mkQ_surjective
      (Submodule.comap (𝒢 j).subtype (𝒢 (j + 1))))
    exact hj Module.finrank_zero_of_subsingleton
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hstep : ∀ j : ℕ, Module.finrank k ((𝒢 j) ⧸ Submodule.comap (𝒢 j).subtype (𝒢 (j + 1))) =
      Module.finrank k (𝒢 j) - Module.finrank k (𝒢 (j + 1)) := fun j ↦ by
    have := Submodule.finrank_quotient_add_finrank (Submodule.comap (𝒢 j).subtype (𝒢 (j + 1)))
    let f : Submodule.comap (𝒢 j).subtype (𝒢 (j + 1)) →ₗ[k] 𝒢 (j + 1) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have := (LinearEquiv.ofBijective f ⟨fun _ _ hab ↦ Subtype.ext (Subtype.ext
      (by simpa [f] using congrArg Subtype.val hab)),
      fun y ↦ ⟨⟨⟨y.1, hG_anti (Nat.le_succ j) y.2⟩, y.2⟩, rfl⟩⟩).finrank_eq; omega
  simp_rw [hstep]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ Module.finrank k (𝒢 j) - Module.finrank k (𝒢 (j + 1))) N]
  have htel := sum_fin_sub_antitone (fun i : Fin (N + 1) ↦ Module.finrank k (𝒢 i.val))
    (fun _ _ hab ↦ Submodule.finrank_mono (hG_anti hab))
  rw [Fin.val_zero, Fin.val_last, hG_top, hN, finrank_top, finrank_bot, Nat.sub_zero] at htel
  simpa only [Fin.val_castSucc, Fin.val_succ] using htel.symm

/-- **Refinement $S$-weight invariance**: refining `ℱ` along `𝒢` preserves `filtrationSWeight`. -/
theorem filtrationSWeight_eq_sum_refined {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ)
    {𝒢 : ℕ → Submodule k V} (hG_anti : Antitone 𝒢) (hG_top : 𝒢 0 = ⊤) (hG_bot : ∃ N, 𝒢 N = ⊥) :
    filtrationSWeight ℱ = ∑ᶠ j : ℕ, filtrationSWeight (refinedFiltration ℱ 𝒢 j) := by
  classical
  obtain ⟨N, hN⟩ := hG_bot
  obtain ⟨b, hbF, hdata⟩ := exists_refined_basis_data hF hG_anti hG_top ⟨N, hN⟩
  choose bj hbj_bdd hbj_comp hbj_ord using hdata
  have hsupp : Function.support (fun j : ℕ ↦ filtrationSWeight (refinedFiltration ℱ 𝒢 j)) ⊆
      (Finset.range N : Set ℕ) := fun j hj ↦ by
    simp only [Function.mem_support, ne_eq] at hj; simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have : IsEmpty {i : Fin (Module.finrank k V) // b i ∈ 𝒢 j ∧ b i ∉ 𝒢 (j + 1)} :=
      ⟨fun i ↦ b.ne_zero i.1
        ((Submodule.mem_bot k).mp ((bot_unique (hN ▸ hG_anti (not_lt.mp hge))) ▸ i.2.1))⟩
    rw [filtrationSWeight_eq_sum_basis (hbj_bdd j) (hbj_comp j), Finset.univ_eq_empty,
      Finset.sum_empty] at hj; exact hj rfl
  rw [filtrationSWeight_eq_sum_basis hF hbF, finsum_eq_sum_of_support_subset _ hsupp]
  have hterm : ∀ j : ℕ, filtrationSWeight (refinedFiltration ℱ 𝒢 j) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank k V) ↦ b i ∈ 𝒢 j ∧ b i ∉ 𝒢 (j + 1)),
        filtrationOrder ℱ (b i) := fun j ↦ by
    rw [filtrationSWeight_eq_sum_basis (hbj_bdd j) (hbj_comp j)]; simp_rw [hbj_ord j]
    exact (Finset.sum_subtype _ (fun _ ↦ by simp) (fun i ↦ filtrationOrder ℱ (b i))).symm
  simp_rw [hterm]
  choose idxOf hidx_spec hidx_uniq using
    fun i ↦ existsUnique_nat_step hG_anti hG_top hN (b.ne_zero i)
  rw [← Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_range.mpr (hidx_spec i).1)
    (fun i ↦ filtrationOrder ℱ (b i))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h ▸ (hidx_spec i).2,
    fun h ↦ (hidx_uniq i j ⟨Finset.mem_range.mp hj, h⟩).symm⟩

/-- **Refinement $S$-invariant invariance**: `filtrationSInvariant m ℱ` is unchanged after refining
`ℱ` along any finite-length decreasing $\mathbb{N}$-filtration `𝒢`. -/
theorem filtrationSInvariant_eq_refined (m : ℕ) {ℱ : ℝ → Submodule k V} (hF : IsBoundedFiltration ℱ)
    {𝒢 : ℕ → Submodule k V} (hG_anti : Antitone 𝒢) (hG_top : 𝒢 0 = ⊤) (hG_bot : ∃ N, 𝒢 N = ⊥) :
    filtrationSInvariant m ℱ = (∑ᶠ j : ℕ, filtrationSWeight (refinedFiltration ℱ 𝒢 j)) /
      ((m : ℝ) * ((∑ᶠ j : ℕ, Module.finrank k
        ((𝒢 j) ⧸ Submodule.comap (𝒢 j).subtype (𝒢 (j + 1))) : ℕ) : ℝ)) := by
  rw [filtrationSInvariant_def, ← filtrationSWeight_eq_sum_refined hF hG_anti hG_top hG_bot,
    ← finrank_eq_sum_finrank_quotient hG_anti hG_top hG_bot]
  split_ifs with h0; · rcases h0 with rfl | hV <;> simp [*]
  · rfl

/-- **Monotonicity of `filtrationSWeight` under filtration dominance**. -/
theorem filtrationSWeight_le_of_le {ℱ₁ ℱ₂ : ℝ → Submodule k V}
    (hF₁ : IsBoundedFiltration ℱ₁) (hF₂ : IsBoundedFiltration ℱ₂) (hle : ∀ t : ℝ, ℱ₁ t ≤ ℱ₂ t) :
    filtrationSWeight ℱ₁ ≤ filtrationSWeight ℱ₂ := by
  obtain ⟨b, hb₁, hb₂⟩ := exists_isCompatibleBasis_two hF₁ hF₂
  rw [filtrationSWeight_eq_sum_basis hF₁ hb₁, filtrationSWeight_eq_sum_basis hF₂ hb₂]
  exact Finset.sum_le_sum fun i _ ↦
    (mem_filtration_iff_le_filtrationOrder hF₂ (b.ne_zero i) _).mp
      (hle _ ((mem_filtration_iff_le_filtrationOrder hF₁ (b.ne_zero i) _).mpr le_rfl))

/-- **Monotonicity of `filtrationSInvariant` under filtration dominance**. -/
theorem filtrationSInvariant_le_of_le (m : ℕ) {ℱ₁ ℱ₂ : ℝ → Submodule k V}
    (hF₁ : IsBoundedFiltration ℱ₁) (hF₂ : IsBoundedFiltration ℱ₂) (hle : ∀ t : ℝ, ℱ₁ t ≤ ℱ₂ t) :
    filtrationSInvariant m ℱ₁ ≤ filtrationSInvariant m ℱ₂ := by
  rw [filtrationSInvariant_def, filtrationSInvariant_def]
  split_ifs; · exact le_rfl
  · exact div_le_div_of_nonneg_right (filtrationSWeight_le_of_le hF₁ hF₂ hle) (by positivity)

end FiniteDimFiltrations

section AsymptoticRefinement

/-- **Asymptotic limit preservation under refinement**. -/
theorem tendsto_filtrationSInvariant_iff_refined {k : Type*} [Field k]
    {V : ℕ → Type*} [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)]
    [∀ m, FiniteDimensional k (V m)] {ℱ : ∀ m, ℝ → Submodule k (V m)}
    {𝒢 : ∀ m, ℕ → Submodule k (V m)} (hF : ∀ m, IsBoundedFiltration (ℱ m))
    (hG_anti : ∀ m, Antitone (𝒢 m)) (hG_top : ∀ m, 𝒢 m 0 = ⊤) (hG_bot : ∀ m, ∃ N, 𝒢 m N = ⊥)
    {L : ℝ} :
    Filter.Tendsto (fun m ↦ filtrationSInvariant m (ℱ m)) Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun m ↦
          (∑ᶠ j : ℕ, filtrationSWeight (refinedFiltration (ℱ m) (𝒢 m) j)) /
            ((m : ℝ) * ((∑ᶠ j : ℕ, Module.finrank k
              ((𝒢 m j) ⧸ Submodule.comap (𝒢 m j).subtype (𝒢 m (j + 1))) : ℕ) : ℝ)))
        Filter.atTop (nhds L) :=
  Filter.tendsto_congr fun m ↦
    filtrationSInvariant_eq_refined m (hF m) (hG_anti m) (hG_top m) (hG_bot m)

/-- **Asymptotic comparison of filtration $S$-invariants**. -/
theorem le_of_tendsto_filtrationSInvariant {k : Type*} [Field k]
    {V : ℕ → Type*} [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)]
    [∀ m, FiniteDimensional k (V m)] {ℱ₁ ℱ₂ : ∀ m, ℝ → Submodule k (V m)}
    (hF₁ : ∀ m, IsBoundedFiltration (ℱ₁ m)) (hF₂ : ∀ m, IsBoundedFiltration (ℱ₂ m))
    (hle : ∀ᶠ m in Filter.atTop, ∀ t : ℝ, ℱ₁ m t ≤ ℱ₂ m t) {L₁ L₂ : ℝ}
    (hL₁ : Filter.Tendsto (fun m ↦ filtrationSInvariant m (ℱ₁ m)) Filter.atTop (nhds L₁))
    (hL₂ : Filter.Tendsto (fun m ↦ filtrationSInvariant m (ℱ₂ m)) Filter.atTop (nhds L₂)) :
    L₁ ≤ L₂ :=
  le_of_tendsto_of_tendsto hL₁ hL₂
    (hle.mono fun m hm ↦ filtrationSInvariant_le_of_le m (hF₁ m) (hF₂ m) hm)

end AsymptoticRefinement

end Submodule

/-! ### Part 2: Volume $S$-Invariants, Valuative Stability Thresholds, and K-Stability Criteria -/

namespace TauCeti.AlgebraicGeometry

section VolumeSInvariant

/-- The **volume $S$-invariant** $\mathrm{vol}(L)^{-1} \int_0^T \mathrm{vol}(L - t v)\,dt$. -/
noncomputable def volumeSInvariant (volTotal : ℝ) (volFn : ℝ → ℝ) (T : ℝ) : ℝ :=
  volTotal⁻¹ * ∫ t in (0 : ℝ)..T, volFn t
theorem volumeSInvariant_def (volTotal : ℝ) (volFn : ℝ → ℝ) (T : ℝ) :
    volumeSInvariant volTotal volFn T = volTotal⁻¹ * ∫ t in (0 : ℝ)..T, volFn t := rfl
@[simp] theorem volumeSInvariant_zero_bound (volTotal : ℝ) (volFn : ℝ → ℝ) :
    volumeSInvariant volTotal volFn 0 = 0 := by simp [volumeSInvariant_def]
theorem volumeSInvariant_const_mul (volTotal c : ℝ) (volFn : ℝ → ℝ) (T : ℝ) :
    volumeSInvariant volTotal (fun t ↦ c * volFn t) T = c * volumeSInvariant volTotal volFn T := by
  rw [volumeSInvariant_def, volumeSInvariant_def, intervalIntegral.integral_const_mul]; ring
/-- **Scaling homogeneity of `volumeSInvariant`**. -/
theorem volumeSInvariant_smul {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (volTotal : ℝ) (volFn : ℝ → ℝ)
    (T : ℝ) : volumeSInvariant (a * volTotal) (fun t ↦ a * volFn (t / c)) (c * T) =
      c * volumeSInvariant volTotal volFn T := by
  rw [volumeSInvariant_def, volumeSInvariant_def, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left (f := volFn) (a := (0 : ℝ))
    (b := c * T) (inv_ne_zero hc)
  simp only [mul_zero, inv_mul_cancel_left₀ hc, inv_inv, smul_eq_mul] at hcomp
  rw [show (∫ t in (0 : ℝ)..(c * T), volFn (t / c)) = c * ∫ u in (0 : ℝ)..T, volFn u by
    simpa only [div_eq_inv_mul] using hcomp, mul_inv]; field_simp [ha]
/-- **Monotonicity of `volumeSInvariant`** on `[0, T]`. -/
theorem volumeSInvariant_mono {volTotal T : ℝ} (hvol : 0 ≤ volTotal) (hT : 0 ≤ T)
    {volFn₁ volFn₂ : ℝ → ℝ} (hint₁ : IntervalIntegrable volFn₁ MeasureTheory.volume 0 T)
    (hint₂ : IntervalIntegrable volFn₂ MeasureTheory.volume 0 T)
    (hle : ∀ t ∈ Set.Icc 0 T, volFn₁ t ≤ volFn₂ t) :
    volumeSInvariant volTotal volFn₁ T ≤ volumeSInvariant volTotal volFn₂ T :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hT hint₁ hint₂ hle)
    (inv_nonneg.mpr hvol)
/-- Nonnegativity of `volumeSInvariant` on `[0, T]`. -/
theorem volumeSInvariant_nonneg {volTotal T : ℝ} (hvol : 0 ≤ volTotal) (hT : 0 ≤ T)
    {volFn : ℝ → ℝ} (hnonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ volFn t) :
    0 ≤ volumeSInvariant volTotal volFn T :=
  mul_nonneg (inv_nonneg.mpr hvol) (intervalIntegral.integral_nonneg hT hnonneg)

end VolumeSInvariant

section DeltaThresholds

variable {V X : Type*}

/-- Extended valuative stability threshold $\delta^{\infty}(\Omega; A, S)$, guarded by `0 < S v`. -/
noncomputable def ennrealDeltaThreshold (Ω : Set V) (A S : V → ℝ) : ℝ≥0∞ :=
  ⨅ (v ∈ Ω) (_ : 0 < S v), ENNReal.ofReal (A v / S v)
theorem ennrealDeltaThreshold_def (Ω : Set V) (A S : V → ℝ) :
    ennrealDeltaThreshold Ω A S = ⨅ (v ∈ Ω) (_ : 0 < S v), ENNReal.ofReal (A v / S v) := rfl
/-- Real valuative stability threshold `(ennrealDeltaThreshold Ω A S).toReal`. -/
noncomputable def deltaThreshold (Ω : Set V) (A S : V → ℝ) : ℝ :=
  (ennrealDeltaThreshold Ω A S).toReal
theorem deltaThreshold_def (Ω : Set V) (A S : V → ℝ) :
    deltaThreshold Ω A S = (ennrealDeltaThreshold Ω A S).toReal := rfl
/-- Extended local stability threshold $\delta^{\infty}_Z$ along `Z : Set X`. -/
noncomputable def localEnnrealDeltaThreshold (Ω : Set V) (center : V → Set X) (A S : V → ℝ)
    (Z : Set X) : ℝ≥0∞ := ennrealDeltaThreshold {v ∈ Ω | Z ⊆ center v} A S
theorem localEnnrealDeltaThreshold_def (Ω : Set V) (center : V → Set X) (A S : V → ℝ) (Z : Set X) :
    localEnnrealDeltaThreshold Ω center A S Z = ennrealDeltaThreshold {v ∈ Ω | Z ⊆ center v} A S :=
  rfl
/-- Real local stability threshold $\delta_Z$ along `Z : Set X`. -/
noncomputable def localDeltaThreshold (Ω : Set V) (center : V → Set X) (A S : V → ℝ) (Z : Set X) :
    ℝ := (localEnnrealDeltaThreshold Ω center A S Z).toReal
theorem localDeltaThreshold_def (Ω : Set V) (center : V → Set X) (A S : V → ℝ) (Z : Set X) :
    localDeltaThreshold Ω center A S Z = (localEnnrealDeltaThreshold Ω center A S Z).toReal := rfl
/-- Extended pointwise stability threshold $\delta^{\infty}_x$ at `x : X`. -/
noncomputable def pointEnnrealDeltaThreshold (Ω : Set V) (center : V → Set X) (A S : V → ℝ)
    (x : X) : ℝ≥0∞ := localEnnrealDeltaThreshold Ω center A S {x}
theorem pointEnnrealDeltaThreshold_def (Ω : Set V) (center : V → Set X) (A S : V → ℝ) (x : X) :
    pointEnnrealDeltaThreshold Ω center A S x = localEnnrealDeltaThreshold Ω center A S {x} := rfl
/-- Real pointwise stability threshold $\delta_x$ at `x : X`. -/
noncomputable def pointDeltaThreshold (Ω : Set V) (center : V → Set X) (A S : V → ℝ) (x : X) : ℝ :=
  (pointEnnrealDeltaThreshold Ω center A S x).toReal
theorem pointDeltaThreshold_def (Ω : Set V) (center : V → Set X) (A S : V → ℝ) (x : X) :
    pointDeltaThreshold Ω center A S x = (pointEnnrealDeltaThreshold Ω center A S x).toReal := rfl
/-- Extended degree-$m$ stability threshold $\delta^{\infty}_m$. -/
noncomputable def ennrealDeltaM (Ω : Set V) (A : V → ℝ) (S_m : ℕ → V → ℝ) (m : ℕ) : ℝ≥0∞ :=
  ennrealDeltaThreshold Ω A (S_m m)
theorem ennrealDeltaM_def (Ω : Set V) (A : V → ℝ) (S_m : ℕ → V → ℝ) (m : ℕ) :
    ennrealDeltaM Ω A S_m m = ennrealDeltaThreshold Ω A (S_m m) := rfl
/-- Real degree-$m$ stability threshold $\delta_m$. -/
noncomputable def deltaM (Ω : Set V) (A : V → ℝ) (S_m : ℕ → V → ℝ) (m : ℕ) : ℝ :=
  (ennrealDeltaM Ω A S_m m).toReal
theorem deltaM_def (Ω : Set V) (A : V → ℝ) (S_m : ℕ → V → ℝ) (m : ℕ) :
    deltaM Ω A S_m m = (ennrealDeltaM Ω A S_m m).toReal := rfl
/-- Extended local degree-$m$ stability threshold $\delta^{\infty}_{Z,m}$ along `Z`. -/
noncomputable def localEnnrealDeltaM (Ω : Set V) (center : V → Set X) (A : V → ℝ)
    (S_m : ℕ → V → ℝ) (m : ℕ) (Z : Set X) : ℝ≥0∞ := localEnnrealDeltaThreshold Ω center A (S_m m) Z
theorem localEnnrealDeltaM_def (Ω : Set V) (center : V → Set X) (A : V → ℝ) (S_m : ℕ → V → ℝ)
    (m : ℕ) (Z : Set X) : localEnnrealDeltaM Ω center A S_m m Z =
      localEnnrealDeltaThreshold Ω center A (S_m m) Z := rfl
/-- Real local degree-$m$ stability threshold $\delta_{Z,m}$ along `Z`. -/
noncomputable def localDeltaM (Ω : Set V) (center : V → Set X) (A : V → ℝ) (S_m : ℕ → V → ℝ)
    (m : ℕ) (Z : Set X) : ℝ := (localEnnrealDeltaM Ω center A S_m m Z).toReal
theorem localDeltaM_def (Ω : Set V) (center : V → Set X) (A : V → ℝ) (S_m : ℕ → V → ℝ) (m : ℕ)
    (Z : Set X) : localDeltaM Ω center A S_m m Z = (localEnnrealDeltaM Ω center A S_m m Z).toReal :=
  rfl
/-- Extended pointwise degree-$m$ stability threshold $\delta^{\infty}_{x,m}$ at `x`. -/
noncomputable def pointEnnrealDeltaM (Ω : Set V) (center : V → Set X) (A : V → ℝ) (S_m : ℕ → V → ℝ)
    (m : ℕ) (x : X) : ℝ≥0∞ := pointEnnrealDeltaThreshold Ω center A (S_m m) x
theorem pointEnnrealDeltaM_def (Ω : Set V) (center : V → Set X) (A : V → ℝ) (S_m : ℕ → V → ℝ)
    (m : ℕ) (x : X) : pointEnnrealDeltaM Ω center A S_m m x =
      pointEnnrealDeltaThreshold Ω center A (S_m m) x := rfl
/-- Real pointwise degree-$m$ stability threshold $\delta_{x,m}$ at `x`. -/
noncomputable def pointDeltaM (Ω : Set V) (center : V → Set X) (A : V → ℝ) (S_m : ℕ → V → ℝ)
    (m : ℕ) (x : X) : ℝ := (pointEnnrealDeltaM Ω center A S_m m x).toReal
theorem pointDeltaM_def (Ω : Set V) (center : V → Set X) (A : V → ℝ) (S_m : ℕ → V → ℝ) (m : ℕ)
    (x : X) : pointDeltaM Ω center A S_m m x = (pointEnnrealDeltaM Ω center A S_m m x).toReal := rfl
/-- A valuation `v` **computes the stability threshold** if `v ∈ Ω`, `0 < S v`, and
`ENNReal.ofReal (A v / S v) = ennrealDeltaThreshold Ω A S`. -/
def ComputesDeltaThreshold (Ω : Set V) (A S : V → ℝ) (v : V) : Prop :=
  v ∈ Ω ∧ 0 < S v ∧ ENNReal.ofReal (A v / S v) = ennrealDeltaThreshold Ω A S
theorem computesDeltaThreshold_def (Ω : Set V) (A S : V → ℝ) (v : V) :
    ComputesDeltaThreshold Ω A S v =
      (v ∈ Ω ∧ 0 < S v ∧ ENNReal.ofReal (A v / S v) = ennrealDeltaThreshold Ω A S) := rfl
@[grind =] theorem computesDeltaThreshold_iff (Ω : Set V) (A S : V → ℝ) (v : V) :
    ComputesDeltaThreshold Ω A S v ↔
      v ∈ Ω ∧ 0 < S v ∧ ENNReal.ofReal (A v / S v) = ennrealDeltaThreshold Ω A S := Iff.rfl
/-- **Valuative K-semistability** (Fujita--Li): `1 ≤ ennrealDeltaThreshold Ω A S`. -/
def IsDeltaKSemistable (Ω : Set V) (A S : V → ℝ) : Prop := (1 : ℝ≥0∞) ≤ ennrealDeltaThreshold Ω A S
theorem isDeltaKSemistable_def (Ω : Set V) (A S : V → ℝ) :
    IsDeltaKSemistable Ω A S = ((1 : ℝ≥0∞) ≤ ennrealDeltaThreshold Ω A S) := rfl
@[grind =] theorem isDeltaKSemistable_iff (Ω : Set V) (A S : V → ℝ) :
    IsDeltaKSemistable Ω A S ↔ (1 : ℝ≥0∞) ≤ ennrealDeltaThreshold Ω A S := Iff.rfl
/-- **Valuative uniform K-stability** (Fujita--Li): `1 < ennrealDeltaThreshold Ω A S`. -/
def IsDeltaUniformlyKStable (Ω : Set V) (A S : V → ℝ) : Prop :=
  (1 : ℝ≥0∞) < ennrealDeltaThreshold Ω A S
theorem isDeltaUniformlyKStable_def (Ω : Set V) (A S : V → ℝ) :
    IsDeltaUniformlyKStable Ω A S = ((1 : ℝ≥0∞) < ennrealDeltaThreshold Ω A S) := rfl
@[grind =] theorem isDeltaUniformlyKStable_iff (Ω : Set V) (A S : V → ℝ) :
    IsDeltaUniformlyKStable Ω A S ↔ (1 : ℝ≥0∞) < ennrealDeltaThreshold Ω A S := Iff.rfl

@[simp] theorem ennrealDeltaThreshold_empty (A S : V → ℝ) :
    ennrealDeltaThreshold (∅ : Set V) A S = ⊤ := by simp [ennrealDeltaThreshold_def]
@[simp] theorem deltaThreshold_empty (A S : V → ℝ) :
    deltaThreshold (∅ : Set V) A S = 0 := by simp [deltaThreshold_def]
@[simp] theorem localEnnrealDeltaThreshold_empty (Ω : Set V) (center : V → Set X) (A S : V → ℝ) :
    localEnnrealDeltaThreshold Ω center A S ∅ = ennrealDeltaThreshold Ω A S := by
  simp [localEnnrealDeltaThreshold_def]
@[simp] theorem ennrealDeltaM_empty (A : V → ℝ) (S_m : ℕ → V → ℝ) (m : ℕ) :
    ennrealDeltaM (∅ : Set V) A S_m m = ⊤ := ennrealDeltaThreshold_empty A (S_m m)
@[simp] theorem deltaM_empty (A : V → ℝ) (S_m : ℕ → V → ℝ) (m : ℕ) :
    deltaM (∅ : Set V) A S_m m = 0 := deltaThreshold_empty A (S_m m)
@[simp] theorem localEnnrealDeltaM_empty (Ω : Set V) (center : V → Set X) (A : V → ℝ)
    (S_m : ℕ → V → ℝ) (m : ℕ) : localEnnrealDeltaM Ω center A S_m m ∅ = ennrealDeltaM Ω A S_m m :=
  localEnnrealDeltaThreshold_empty Ω center A (S_m m)
theorem deltaThreshold_nonneg (Ω : Set V) (A S : V → ℝ) : 0 ≤ deltaThreshold Ω A S :=
  ENNReal.toReal_nonneg
/-- Lower-bound characterization of `ennrealDeltaThreshold`. -/
theorem le_ennrealDeltaThreshold_iff {Ω : Set V} {A S : V → ℝ} {t : ℝ≥0∞} :
    t ≤ ennrealDeltaThreshold Ω A S ↔ ∀ v ∈ Ω, 0 < S v → t ≤ ENNReal.ofReal (A v / S v) := by
  simp only [ennrealDeltaThreshold_def, le_iInf_iff]
/-- Pointwise upper bound on `ennrealDeltaThreshold` from any `v ∈ Ω` with `0 < S v`. -/
theorem ennrealDeltaThreshold_le {Ω : Set V} {A S : V → ℝ} {v : V} (hv : v ∈ Ω) (hS : 0 < S v) :
    ennrealDeltaThreshold Ω A S ≤ ENNReal.ofReal (A v / S v) := iInf₂_le_of_le v hv (iInf_le _ hS)
theorem ennrealDeltaThreshold_ne_top {Ω : Set V} {A S : V → ℝ} (hΩ : ∃ v ∈ Ω, 0 < S v) :
    ennrealDeltaThreshold Ω A S ≠ ⊤ := let ⟨_, hv₀, hS₀⟩ := hΩ
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ennrealDeltaThreshold_le hv₀ hS₀)
theorem ennrealDeltaThreshold_ne_top_of_pos {Ω : Set V} (hΩ : Ω.Nonempty) {A S : V → ℝ}
    (hS : ∀ v ∈ Ω, 0 < S v) : ennrealDeltaThreshold Ω A S ≠ ⊤ :=
  let ⟨v₀, hv₀⟩ := hΩ; ennrealDeltaThreshold_ne_top ⟨v₀, hv₀, hS v₀ hv₀⟩
/-- Antitonicity of `ennrealDeltaThreshold` in `Ω`. -/
theorem ennrealDeltaThreshold_anti {Ω₁ Ω₂ : Set V} (hsub : Ω₁ ⊆ Ω₂) (A S : V → ℝ) :
    ennrealDeltaThreshold Ω₂ A S ≤ ennrealDeltaThreshold Ω₁ A S :=
  le_ennrealDeltaThreshold_iff.mpr fun _ hv hS ↦ ennrealDeltaThreshold_le (hsub hv) hS
/-- Totalized-default immunity: inserting `v₀` with `S v₀ ≤ 0` preserves `ennrealDeltaThreshold`. -/
theorem ennrealDeltaThreshold_insert_of_nonpos_S {Ω : Set V} {A S : V → ℝ} {v₀ : V}
    (hS₀ : S v₀ ≤ 0) : ennrealDeltaThreshold (insert v₀ Ω) A S = ennrealDeltaThreshold Ω A S :=
  le_antisymm (ennrealDeltaThreshold_anti (Set.subset_insert v₀ Ω) A S)
    (le_ennrealDeltaThreshold_iff.mpr fun _ hv hS ↦ (Set.mem_insert_iff.mp hv).elim
      (fun h ↦ absurd hS (not_lt.mpr (h ▸ hS₀))) (fun hvΩ ↦ ennrealDeltaThreshold_le hvΩ hS))
/-- Antitonicity of `localEnnrealDeltaThreshold` in `Ω`. -/
theorem localEnnrealDeltaThreshold_anti {Ω₁ Ω₂ : Set V} (hsub : Ω₁ ⊆ Ω₂) (center : V → Set X)
    (A S : V → ℝ) (Z : Set X) :
    localEnnrealDeltaThreshold Ω₂ center A S Z ≤ localEnnrealDeltaThreshold Ω₁ center A S Z := by
  apply ennrealDeltaThreshold_anti; exact fun _ hv ↦ ⟨hsub hv.1, hv.2⟩
/-- Monotonicity of `localEnnrealDeltaThreshold` in `Z`. -/
theorem localEnnrealDeltaThreshold_mono (Ω : Set V) (center : V → Set X) (A S : V → ℝ)
    {Z₁ Z₂ : Set X} (hsub : Z₁ ⊆ Z₂) :
    localEnnrealDeltaThreshold Ω center A S Z₁ ≤ localEnnrealDeltaThreshold Ω center A S Z₂ := by
  apply ennrealDeltaThreshold_anti; exact fun _ hv ↦ ⟨hv.1, hsub.trans hv.2⟩
theorem ennrealDeltaM_anti {Ω₁ Ω₂ : Set V} (hsub : Ω₁ ⊆ Ω₂) (A : V → ℝ) (S_m : ℕ → V → ℝ) (m : ℕ) :
    ennrealDeltaM Ω₂ A S_m m ≤ ennrealDeltaM Ω₁ A S_m m := ennrealDeltaThreshold_anti hsub A (S_m m)
theorem localEnnrealDeltaM_anti {Ω₁ Ω₂ : Set V} (hsub : Ω₁ ⊆ Ω₂) (center : V → Set X) (A : V → ℝ)
    (S_m : ℕ → V → ℝ) (m : ℕ) (Z : Set X) :
    localEnnrealDeltaM Ω₂ center A S_m m Z ≤ localEnnrealDeltaM Ω₁ center A S_m m Z :=
  localEnnrealDeltaThreshold_anti hsub center A (S_m m) Z
theorem localEnnrealDeltaM_mono (Ω : Set V) (center : V → Set X) (A : V → ℝ) (S_m : ℕ → V → ℝ)
    (m : ℕ) {Z₁ Z₂ : Set X} (hsub : Z₁ ⊆ Z₂) :
    localEnnrealDeltaM Ω center A S_m m Z₁ ≤ localEnnrealDeltaM Ω center A S_m m Z₂ :=
  localEnnrealDeltaThreshold_mono Ω center A (S_m m) hsub
/-- **Local-to-global infimum duality**: if every `v ∈ Ω` has nonempty center, `δ = ⨅ x, δ_x`. -/
theorem ennrealDeltaThreshold_eq_iInf_point {Ω : Set V} {center : V → Set X}
    (hcenter : ∀ v ∈ Ω, (center v).Nonempty) (A S : V → ℝ) :
    ennrealDeltaThreshold Ω A S = ⨅ x : X, pointEnnrealDeltaThreshold Ω center A S x :=
  le_antisymm (le_iInf fun _ ↦ by apply ennrealDeltaThreshold_anti; exact fun _ h ↦ h.1)
    (le_ennrealDeltaThreshold_iff.mpr fun v hv hS ↦ let ⟨x, hx⟩ := hcenter v hv
      iInf_le_of_le x (ennrealDeltaThreshold_le ⟨hv, Set.singleton_subset_iff.mpr hx⟩ hS))
theorem ennrealDeltaM_eq_iInf_point {Ω : Set V} {center : V → Set X}
    (hcenter : ∀ v ∈ Ω, (center v).Nonempty) (A : V → ℝ) (S_m : ℕ → V → ℝ) (m : ℕ) :
    ennrealDeltaM Ω A S_m m = ⨅ x : X, pointEnnrealDeltaM Ω center A S_m m x :=
  ennrealDeltaThreshold_eq_iInf_point hcenter A (S_m m)
/-- **Scaling homogeneity of `ennrealDeltaThreshold`** under `S ↦ c * S` (`0 < c`). -/
theorem ennrealDeltaThreshold_smul (Ω : Set V) (A S : V → ℝ) {c : ℝ} (hc : 0 < c) :
    ennrealDeltaThreshold Ω A (fun v ↦ c * S v) =
      ENNReal.ofReal c⁻¹ * ennrealDeltaThreshold Ω A S := by
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  have ha0 : ENNReal.ofReal c⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr hc_inv).ne'
  have hmul : ∀ v : V, ENNReal.ofReal (A v / (c * S v)) =
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal (A v / S v) :=
    fun v ↦ by rw [← ENNReal.ofReal_mul hc_inv.le]; congr 1; ring
  refine le_antisymm ?_ (le_ennrealDeltaThreshold_iff.mpr fun v hv hS ↦
    hmul v ▸ mul_le_mul_right (ennrealDeltaThreshold_le hv ((mul_pos_iff_of_pos_left hc).mp hS)) _)
  rw [mul_comm (ENNReal.ofReal c⁻¹), ← ENNReal.div_le_iff ha0 ENNReal.ofReal_ne_top,
    le_ennrealDeltaThreshold_iff]
  intro v hv hS; rw [ENNReal.div_le_iff ha0 ENNReal.ofReal_ne_top, mul_comm, ← hmul v]
  exact ennrealDeltaThreshold_le hv (mul_pos hc hS)
/-- **Real `sInf` realization of `deltaThreshold`** on `{v ∈ Ω | 0 < S v}`. -/
theorem deltaThreshold_eq_sInf {Ω : Set V} {A S : V → ℝ}
    (hΩ : ∃ v ∈ Ω, 0 < S v) (hA : ∀ v ∈ Ω, 0 < S v → 0 ≤ A v) :
    deltaThreshold Ω A S = sInf ((fun v ↦ A v / S v) '' {v ∈ Ω | 0 < S v}) := by
  let Ωpos : Set V := {v ∈ Ω | 0 < S v}
  have himg_ne : ((fun v ↦ A v / S v) '' Ωpos).Nonempty :=
    (let ⟨v, hv, hS⟩ := hΩ; ⟨v, hv, hS⟩ : Ωpos.Nonempty).image _
  have hnn : ∀ v ∈ Ωpos, 0 ≤ A v / S v := fun v hv ↦ div_nonneg (hA v hv.1 hv.2) hv.2.le
  have himg_bdd : BddBelow ((fun v ↦ A v / S v) '' Ωpos) := ⟨0, fun _ ⟨v, hv, h⟩ ↦ h ▸ hnn v hv⟩
  have hsInf_nn : 0 ≤ sInf ((fun v ↦ A v / S v) '' Ωpos) :=
    le_csInf himg_ne fun _ ⟨v, hv, h⟩ ↦ h ▸ hnn v hv
  have hofReal : ennrealDeltaThreshold Ω A S =
      ENNReal.ofReal (sInf ((fun v ↦ A v / S v) '' Ωpos)) :=
    le_antisymm ((ENNReal.le_ofReal_iff_toReal_le (ennrealDeltaThreshold_ne_top hΩ) hsInf_nn).mpr
      (le_csInf himg_ne fun _ ⟨v, hv, h⟩ ↦ h ▸
        ENNReal.toReal_le_of_le_ofReal (hnn v hv) (ennrealDeltaThreshold_le hv.1 hv.2)))
      (le_ennrealDeltaThreshold_iff.mpr fun v hv hS ↦
        ENNReal.ofReal_le_ofReal (csInf_le himg_bdd ⟨v, ⟨hv, hS⟩, rfl⟩))
  rw [deltaThreshold_def, hofReal, ENNReal.toReal_ofReal hsInf_nn]
/-- **Real `sInf` realization of `deltaThreshold`** on `Ω` when `0 < S v` and `0 ≤ A v` on `Ω`. -/
theorem deltaThreshold_eq_sInf_of_pos {Ω : Set V} (hΩ : Ω.Nonempty) {A S : V → ℝ}
    (hS : ∀ v ∈ Ω, 0 < S v) (hA : ∀ v ∈ Ω, 0 ≤ A v) :
    deltaThreshold Ω A S = sInf ((fun v ↦ A v / S v) '' Ω) := by
  have h := deltaThreshold_eq_sInf (let ⟨v, hv⟩ := hΩ; ⟨v, hv, hS v hv⟩) (fun v hv _ ↦ hA v hv)
  rwa [Set.sep_eq_self_iff_mem_true.mpr hS] at h
/-- Uniform K-stability (`1 < δ`) implies K-semistability (`1 ≤ δ`). -/
theorem IsDeltaUniformlyKStable.isDeltaKSemistable {Ω : Set V} {A S : V → ℝ}
    (h : IsDeltaUniformlyKStable Ω A S) : IsDeltaKSemistable Ω A S := le_of_lt h
theorem isDeltaKSemistable_iff_one_le_deltaThreshold {Ω : Set V} {A S : V → ℝ}
    (hΩ : ∃ v ∈ Ω, 0 < S v) : IsDeltaKSemistable Ω A S ↔ (1 : ℝ) ≤ deltaThreshold Ω A S := by
  rw [isDeltaKSemistable_iff, deltaThreshold_def, ← ENNReal.toReal_one]
  exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top (ennrealDeltaThreshold_ne_top hΩ)).symm
theorem isDeltaUniformlyKStable_iff_one_lt_deltaThreshold {Ω : Set V} {A S : V → ℝ}
    (hΩ : ∃ v ∈ Ω, 0 < S v) : IsDeltaUniformlyKStable Ω A S ↔ (1 : ℝ) < deltaThreshold Ω A S := by
  rw [isDeltaUniformlyKStable_iff, deltaThreshold_def, ← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top (ennrealDeltaThreshold_ne_top hΩ)).symm
/-- A valuation computing `ennrealDeltaThreshold` with `0 ≤ A v` realizes `deltaThreshold`. -/
theorem ComputesDeltaThreshold.deltaThreshold_eq {Ω : Set V} {A S : V → ℝ} {v : V}
    (hv : ComputesDeltaThreshold Ω A S v) (hA : 0 ≤ A v) : deltaThreshold Ω A S = A v / S v := by
  rw [deltaThreshold_def, ← hv.2.2, ENNReal.toReal_ofReal (div_nonneg hA hv.2.1.le)]

/-- **Fujita–Li valuative-to-test-configuration K-semistability equivalence**. -/
theorem isKSemistableOn_iff_isDeltaKSemistable_of_betaCorrespondence
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) {T : Set (ℝ × ℝ × ℝ)} {Ω : Set V} {A S : V → ℝ}
    (hS : ∀ v ∈ Ω, 0 < S v)
    (hT_to_Ω : ∀ t ∈ T, ∃ v ∈ Ω, ∃ c : ℝ, 0 < c ∧
      PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant a₀ a₁ t.1 t.2.1 = c * (A v - S v))
    (hΩ_to_T : ∀ v ∈ Ω, ∃ t ∈ T, ∃ c : ℝ, 0 < c ∧
      PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant a₀ a₁ t.1 t.2.1 = c * (A v - S v)) :
    PaperLib.AlgebraicGeometry.IsKSemistableOn a₀ a₁ T ↔ IsDeltaKSemistable Ω A S := by
  rw [PaperLib.AlgebraicGeometry.isKSemistableOn_iff]
  refine ⟨fun ⟨_, hT⟩ ↦ le_ennrealDeltaThreshold_iff.mpr fun v hv hSv ↦ ?_,
    fun hδ ↦ ⟨ha₀, fun t ht ↦ ?_⟩⟩
  · obtain ⟨t, ht, c, hc, hDF⟩ := hΩ_to_T v hv
    have := (mul_nonneg_iff_of_pos_left hc).mp (hDF ▸ hT t ht)
    exact ENNReal.one_le_ofReal.mpr ((one_le_div hSv).mpr (by linarith))
  · obtain ⟨v, hv, c, hc, hDF⟩ := hT_to_Ω t ht
    have hdiv := ENNReal.one_le_ofReal.mp (le_ennrealDeltaThreshold_iff.mp hδ v hv (hS v hv))
    rw [hDF]; exact mul_nonneg hc.le (sub_nonneg.mpr ((one_le_div (hS v hv)).mp hdiv))

/-- **Fujita–Li valuative-to-test-configuration uniform K-stability equivalence**. -/
theorem isUniformlyKStableOn_iff_isDeltaUniformlyKStable_of_betaCorrespondence
    {a₀ a₁ k₁ k₂ c₁ c₂ : ℝ} (ha₀ : 0 < a₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {T : Set (ℝ × ℝ × ℝ)} {Ω : Set V} {A S : V → ℝ}
    (hS : ∀ v ∈ Ω, 0 < S v)
    (hT_to_Ω : ∀ t ∈ T, ∃ v ∈ Ω, ∃ c : ℝ, k₁ ≤ c ∧ c ≤ k₂ ∧
      PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant a₀ a₁ t.1 t.2.1 = c * (A v - S v) ∧
      c₁ * S v ≤ t.2.2 ∧ t.2.2 ≤ c₂ * S v)
    (hΩ_to_T : ∀ v ∈ Ω, ∃ t ∈ T, ∃ c : ℝ, k₁ ≤ c ∧ c ≤ k₂ ∧
      PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant a₀ a₁ t.1 t.2.1 = c * (A v - S v) ∧
      c₁ * S v ≤ t.2.2 ∧ t.2.2 ≤ c₂ * S v) :
    PaperLib.AlgebraicGeometry.IsUniformlyKStableOn a₀ a₁ T ↔ IsDeltaUniformlyKStable Ω A S := by
  rw [PaperLib.AlgebraicGeometry.isUniformlyKStableOn_iff]
  constructor
  · rintro ⟨_, δ, hδ, hT⟩
    let ε : ℝ := δ * c₁ / k₂; have hε : 0 < ε := by positivity
    refine lt_of_lt_of_le (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
      (by linarith) : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + ε))
      (le_ennrealDeltaThreshold_iff.mpr fun v hv hSv ↦ ?_)
    obtain ⟨t, ht, c, hck₁, hck₂, hDF, hnorm₁, _⟩ := hΩ_to_T v hv
    have h1 : δ * (c₁ * S v) ≤ c * (A v - S v) :=
      (mul_le_mul_of_nonneg_left hnorm₁ hδ.le).trans (hDF ▸ hT t ht)
    have hβ_pos : 0 < A v - S v :=
      (mul_pos_iff_of_pos_left (lt_of_lt_of_le hk₁ hck₁)).mp (lt_of_lt_of_le (by positivity) h1)
    have h3 : ε * S v ≤ A v - S v := by
      dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ hk₂]
      nlinarith [mul_le_mul_of_nonneg_right hck₂ hβ_pos.le]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hSv).mpr (by linarith))
  · intro hδ; by_cases htop : ennrealDeltaThreshold Ω A S = ⊤
    · exact ⟨ha₀, 1, one_pos, fun t ht ↦ let ⟨v, hv, _⟩ := hT_to_Ω t ht
        absurd htop (ennrealDeltaThreshold_ne_top ⟨v, hv, hS v hv⟩)⟩
    · have hr : (1 : ℝ) < deltaThreshold Ω A S := by
        simpa [deltaThreshold_def] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hδ
      let ε : ℝ := deltaThreshold Ω A S - 1; have hε : 0 < ε := sub_pos.mpr hr
      refine ⟨ha₀, k₁ * ε / c₂, by positivity, fun t ht ↦ ?_⟩
      obtain ⟨v, hv, c, hck₁, _, hDF, _, hnorm₂⟩ := hT_to_Ω t ht
      have hdiv : 1 + ε ≤ A v / S v := by
        have : deltaThreshold Ω A S ≤ A v / S v := by
          by_contra hlt; push Not at hlt
          have hle_enn : ENNReal.ofReal (deltaThreshold Ω A S) ≤ ENNReal.ofReal (A v / S v) :=
            (ENNReal.ofReal_toReal htop).symm ▸ ennrealDeltaThreshold_le hv (hS v hv)
          exact not_lt_of_ge hle_enn
            ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < deltaThreshold Ω A S)).mpr hlt)
        dsimp [ε]; linarith
      have hβ : ε * S v ≤ A v - S v := by have := (le_div_iff₀ (hS v hv)).mp hdiv; linarith
      rw [hDF]
      calc k₁ * ε / c₂ * t.2.2 ≤ k₁ * ε / c₂ * (c₂ * S v) :=
            mul_le_mul_of_nonneg_left hnorm₂ (by positivity)
        _ = k₁ * (ε * S v) := by field_simp [hc₂.ne']
        _ ≤ c * (A v - S v) := (mul_le_mul_of_nonneg_left hβ hk₁.le).trans
            (mul_le_mul_of_nonneg_right hck₁ (le_trans (mul_nonneg hε.le (hS v hv).le) hβ))

end DeltaThresholds

end TauCeti.AlgebraicGeometry

/-! ### Part 3: Concrete `[Nontrivial]` Witnesses for Filtrations and Stability Thresholds -/

namespace Submodule

section FiltrationWitness

private def diagLineRat : Submodule ℚ (ℚ × ℚ) := Submodule.span ℚ {((1 : ℚ), (1 : ℚ))}
private def sampleDiagNat (j : ℕ) : Submodule ℚ (ℚ × ℚ) :=
  match j with | 0 | 1 => ⊤ | 2 | 3 => diagLineRat | _ => ⊥
private def sampleNatFiltrationRat (j : ℕ) : Submodule ℚ (ℚ × ℚ) :=
  match j with | 0 => ⊤ | 1 => Submodule.span ℚ {((1 : ℚ), (0 : ℚ))} | _ => ⊥

/-- Concrete `[Nontrivial]` two-filtration refinement witness on `ℚ × ℚ`. -/
theorem exists_filtration_refinement_witness_rat :
    ∃ (ℱ : ℝ → Submodule ℚ (ℚ × ℚ)) (𝒢 : ℕ → Submodule ℚ (ℚ × ℚ))
      (b₁ b₂ : Module.Basis (Unit ⊕ Unit) ℚ (ℚ × ℚ)),
      IsBoundedFiltration ℱ ∧ ¬ IsBoundedFiltration (fun _ : ℝ ↦ (⊤ : Submodule ℚ (ℚ × ℚ))) ∧
      IsCompatibleBasis ℱ b₁ ∧ ¬ IsCompatibleBasis ℱ b₂ ∧ filtrationSWeight ℱ = 4 ∧
      (∑ᶠ j : ℕ, filtrationSWeight (refinedFiltration ℱ 𝒢 j)) = 4 := by
  let ℱ : ℝ → Submodule ℚ (ℚ × ℚ) := fun t ↦ if t ≤ 0 then ⊤ else sampleDiagNat ⌈t⌉₊
  have hF_nat : Antitone sampleDiagNat := fun a b hab ↦ by
    match a, b with
    | 0, _ | 1, _ => exact le_top | 2, 0 | 2, 1 | 3, 0 | 3, 1 => omega
    | 2, 2 | 2, 3 | 3, 2 | 3, 3 => exact le_rfl | 2, _ + 4 | 3, _ + 4 => exact bot_le
    | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, 3 => omega | _ + 4, _ + 4 => exact le_rfl
  have hF : IsBoundedFiltration ℱ := isBoundedFiltration_of_nat hF_nat rfl ⟨4, rfl⟩
  have hF_eq : ∀ t : ℝ, ℱ t = if t ≤ 1 then ⊤ else if t ≤ 3 then diagLineRat else ⊥ := fun t ↦ by
    dsimp only [ℱ]; by_cases h0 : t ≤ 0; · simp [h0, show t ≤ 1 by linarith]
    simp only [h0, ↓reduceIte]; push Not at h0; by_cases h1 : t ≤ 1
    · have : ⌈t⌉₊ = 1 := by
        have := Nat.ceil_pos.mpr h0
        have := Nat.ceil_le.mpr (show t ≤ ((1 : ℕ) : ℝ) by simpa using h1); omega
      simp [h1, this, sampleDiagNat]
    · by_cases h3 : t ≤ 3
      · have : ⌈t⌉₊ = 2 ∨ ⌈t⌉₊ = 3 := by
          have := Nat.lt_ceil.mpr (show ((1 : ℕ) : ℝ) < t by simpa using not_le.mp h1)
          have := Nat.ceil_le.mpr (show t ≤ ((3 : ℕ) : ℝ) by simpa using h3); omega
        rcases this with h | h <;> simp [h1, h3, h, sampleDiagNat]
      · rcases Nat.exists_eq_add_of_le (Nat.lt_ceil.mpr
          (show ((3 : ℕ) : ℝ) < t by simpa using not_le.mp h3)) with ⟨k, hk⟩
        simp [h1, h3, hk, Nat.add_comm 4 k, sampleDiagNat]
  let b₂ := (Module.Basis.singleton Unit ℚ).prod (Module.Basis.singleton Unit ℚ)
  let shear : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun p ↦ (p.1 + p.2, p.2), invFun := fun p ↦ (p.1 - p.2, p.2)
      map_add' := fun _ _ ↦ Prod.ext (by dsimp; ring) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by simp [mul_add]) rfl
      left_inv := fun _ ↦ Prod.ext (by ring) rfl, right_inv := fun _ ↦ Prod.ext (by ring) rfl }
  let b₁ := b₂.map shear
  have hb₁ : b₁ (Sum.inl ()) = (1, 0) ∧ b₁ (Sum.inr ()) = (1, 1) := by simp [b₁, b₂, shear]
  have hb₂ : b₂ (Sum.inl ()) = (1, 0) ∧ b₂ (Sum.inr ()) = (0, 1) := by simp [b₂]
  have hdiag : ∀ p : ℚ × ℚ, p ∈ diagLineRat → p.1 = p.2 := fun p hp ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp; simp
  have h10 : ((1 : ℚ), (0 : ℚ)) ∉ diagLineRat := fun h ↦ by have := hdiag _ h; norm_num at this
  have h01 : ((0 : ℚ), (1 : ℚ)) ∉ diagLineRat := fun h ↦ by have := hdiag _ h; norm_num at this
  have h11 : ((1 : ℚ), (1 : ℚ)) ∈ diagLineRat := Submodule.subset_span (Set.mem_singleton _)
  have hb₁_comp : IsCompatibleBasis ℱ b₁ := fun t ↦ by
    rw [hF_eq t]; split_ifs
    · rw [show b₁ '' {i | b₁ i ∈ (⊤ : Submodule ℚ (ℚ × ℚ))} = Set.range b₁ by ext; simp, b₁.span_eq]
    · rw [show b₁ '' {i | b₁ i ∈ diagLineRat} = {((1 : ℚ), (1 : ℚ))} by
        ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨i, hi, hx⟩ ↦ ?_, fun hx ↦ ⟨Sum.inr (), hb₁.2.symm ▸ h11, hx ▸ hb₁.2⟩⟩
        rcases i with ⟨⟩ | ⟨⟩; · exact absurd (hb₁.1 ▸ hi) h10
        · exact hx ▸ hb₁.2, diagLineRat]
    · rw [show b₁ '' {i | b₁ i ∈ (⊥ : Submodule ℚ (ℚ × ℚ))} = ∅ by ext; simp [b₁.ne_zero],
        Submodule.span_empty]
  have hb₂_not : ¬ IsCompatibleBasis ℱ b₂ := fun hcomp ↦ by
    have h2 := hcomp 2
    rw [hF_eq 2, show (if (2 : ℝ) ≤ 1 then ⊤ else if (2 : ℝ) ≤ 3 then diagLineRat else ⊥) =
        diagLineRat by norm_num, show {i | b₂ i ∈ diagLineRat} = ∅ by
        ext i; rcases i with ⟨⟩ | ⟨⟩ <;> simp [hb₂.1, hb₂.2, h10, h01],
      Set.image_empty, Submodule.span_empty] at h2
    exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot ℚ).mp (h2 ▸ h11)))
  have hnot_top : ¬ IsBoundedFiltration (fun _ : ℝ ↦ (⊤ : Submodule ℚ (ℚ × ℚ))) :=
    fun ⟨_, _, ⟨_, hC₂⟩, _⟩ ↦ one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot ℚ).mp
      (show ((1 : ℚ), (0 : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) from hC₂ ▸ Submodule.mem_top)))
  have hord : ∀ (v : ℚ × ℚ) (c : ℝ), v ≠ 0 → v ∈ ℱ c → (∀ t > c, v ∉ ℱ t) →
      filtrationOrder ℱ v = c := fun v c hv hmem hnot ↦ le_antisymm (by
    by_contra hgt; push Not at hgt; exact hnot ((c + filtrationOrder ℱ v) / 2) (by linarith)
      ((mem_filtration_iff_le_filtrationOrder hF hv _).mpr (by linarith)))
    ((mem_filtration_iff_le_filtrationOrder hF hv c).mp hmem)
  have hordL : filtrationOrder ℱ (b₁ (Sum.inl ())) = 1 :=
    hord _ 1 (b₁.ne_zero _) (by rw [hF_eq]; simp) fun t ht hmem ↦ by
      rw [hF_eq] at hmem; simp only [not_le.mpr ht, ↓reduceIte] at hmem
      split_ifs at hmem; · exact h10 (hb₁.1 ▸ hmem)
      · exact b₁.ne_zero _ ((Submodule.mem_bot ℚ).mp hmem)
  have hordR : filtrationOrder ℱ (b₁ (Sum.inr ())) = 3 :=
    hord _ 3 (b₁.ne_zero _) (by rw [hF_eq]; norm_num; rwa [hb₁.2]) fun t ht hmem ↦ by
      rw [hF_eq] at hmem; simp only [show ¬ t ≤ 1 by linarith, show ¬ t ≤ 3 by linarith,
        ↓reduceIte] at hmem; exact b₁.ne_zero _ ((Submodule.mem_bot ℚ).mp hmem)
  have hSw : filtrationSWeight ℱ = 4 := by
    rw [filtrationSWeight_eq_sum_basis hF hb₁_comp, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Finset.sum_singleton, hordL, hordR]; norm_num
  have hG_anti : Antitone sampleNatFiltrationRat := fun a b hab ↦ by
    match a, b with
    | 0, _ => exact le_top | 1, 0 => omega | 1, 1 => exact le_rfl | 1, _ + 2 => exact bot_le
    | _ + 2, 0 | _ + 2, 1 => omega | _ + 2, _ + 2 => exact le_rfl
  exact ⟨ℱ, sampleNatFiltrationRat, b₁, b₂, hF, hnot_top, hb₁_comp, hb₂_not, hSw,
    (filtrationSWeight_eq_sum_refined hF hG_anti rfl ⟨2, rfl⟩).symm.trans hSw⟩

end FiltrationWitness

end Submodule

namespace TauCeti.AlgebraicGeometry

section DeltaThresholdWitness

/-- Concrete `[Nontrivial]` separation witness exercising `IsDeltaKSemistable` vs.
`IsDeltaUniformlyKStable`, `ComputesDeltaThreshold`, totalized-default immunity at $S(v_0) = 0$,
and the Fujita–Li bridge to `IsKSemistableOn` / `IsUniformlyKStableOn`. -/
theorem exists_deltaThreshold_separation_witness :
    let Ω : Set (Fin 2) := Set.univ; let S : Fin 2 → ℝ := ![2, 2]
    let A₁ : Fin 2 → ℝ := ![3, 2]; let A₂ : Fin 2 → ℝ := ![3, 4]; let A₃ : Fin 2 → ℝ := ![1, 2]
    let Ω₃ : Set (Fin 3) := {0, 1}; let S₃ : Fin 3 → ℝ := ![2, 2, 0]
    let A₃' : Fin 3 → ℝ := ![3, 4, 0]
    let mkT (A : Fin 2 → ℝ) : Set (ℝ × ℝ × ℝ) :=
      Set.range fun v : Fin 2 ↦ (0, (A v - S v) / 2, S v)
    (deltaThreshold Ω A₁ S = 1 ∧ IsDeltaKSemistable Ω A₁ S ∧ ¬ IsDeltaUniformlyKStable Ω A₁ S ∧
      ComputesDeltaThreshold Ω A₁ S 1 ∧ ¬ ComputesDeltaThreshold Ω A₁ S 0) ∧
    (deltaThreshold Ω A₂ S = 3 / 2 ∧ IsDeltaUniformlyKStable Ω A₂ S) ∧
    ¬ IsDeltaKSemistable Ω A₃ S ∧ (deltaThreshold (insert (2 : Fin 3) Ω₃) A₃' S₃ = 3 / 2) ∧
    (PaperLib.AlgebraicGeometry.IsKSemistableOn 1 0 (mkT A₁) ∧
      ¬ PaperLib.AlgebraicGeometry.IsUniformlyKStableOn 1 0 (mkT A₁) ∧
      PaperLib.AlgebraicGeometry.IsUniformlyKStableOn 1 0 (mkT A₂) ∧
      ¬ PaperLib.AlgebraicGeometry.IsKSemistableOn 1 0 (mkT A₃)) := by
  dsimp only; let Ω : Set (Fin 2) := Set.univ; let S : Fin 2 → ℝ := ![2, 2]
  have hSpos : ∀ v ∈ Ω, 0 < S v := fun v _ ↦ by fin_cases v <;> norm_num [S]
  have hδ₁ : ennrealDeltaThreshold Ω ![3, 2] S = 1 :=
    le_antisymm ((ennrealDeltaThreshold_le (v := (1 : Fin 2)) trivial (by norm_num [S])).trans
      (by norm_num [S])) (le_ennrealDeltaThreshold_iff.mpr fun v _ _ ↦ by
        fin_cases v <;> norm_num [S, ENNReal.one_le_ofReal])
  have hδ₂ : ennrealDeltaThreshold Ω ![3, 4] S = ENNReal.ofReal (3 / 2) :=
    le_antisymm ((ennrealDeltaThreshold_le (v := (0 : Fin 2)) trivial (by norm_num [S])).trans
      (by norm_num [S])) (le_ennrealDeltaThreshold_iff.mpr fun v _ _ ↦ by
        fin_cases v; · norm_num [S]
        · exact ENNReal.ofReal_le_ofReal (by norm_num [S]))
  have hss₁ : IsDeltaKSemistable Ω ![3, 2] S := by rw [isDeltaKSemistable_iff, hδ₁]
  have hnu₁ : ¬ IsDeltaUniformlyKStable Ω ![3, 2] S := by
    rw [isDeltaUniformlyKStable_iff, hδ₁]; exact lt_irrefl _
  have hu₂ : IsDeltaUniformlyKStable Ω ![3, 4] S := by
    rw [isDeltaUniformlyKStable_iff, hδ₂, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hns₃ : ¬ IsDeltaKSemistable Ω ![1, 2] S := fun hle ↦ by
    have h12 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := hle.trans
      ((ennrealDeltaThreshold_le (v := (0 : Fin 2)) trivial (by norm_num [S])).trans
        (by norm_num [S]))
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h12; norm_num at h12
  have hguard : deltaThreshold (insert (2 : Fin 3) ({0, 1} : Set (Fin 3))) ![3, 4, 0] ![2, 2, 0] =
      3 / 2 := by
    rw [deltaThreshold_def, ennrealDeltaThreshold_insert_of_nonpos_S (by norm_num),
      show ennrealDeltaThreshold ({0, 1} : Set (Fin 3)) ![3, 4, 0] ![2, 2, 0] =
          ENNReal.ofReal (3 / 2) from le_antisymm ((ennrealDeltaThreshold_le (v := (0 : Fin 3))
          (by simp) (by norm_num)).trans (by norm_num)) (le_ennrealDeltaThreshold_iff.mpr
            fun v hv _ ↦ by rcases hv with rfl | rfl; · norm_num
                            · exact ENNReal.ofReal_le_ofReal (by norm_num)),
      ENNReal.toReal_ofReal (by norm_num)]
  have hdf (A : Fin 2 → ℝ) (v : Fin 2) :
      PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant 1 0 0 ((A v - S v) / 2) =
        1 * (A v - S v) := by rw [PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant_def]; ring
  have hss (A : Fin 2 → ℝ) : PaperLib.AlgebraicGeometry.IsKSemistableOn 1 0
      (Set.range fun v : Fin 2 ↦ (0, (A v - S v) / 2, S v)) ↔ IsDeltaKSemistable Ω A S :=
    isKSemistableOn_iff_isDeltaKSemistable_of_betaCorrespondence one_pos hSpos
      (fun _ ⟨v, hv⟩ ↦ ⟨v, trivial, 1, one_pos, hv ▸ hdf A v⟩)
      (fun v _ ↦ ⟨_, ⟨v, rfl⟩, 1, one_pos, hdf A v⟩)
  have hunif (A : Fin 2 → ℝ) : PaperLib.AlgebraicGeometry.IsUniformlyKStableOn 1 0
      (Set.range fun v : Fin 2 ↦ (0, (A v - S v) / 2, S v)) ↔ IsDeltaUniformlyKStable Ω A S :=
    isUniformlyKStableOn_iff_isDeltaUniformlyKStable_of_betaCorrespondence
      one_pos one_pos one_pos one_pos one_pos hSpos
      (fun _ ⟨v, hv⟩ ↦ ⟨v, trivial, 1, le_rfl, le_rfl, hv ▸ hdf A v,
        by rw [← hv]; simp, by rw [← hv]; simp⟩)
      (fun v _ ↦ ⟨_, ⟨v, rfl⟩, 1, le_rfl, le_rfl, hdf A v, by simp, by simp⟩)
  refine ⟨⟨by rw [deltaThreshold_def, hδ₁, ENNReal.toReal_one], hss₁, hnu₁,
      by rw [computesDeltaThreshold_iff, hδ₁]; exact ⟨trivial, by norm_num [S], by norm_num [S]⟩,
      by rw [computesDeltaThreshold_iff, hδ₁]; rintro ⟨_, _, heq⟩
         have := congrArg ENNReal.toReal heq; norm_num [S] at this⟩,
    ⟨by rw [deltaThreshold_def, hδ₂, ENNReal.toReal_ofReal (by norm_num)], hu₂⟩, hns₃, hguard,
    ⟨(hss _).mpr hss₁, fun h ↦ hnu₁ ((hunif _).mp h),
      (hunif _).mpr hu₂, fun h ↦ hns₃ ((hss _).mp h)⟩⟩

end DeltaThresholdWitness

end TauCeti.AlgebraicGeometry
