module

public import PaperLib.Topology.Semicontinuity.Envelope
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Coercivity, Extended-Nonnegative Bridges, and Structural `Γ`-Limit Inequalities

This module extends `TauCeti.Topology.Semicontinuity.GammaConvergence` and
`PaperLib.Topology.Semicontinuity.Envelope` with four reusable components for variational
`Γ`-convergence:

1. **Coercivity of `[0, ∞]`-valued functionals** (`IsCoerciveFunctional`): precompactness of finite
   sublevel sets (`∀ t : ℝ≥0∞, t ≠ ⊤ → IsCompact (closure {x | f x ≤ t})`), together with its
   equivalence to compact containment in `R1Space` and inheritance from `TauCeti.Equicoercive` to
   `TauCeti.gammaLiminf` and `TauCeti.gammaLimsup`.
2. **`ℝ≥0∞ ↔ EReal` coercion bridges**: exact commutation of `(↑) : ℝ≥0∞ → EReal` with nonempty
   infima, suprema, `liminf`, `limsup`, `TauCeti.gammaLiminf`, `TauCeti.gammaLimsup`,
   `TauCeti.TendstoGamma`, and `TauCeti.Equicoercive` for `F : ℕ → X → ℝ≥0∞`.
3. **Extremal and topological inequalities for `Γ`-limits**:
   - Greatest / least lower semicontinuous functional characterizations of `TauCeti.gammaLiminf` and
     `TauCeti.gammaLimsup`;
   - Open-set inequality `limsup (fun n ↦ ⨅ y ∈ O, F n y) atTop ≤ ⨅ y ∈ O, gammaLimsup F y` for
     open `O` (with an explicit counterexample on `ℝ` refuting the false `gammaLiminf` variant);
   - Compact-set inequality `⨅ y ∈ K, gammaLiminf F y ≤ liminf (fun n ↦ ⨅ y ∈ K, F n y) atTop`
     for compact `K` unconditionally on every topological space (without `FirstCountableTopology`),
     together with an explicit counterexample on `ℝ` refuting the reversed inequality;
   - Closed-set inequality `⨅ y ∈ C, gammaLiminf F y ≤ liminf (fun n ↦ ⨅ y ∈ C, F n y) atTop`
     for closed `C` under `Equicoercive F` (unconditionally in `R1Space`, and on first-countable
     spaces without `R1Space`).
4. **Local uniform lower bounds and unique-minimizer convergence**:
   - Local uniform lower bound: if `c < gammaLiminf F x`, then there exist an open neighborhood
     `U` of `x` and `n₀ : ℕ` with `∀ n ≥ n₀, ∀ y ∈ U, c < F n y`;
   - Dal Maso's unique-minimizer convergence theorem: if `F` is equicoercive, `TendstoGamma F f`,
     `u n` minimizes `F n`, and `x₀` is the unique global minimizer of `f` on a `T2Space`
     `FirstCountableTopology`, then `Tendsto u atTop (𝓝 x₀)`.

## Main declarations

* `TauCeti.IsCoerciveFunctional`, `TauCeti.isCoerciveFunctional_def`,
  `TauCeti.isCoerciveFunctional_iff`, `TauCeti.isCoerciveFunctional_iff_exists_isCompact`,
  `TauCeti.Equicoercive.isCoerciveFunctional_gammaLiminf`,
  `TauCeti.Equicoercive.isCoerciveFunctional_gammaLimsup`,
  `TauCeti.exists_isCoerciveFunctional_real`, `TauCeti.exists_not_isCoerciveFunctional_real`.
* `TauCeti.gammaLiminf_coe_ennreal_eq`, `TauCeti.gammaLimsup_coe_ennreal_eq`,
  `TauCeti.tendstoGamma_coe_ennreal_iff`, `TauCeti.equicoercive_coe_ennreal_iff`,
  `TauCeti.equicoercive_coe_ennreal_iff_nnreal`.
* `TauCeti.isGreatest_gammaLiminf`, `TauCeti.isLeast_gammaLimsup`,
  `TauCeti.limsup_biInf_isOpen_le_biInf_gammaLimsup`,
  `TauCeti.exists_not_limsup_biInf_isOpen_le_biInf_gammaLiminf`,
  `TauCeti.biInf_gammaLiminf_le_liminf_biInf_isCompact`,
  `TauCeti.exists_not_liminf_biInf_isCompact_le_biInf_gammaLiminf`,
  `TauCeti.biInf_gammaLiminf_le_liminf_biInf_isClosed_of_equicoercive`,
  `TauCeti.biInf_gammaLiminf_le_liminf_biInf_isClosed_of_equicoercive_of_firstCountable`.
* `TauCeti.exists_isOpen_mem_forall_ge_lt_of_lt_gammaLiminf`,
  `TauCeti.TendstoGamma.tendsto_of_unique_isMinOn`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Coercivity of extended-nonnegative functionals -/

section Coercivity

variable {X : Type*} [TopologicalSpace X]

/-- A functional `f : X → ℝ≥0∞` is *coercive* if every finite sublevel set `{x | f x ≤ t}`
(`t ≠ ⊤`) has compact closure in `X`. -/
def IsCoerciveFunctional (f : X → ℝ≥0∞) : Prop :=
  ∀ t : ℝ≥0∞, t ≠ ⊤ → IsCompact (closure {x : X | f x ≤ t})

/-- Definitional unfolding of `IsCoerciveFunctional`. -/
theorem isCoerciveFunctional_def (f : X → ℝ≥0∞) :
    IsCoerciveFunctional f = ∀ t : ℝ≥0∞, t ≠ ⊤ → IsCompact (closure {x : X | f x ≤ t}) :=
  rfl

/-- Characterization of `IsCoerciveFunctional`. -/
@[simp, grind =]
theorem isCoerciveFunctional_iff {f : X → ℝ≥0∞} :
    IsCoerciveFunctional f ↔ ∀ t : ℝ≥0∞, t ≠ ⊤ → IsCompact (closure {x : X | f x ≤ t}) :=
  Iff.rfl

/-- Characterization of `IsCoerciveFunctional` using nonnegative real thresholds `t : ℝ≥0`. -/
theorem isCoerciveFunctional_iff_nnreal {f : X → ℝ≥0∞} :
    IsCoerciveFunctional f ↔ ∀ t : ℝ≥0, IsCompact (closure {x : X | f x ≤ (t : ℝ≥0∞)}) := by
  refine ⟨fun h t ↦ h (t : ℝ≥0∞) ENNReal.coe_ne_top, fun h t ht ↦ ?_⟩
  lift t to ℝ≥0 using ht
  exact h t

/-- In an `R1Space` (in particular, any `T2Space`), a functional `f : X → ℝ≥0∞` is coercive if and
only if every finite sublevel set is contained in a compact set. -/
theorem isCoerciveFunctional_iff_exists_isCompact [R1Space X] {f : X → ℝ≥0∞} :
    IsCoerciveFunctional f ↔
      ∀ t : ℝ≥0, ∃ K : Set X, IsCompact K ∧ ∀ x, f x ≤ (t : ℝ≥0∞) → x ∈ K := by
  rw [isCoerciveFunctional_iff_nnreal]
  refine forall_congr' fun t ↦ ?_
  rw [← exists_isCompact_superset_iff]
  rfl

/-- On a compact space, every functional `f : X → ℝ≥0∞` is coercive. -/
theorem isCoerciveFunctional_of_compactSpace [CompactSpace X] (f : X → ℝ≥0∞) :
    IsCoerciveFunctional f := fun _ _ ↦ isClosed_closure.isCompact

/-- Non-vacuity witness: `x ↦ ENNReal.ofReal |x|` is coercive on `ℝ`. -/
theorem exists_isCoerciveFunctional_real : ∃ f : ℝ → ℝ≥0∞, IsCoerciveFunctional f := by
  refine ⟨fun x ↦ ENNReal.ofReal |x|, isCoerciveFunctional_iff_exists_isCompact.mpr fun t ↦ ?_⟩
  refine ⟨Icc (-(t : ℝ)) (t : ℝ), isCompact_Icc, fun x hx ↦ ?_⟩
  have hle : |x| ≤ (t : ℝ) := by
    have h := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hx
    simpa only [ENNReal.coe_toReal] using h
  exact abs_le.mp hle

/-- Non-tautology witness: the constant `0` functional is not coercive on `ℝ`. -/
theorem exists_not_isCoerciveFunctional_real : ∃ f : ℝ → ℝ≥0∞, ¬ IsCoerciveFunctional f := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have h0 : IsCompact (closure {x : ℝ | (0 : ℝ≥0∞) ≤ 0}) := h 0 ENNReal.zero_ne_top
  have hEq : {x : ℝ | (0 : ℝ≥0∞) ≤ 0} = univ := Set.ext fun _ ↦ by simp
  rw [hEq, closure_univ] at h0
  exact not_compactSpace_iff.mpr (by infer_instance) (isCompact_univ_iff.mp h0)

end Coercivity

/-! ### `ℝ≥0∞ ↔ EReal` coercion bridges for `Γ`-limits and equicoercivity -/

section ENNRealBridge

private lemma coe_ennreal_iInf {ι : Sort*} (g : ι → ℝ≥0∞) :
    ((⨅ i, g i : ℝ≥0∞) : EReal) = ⨅ i, (g i : EReal) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le g i)) ?_
  by_contra! hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have h0c : (0 : EReal) ≤ ((⨅ i, g i : ℝ≥0∞) : EReal) := EReal.coe_ennreal_nonneg _
  have hc_nonneg : 0 ≤ c := h0c.trans hc1.le
  have hct : (⨅ i, g i) < c.toENNReal := by
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal hc_nonneg]
    exact hc1
  have hle : ∀ j, c.toENNReal ≤ g j := fun j ↦ by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hc_nonneg]
    exact hc2.le.trans (iInf_le (fun k ↦ (g k : EReal)) j)
  exact hct.not_ge (le_iInf hle)

private lemma coe_ennreal_biInf_any {α : Type*} (s : Set α) (g : α → ℝ≥0∞) :
    ((⨅ y ∈ s, g y : ℝ≥0∞) : EReal) = ⨅ y ∈ s, (g y : EReal) := by
  rw [iInf_subtype', iInf_subtype']
  exact coe_ennreal_iInf (fun y : s ↦ g y)

private lemma coe_ennreal_iSup {ι : Sort*} [Nonempty ι] (g : ι → ℝ≥0∞) :
    ((⨆ i, g i : ℝ≥0∞) : EReal) = ⨆ i, (g i : EReal) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup g i))
  by_contra! hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have h0 : (0 : EReal) ≤ ⨆ i, (g i : EReal) :=
    (EReal.coe_ennreal_nonneg _).trans (le_iSup (fun k ↦ (g k : EReal)) (Classical.arbitrary ι))
  have hc_nonneg : 0 ≤ c := h0.trans hc1.le
  have hle : ⨆ i, g i ≤ c.toENNReal := iSup_le fun i ↦ by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hc_nonneg]
    exact (le_iSup (fun k ↦ (g k : EReal)) i).trans hc1.le
  have hge : ((⨆ i, g i : ℝ≥0∞) : EReal) ≤ c := by
    rw [← EReal.coe_toENNReal hc_nonneg]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
  exact hc2.not_ge hge

private lemma coe_ennreal_biSup_mem {α : Type*} {p : α → Prop} (hp : ∃ a, p a) (g : α → ℝ≥0∞) :
    ((⨆ a, ⨆ (_ : p a), g a : ℝ≥0∞) : EReal) = ⨆ a, ⨆ (_ : p a), (g a : EReal) := by
  have hne : Nonempty {a // p a} := ⟨⟨hp.choose, hp.choose_spec⟩⟩
  rw [iSup_subtype', iSup_subtype']
  exact coe_ennreal_iSup (fun a : {a // p a} ↦ g a)

private lemma coe_ennreal_liminf {ι : Type*} {l : Filter ι} [NeBot l] (u : ι → ℝ≥0∞) :
    ((liminf u l : ℝ≥0∞) : EReal) = liminf (fun n ↦ (u n : EReal)) l :=
  (EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt u
    continuous_coe_ennreal_ereal.continuousAt)

private lemma coe_ennreal_limsup {ι : Type*} {l : Filter ι} [NeBot l] (u : ι → ℝ≥0∞) :
    ((limsup u l : ℝ≥0∞) : EReal) = limsup (fun n ↦ (u n : EReal)) l :=
  (EReal.coe_ennreal_strictMono.monotone.map_limsup_of_continuousAt u
    continuous_coe_ennreal_ereal.continuousAt)

variable {X : Type*} [TopologicalSpace X]

/-- The lower `Γ`-limit of a sequence of `ℝ≥0∞`-valued functionals coerced to `EReal` equals the
coercion of the `ℝ≥0∞`-valued neighborhood `Γ`-liminf. -/
theorem gammaLiminf_coe_ennreal_eq (F : ℕ → X → ℝ≥0∞) (x : X) :
    gammaLiminf (fun n y ↦ (F n y : EReal)) x =
      ((⨆ s ∈ 𝓝 x, liminf (fun n ↦ ⨅ y ∈ s, F n y) atTop : ℝ≥0∞) : EReal) := by
  rw [gammaLiminf_def, coe_ennreal_biSup_mem (p := fun s ↦ s ∈ 𝓝 x) ⟨univ, univ_mem⟩]
  refine iSup_congr fun s ↦ iSup_congr fun _ ↦ ?_
  rw [coe_ennreal_liminf]
  congr 1
  ext n
  exact (coe_ennreal_biInf_any s (F n)).symm

/-- The upper `Γ`-limit of a sequence of `ℝ≥0∞`-valued functionals coerced to `EReal` equals the
coercion of the `ℝ≥0∞`-valued neighborhood `Γ`-limsup. -/
theorem gammaLimsup_coe_ennreal_eq (F : ℕ → X → ℝ≥0∞) (x : X) :
    gammaLimsup (fun n y ↦ (F n y : EReal)) x =
      ((⨆ s ∈ 𝓝 x, limsup (fun n ↦ ⨅ y ∈ s, F n y) atTop : ℝ≥0∞) : EReal) := by
  rw [gammaLimsup_def, coe_ennreal_biSup_mem (p := fun s ↦ s ∈ 𝓝 x) ⟨univ, univ_mem⟩]
  refine iSup_congr fun s ↦ iSup_congr fun _ ↦ ?_
  rw [coe_ennreal_limsup]
  congr 1
  ext n
  exact (coe_ennreal_biInf_any s (F n)).symm

/-- Every value of `gammaLiminf` of an `ℝ≥0∞`-valued sequence is nonnegative in `EReal`. -/
theorem zero_le_gammaLiminf_coe_ennreal (F : ℕ → X → ℝ≥0∞) (x : X) :
    (0 : EReal) ≤ gammaLiminf (fun n y ↦ (F n y : EReal)) x := by
  rw [gammaLiminf_coe_ennreal_eq]
  exact EReal.coe_ennreal_nonneg _

/-- Every value of `gammaLimsup` of an `ℝ≥0∞`-valued sequence is nonnegative in `EReal`. -/
theorem zero_le_gammaLimsup_coe_ennreal (F : ℕ → X → ℝ≥0∞) (x : X) :
    (0 : EReal) ≤ gammaLimsup (fun n y ↦ (F n y : EReal)) x := by
  rw [gammaLimsup_coe_ennreal_eq]
  exact EReal.coe_ennreal_nonneg _

/-- Direct `ℝ≥0∞`-level characterization of sequential `Γ`-convergence for `ℝ≥0∞`-valued
functionals coerced to `EReal`. -/
theorem tendstoGamma_coe_ennreal_iff {F : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞} :
    TendstoGamma (fun n y ↦ (F n y : EReal)) (fun y ↦ (f y : EReal)) ↔
      (∀ ⦃x : X⦄ ⦃u : ℕ → X⦄, Tendsto u atTop (𝓝 x) → f x ≤ liminf (fun n ↦ F n (u n)) atTop) ∧
      (∀ x : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ limsup (fun n ↦ F n (u n)) atTop ≤ f x) := by
  constructor
  · intro h
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
    · have hle := h.le_liminf hu
      rwa [← coe_ennreal_liminf, EReal.coe_ennreal_le_coe_ennreal_iff] at hle
    · obtain ⟨u, hu, hle⟩ := h.exists_tendsto_limsup_le x
      rw [← coe_ennreal_limsup, EReal.coe_ennreal_le_coe_ennreal_iff] at hle
      exact ⟨u, hu, hle⟩
  · rintro ⟨hinf, hsup⟩
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
    · rw [← coe_ennreal_liminf, EReal.coe_ennreal_le_coe_ennreal_iff]
      exact hinf hu
    · obtain ⟨u, hu, hle⟩ := hsup x
      refine ⟨u, hu, ?_⟩
      rw [← coe_ennreal_limsup, EReal.coe_ennreal_le_coe_ennreal_iff]
      exact hle

/-- Equicoercivity of an `ℝ≥0∞`-valued sequence coerced to `EReal` in terms of `ℝ≥0` thresholds. -/
theorem equicoercive_coe_ennreal_iff_nnreal {F : ℕ → X → ℝ≥0∞} :
    Equicoercive (fun n y ↦ (F n y : EReal)) ↔
      ∀ t : ℝ≥0, ∃ K : Set X, IsCompact K ∧ ∀ n x, F n x ≤ (t : ℝ≥0∞) → x ∈ K := by
  rw [equicoercive_def]
  constructor
  · intro h t
    obtain ⟨K, hK, hFK⟩ := h (t : ℝ)
    refine ⟨K, hK, fun n x hx ↦ hFK n x ?_⟩
    have hcoe : ((t : ℝ≥0∞) : EReal) = ((t : ℝ) : EReal) := by
      simp [EReal.coe_nnreal_eq_coe_real]
    rw [← hcoe]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hx
  · intro h t
    by_cases ht : 0 ≤ t
    · let t₀ : ℝ≥0 := ⟨t, ht⟩
      obtain ⟨K, hK, hFK⟩ := h t₀
      refine ⟨K, hK, fun n x hx ↦ hFK n x ?_⟩
      have hcoe : ((t₀ : ℝ≥0∞) : EReal) = (t : EReal) := by
        rw [EReal.coe_nnreal_eq_coe_real]
        rfl
      rw [← hcoe, EReal.coe_ennreal_le_coe_ennreal_iff] at hx
      exact hx
    · refine ⟨∅, isCompact_empty, fun n x hx ↦ ?_⟩
      have h0 : (0 : EReal) ≤ (t : EReal) := (EReal.coe_ennreal_nonneg (F n x)).trans hx
      exact (ht (EReal.coe_nonneg.mp h0)).elim

/-- Equicoercivity of an `ℝ≥0∞`-valued sequence coerced to `EReal` in terms of finite `ℝ≥0∞`
thresholds. -/
theorem equicoercive_coe_ennreal_iff {F : ℕ → X → ℝ≥0∞} :
    Equicoercive (fun n y ↦ (F n y : EReal)) ↔
      ∀ t : ℝ≥0∞, t ≠ ⊤ → ∃ K : Set X, IsCompact K ∧ ∀ n x, F n x ≤ t → x ∈ K := by
  rw [equicoercive_coe_ennreal_iff_nnreal]
  refine ⟨fun h t ht ↦ ?_, fun h t ↦ h (t : ℝ≥0∞) ENNReal.coe_ne_top⟩
  lift t to ℝ≥0 using ht
  exact h t

/-- If `F : ℕ → X → EReal` is equicoercive, then every finite sublevel set of `gammaLiminf F` is
contained in a compact set (specifically, the closure of the compact set for level `t + 1`). -/
theorem Equicoercive.exists_isCompact_sublevel_gammaLiminf {F : ℕ → X → EReal}
    (hF : Equicoercive F) (t : ℝ) :
    ∃ K : Set X, IsCompact K ∧ ∀ x, gammaLiminf F x ≤ t → x ∈ closure K := by
  obtain ⟨K, hK, hFK⟩ := equicoercive_def.mp hF (t + 1)
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  rw [mem_closure_iff_nhds]
  intro s hs
  have hlt : liminf (fun n ↦ ⨅ y ∈ s, F n y) atTop < ((t + 1 : ℝ) : EReal) := by
    have h1 : liminf (fun n ↦ ⨅ y ∈ s, F n y) atTop ≤ gammaLiminf F x := by
      rw [gammaLiminf_def]
      exact le_iSup₂_of_le s hs le_rfl
    exact (h1.trans hx).trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_one t))
  obtain ⟨n, hn⟩ := (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).exists
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp hn
  obtain ⟨hys, hyF⟩ := iInf_lt_iff.mp hy
  exact ⟨y, hys, hFK n y hyF.le⟩

/-- In an `R1Space` (e.g., any Hausdorff space), the lower `Γ`-limit of an equicoercive sequence
of `ℝ≥0∞`-valued functionals is coercive (`IsCoerciveFunctional`). -/
theorem Equicoercive.isCoerciveFunctional_gammaLiminf [R1Space X] {F : ℕ → X → ℝ≥0∞}
    (hF : Equicoercive (fun n y ↦ (F n y : EReal))) :
    IsCoerciveFunctional (fun x ↦ (gammaLiminf (fun n y ↦ (F n y : EReal)) x).toENNReal) := by
  rw [isCoerciveFunctional_iff_exists_isCompact]
  intro t
  obtain ⟨K, hK, hsub⟩ := hF.exists_isCompact_sublevel_gammaLiminf (t : ℝ)
  refine ⟨closure K, hK.closure, fun x hx ↦ hsub x ?_⟩
  have h0 : (0 : EReal) ≤ gammaLiminf (fun n y ↦ (F n y : EReal)) x :=
    zero_le_gammaLiminf_coe_ennreal F x
  have hcoe : ((t : ℝ≥0∞) : EReal) = ((t : ℝ) : EReal) := by
    simp [EReal.coe_nnreal_eq_coe_real]
  rw [← hcoe, ← EReal.coe_toENNReal h0, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact hx

/-- In an `R1Space`, the upper `Γ`-limit of an equicoercive sequence of `ℝ≥0∞`-valued functionals
is coercive (`IsCoerciveFunctional`). -/
theorem Equicoercive.isCoerciveFunctional_gammaLimsup [R1Space X] {F : ℕ → X → ℝ≥0∞}
    (hF : Equicoercive (fun n y ↦ (F n y : EReal))) :
    IsCoerciveFunctional (fun x ↦ (gammaLimsup (fun n y ↦ (F n y : EReal)) x).toENNReal) := by
  rw [isCoerciveFunctional_iff_exists_isCompact]
  intro t
  obtain ⟨K, hK, hsub⟩ :=
    isCoerciveFunctional_iff_exists_isCompact.mp hF.isCoerciveFunctional_gammaLiminf t
  refine ⟨K, hK, fun x hx ↦ hsub x ?_⟩
  exact (EReal.toENNReal_le_toENNReal (gammaLiminf_le_gammaLimsup _ x)).trans hx

end ENNRealBridge

/-! ### Extremal characterizations and set inequalities for `Γ`-limits -/

section GammaInequalities

variable {X : Type*} [TopologicalSpace X]

/-- On a first-countable space, `gammaLiminf F` is the greatest (in particular, greatest lower
semicontinuous) functional `J` satisfying the liminf inequality along every convergent sequence. -/
theorem isGreatest_gammaLiminf [FirstCountableTopology X] (F : ℕ → X → EReal) :
    IsGreatest
      {J : X → EReal | LowerSemicontinuous J ∧
        ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄, Tendsto u atTop (𝓝 x) → J x ≤ liminf (fun n ↦ F n (u n)) atTop}
      (gammaLiminf F) :=
  ⟨⟨lowerSemicontinuous_gammaLiminf F, fun _ _ hu ↦ gammaLiminf_le_liminf hu⟩,
    fun _ hJ ↦ le_gammaLiminf_iff.mpr hJ.2⟩

/-- On a first-countable space, `gammaLimsup F` is the least (in particular, least lower
semicontinuous) functional `J` admitting a recovery sequence at every point. -/
theorem isLeast_gammaLimsup [FirstCountableTopology X] (F : ℕ → X → EReal) :
    IsLeast
      {J : X → EReal | LowerSemicontinuous J ∧
        ∀ x : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ limsup (fun n ↦ F n (u n)) atTop ≤ J x}
      (gammaLimsup F) :=
  ⟨⟨lowerSemicontinuous_gammaLimsup F, exists_tendsto_limsup_le_gammaLimsup F⟩,
    fun _ hJ ↦ gammaLimsup_le_iff.mpr hJ.2⟩

/-- **Open-set inequality for `Γ`-limsup** (corrected Remark 3.6(a) of Mariani / Dal Maso
Prop. 7.7): for every open set `O ⊆ X` on an arbitrary topological space `X`,
`limsup_n (⨅ y ∈ O, F n y) ≤ ⨅ y ∈ O, gammaLimsup F y`. -/
theorem limsup_biInf_isOpen_le_biInf_gammaLimsup {F : ℕ → X → EReal} {O : Set X} (hO : IsOpen O) :
    limsup (fun n ↦ ⨅ y ∈ O, F n y) atTop ≤ ⨅ y ∈ O, gammaLimsup F y := by
  refine le_iInf₂ fun y hyO ↦ ?_
  rw [gammaLimsup_def]
  exact le_iSup₂_of_le O (hO.mem_nhds hyO) le_rfl

/-- **Open-set inequality for `Γ`-liminf**: for every open set `O ⊆ X` on an arbitrary topological
space `X`, `liminf_n (⨅ y ∈ O, F n y) ≤ ⨅ y ∈ O, gammaLiminf F y`. -/
theorem liminf_biInf_isOpen_le_biInf_gammaLiminf {F : ℕ → X → EReal} {O : Set X} (hO : IsOpen O) :
    liminf (fun n ↦ ⨅ y ∈ O, F n y) atTop ≤ ⨅ y ∈ O, gammaLiminf F y := by
  refine le_iInf₂ fun y hyO ↦ ?_
  rw [gammaLiminf_def]
  exact le_iSup₂_of_le O (hO.mem_nhds hyO) le_rfl

/-- **Source erratum witness for Remark 3.6(a)**: the literal inequality
`limsup_n (⨅ y ∈ O, F n y) ≤ ⨅ y ∈ O, gammaLiminf F y` is false on `ℝ` for the alternating
constant sequence `F n _ = if Even n then 0 else 1` and `O = univ` (LHS = `1`, RHS = `0`). -/
theorem exists_not_limsup_biInf_isOpen_le_biInf_gammaLiminf :
    ∃ (F : ℕ → ℝ → EReal) (O : Set ℝ), IsOpen O ∧
      ¬ (limsup (fun n ↦ ⨅ y ∈ O, F n y) atTop ≤ ⨅ y ∈ O, gammaLiminf F y) := by
  let F : ℕ → ℝ → EReal := fun n _ ↦ if Even n then 0 else 1
  refine ⟨F, univ, isOpen_univ, fun hle ↦ ?_⟩
  have h1 : (1 : EReal) ≤ limsup (fun n ↦ ⨅ y ∈ (univ : Set ℝ), F n y) atTop := by
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [frequently_atTop]
    intro N
    refine ⟨2 * N + 1, by omega, ?_⟩
    have hodd : ¬ Even (2 * N + 1) := by
      intro ⟨k, hk⟩
      omega
    refine le_iInf₂ fun _ _ ↦ ?_
    simp only [F, ite_eq_right hodd, le_refl]
  have h2 : (⨅ y ∈ (univ : Set ℝ), gammaLiminf F y) ≤ 0 := by
    refine iInf₂_le_of_le (0 : ℝ) (mem_univ 0) ?_
    calc gammaLiminf F 0
        ≤ liminf (fun n ↦ F n 0) atTop := gammaLiminf_le_liminf tendsto_const_nhds
      _ ≤ 0 := by
          refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
          rw [frequently_atTop]
          intro N
          refine ⟨2 * N, by omega, ?_⟩
          simp only [F, ite_eq_left (even_two_mul N), le_refl]
  have h10 : (1 : EReal) ≤ 0 := (h1.trans hle).trans h2
  exact not_lt_of_ge h10 zero_lt_one

/-- **Compact-set inequality for `Γ`-liminf** (corrected Remark 3.6(b) of Mariani / Dal Maso
Prop. 7.7): on any topological space `X` (without first-countability), for every compact set
`K ⊆ X`, `⨅ y ∈ K, gammaLiminf F y ≤ liminf_n (⨅ y ∈ K, F n y)`. -/
theorem biInf_gammaLiminf_le_liminf_biInf_isCompact {F : ℕ → X → EReal} {K : Set X}
    (hK : IsCompact K) :
    ⨅ y ∈ K, gammaLiminf F y ≤ liminf (fun n ↦ ⨅ y ∈ K, F n y) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hcover :
      ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ c < liminf (fun n ↦ ⨅ y ∈ U, F n y) atTop := by
    intro x hx
    have hcx : c < gammaLiminf F x := hc.trans_le (iInf₂_le x hx)
    rw [gammaLiminf_def] at hcx
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp hcx
    obtain ⟨hs_nhds, hcs⟩ := lt_iSup_iff.mp hs
    obtain ⟨U, hUs, hUopen, hxU⟩ := mem_nhds_iff.mp hs_nhds
    refine ⟨U, hUopen, hxU, hcs.trans_le (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))⟩
    exact le_iInf₂ fun y hyU ↦ iInf₂_le y (hUs hyU)
  choose U hUopen hxU hUc using hcover
  classical
  let V : X → Set X := fun x ↦ if hx : x ∈ K then U x hx else ∅
  obtain ⟨t, htK, ht_fin, ht_sub⟩ := hK.elim_finite_subcover_image
    (c := V)
    (fun x hx ↦ by simp only [V, dite_eq_left hx]; exact hUopen x hx)
    (fun x hx ↦ mem_biUnion hx (by simp only [V, dite_eq_left hx]; exact hxU x hx))
  have hev : ∀ x ∈ t, ∀ᶠ n in atTop, c ≤ ⨅ y ∈ V x, F n y := by
    intro x hxt
    have hxK : x ∈ K := htK hxt
    simp only [V, dite_eq_left hxK]
    exact (eventually_lt_of_lt_liminf (hUc x hxK)).mono fun _ hn ↦ hn.le
  have hall : ∀ᶠ n in atTop, ∀ x ∈ t, c ≤ ⨅ y ∈ V x, F n y :=
    (eventually_all_finite ht_fin).mpr hev
  have hle : ∀ᶠ n in atTop, c ≤ ⨅ y ∈ K, F n y := by
    filter_upwards [hall] with n hn
    refine le_iInf₂ fun y hyK ↦ ?_
    obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht_sub hyK)
    exact (hn x hxt).trans (iInf₂_le y hyU)
  exact le_liminf_of_le (by isBoundedDefault) hle

/-- **Source erratum witness for Remark 3.6(b)**: the literal reversed inequality
`liminf_n (⨅ y ∈ K, F n y) ≤ ⨅ y ∈ K, gammaLiminf F y` is false on `ℝ` for the compact set
`K = {0}` and the moving-well indicators `F n y = if y = 1 / (n + 1) then 0 else 1`
(LHS = `1`, RHS = `0`). -/
theorem exists_not_liminf_biInf_isCompact_le_biInf_gammaLiminf :
    ∃ (F : ℕ → ℝ → EReal) (K : Set ℝ), IsCompact K ∧
      ¬ (liminf (fun n ↦ ⨅ y ∈ K, F n y) atTop ≤ ⨅ y ∈ K, gammaLiminf F y) := by
  let F : ℕ → ℝ → EReal := fun n y ↦ if y = (1 : ℝ) / ((n : ℝ) + 1) then 0 else 1
  refine ⟨F, {0}, isCompact_singleton, fun hle ↦ ?_⟩
  have h1 : (1 : EReal) ≤ liminf (fun n ↦ ⨅ y ∈ ({0} : Set ℝ), F n y) atTop := by
    refine le_liminf_of_le (h := Eventually.of_forall fun n ↦ ?_)
    have hne : (0 : ℝ) ≠ (1 : ℝ) / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      exact hpos.ne
    simp only [F, mem_singleton_iff, iInf_iInf_eq_left, ite_eq_right hne, le_refl]
  have h2 : (⨅ y ∈ ({0} : Set ℝ), gammaLiminf F y) ≤ 0 := by
    refine iInf₂_le_of_le (0 : ℝ) (mem_singleton 0) ?_
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hpos), one_div_lt hpos hε, one_div]
      exact hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    calc gammaLiminf F 0
        ≤ liminf (fun n ↦ F n ((1 : ℝ) / ((n : ℝ) + 1))) atTop := gammaLiminf_le_liminf htend
      _ = 0 := by simp [F]
  have h10 : (1 : EReal) ≤ 0 := (h1.trans hle).trans h2
  exact not_lt_of_ge h10 zero_lt_one

/-- **Closed-set inequality for `Γ`-liminf under equicoercivity** (corrected Remark 3.6(b) of
Mariani / Dal Maso Prop. 7.7) on an `R1Space` (without requiring first-countability): for every
closed set `C ⊆ X`, `⨅ y ∈ C, gammaLiminf F y ≤ liminf_n (⨅ y ∈ C, F n y)`. -/
theorem biInf_gammaLiminf_le_liminf_biInf_isClosed_of_equicoercive [R1Space X]
    {F : ℕ → X → EReal} (hF : Equicoercive F) {C : Set X} (hC : IsClosed C) :
    ⨅ y ∈ C, gammaLiminf F y ≤ liminf (fun n ↦ ⨅ y ∈ C, F n y) atTop := by
  refine le_of_forall_lt fun c hc ↦ ?_
  by_contra! hlt
  obtain ⟨t, hlt', htc⟩ := EReal.lt_iff_exists_real_btwn.mp (hlt.trans_lt hc)
  obtain ⟨K, hK, hFK⟩ := equicoercive_def.mp hF t
  have hKcl : IsCompact (closure K ∩ C) := hK.closure.inter_right hC
  have hinf_le : ⨅ y ∈ closure K ∩ C, gammaLiminf F y ≤
      liminf (fun n ↦ ⨅ y ∈ closure K ∩ C, F n y) atTop :=
    biInf_gammaLiminf_le_liminf_biInf_isCompact hKcl
  have hfreq : ∃ᶠ n in atTop, ⨅ y ∈ C, F n y < (t : EReal) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hlt'
  have hliminf_K : liminf (fun n ↦ ⨅ y ∈ closure K ∩ C, F n y) atTop ≤ (t : EReal) := by
    refine liminf_le_of_frequently_le (hfreq.mono fun n hn ↦ ?_) (by isBoundedDefault)
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp hn
    obtain ⟨hyC, hyF⟩ := iInf_lt_iff.mp hy
    exact iInf₂_le_of_le y ⟨subset_closure (hFK n y hyF.le), hyC⟩ hyF.le
  have hbound : ⨅ y ∈ C, gammaLiminf F y ≤ (t : EReal) :=
    (le_iInf₂ fun y hy ↦ iInf₂_le y hy.2).trans (hinf_le.trans hliminf_K)
  exact htc.not_ge hbound

/-- **Closed-set inequality for `Γ`-liminf under equicoercivity** on any first-countable space
(without `R1Space`): for every closed set `C ⊆ X`,
`⨅ y ∈ C, gammaLiminf F y ≤ liminf_n (⨅ y ∈ C, F n y)`. -/
theorem biInf_gammaLiminf_le_liminf_biInf_isClosed_of_equicoercive_of_firstCountable
    [FirstCountableTopology X] {F : ℕ → X → EReal} (hF : Equicoercive F) {C : Set X}
    (hC : IsClosed C) :
    ⨅ y ∈ C, gammaLiminf F y ≤ liminf (fun n ↦ ⨅ y ∈ C, F n y) atTop := by
  refine le_of_forall_lt fun c hc ↦ ?_
  by_contra! hlt
  obtain ⟨t, hlt', htc⟩ := EReal.lt_iff_exists_real_btwn.mp (hlt.trans_lt hc)
  have hfreq : ∃ᶠ n in atTop, ∃ y ∈ C, F n y < (t : EReal) :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt').mono fun _ hn ↦ by
      simpa only [iInf_lt_iff, exists_prop] using hn
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hfreq
  choose y hyC hyF using hφP
  obtain ⟨K, hK, hFK⟩ := equicoercive_def.mp hF t
  obtain ⟨x₀, -, ψ, hψ, hx₀⟩ := hK.tendsto_subseq fun k ↦ hFK (φ k) (y k) (hyF k).le
  have hx₀C : x₀ ∈ C := hC.mem_of_tendsto hx₀ (Eventually.of_forall fun i ↦ hyC (ψ i))
  have hgam : gammaLiminf F x₀ ≤ (t : EReal) := by
    calc gammaLiminf F x₀
        ≤ gammaLiminf (fun i ↦ F (φ (ψ i))) x₀ :=
          gammaLiminf_le_gammaLiminf_comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
      _ ≤ liminf (fun i ↦ F (φ (ψ i)) (y (ψ i))) atTop := gammaLiminf_le_liminf hx₀
      _ ≤ liminf (fun _ : ℕ ↦ (t : EReal)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun i ↦ (hyF (ψ i)).le)
      _ = (t : EReal) := liminf_const _
  exact htc.not_ge ((iInf₂_le x₀ hx₀C).trans hgam)

/-- **Local uniform lower bound from `Γ`-liminf** (Equation `(3.7)` of Mariani): if
`c < gammaLiminf F x`, then there exist an open neighborhood `U` of `x` and `n₀ : ℕ` such that
`c < F n y` for all `n ≥ n₀` and all `y ∈ U`. -/
theorem exists_isOpen_mem_forall_ge_lt_of_lt_gammaLiminf {F : ℕ → X → EReal} {x : X} {c : EReal}
    (hc : c < gammaLiminf F x) :
    ∃ (U : Set X) (n₀ : ℕ), IsOpen U ∧ x ∈ U ∧ ∀ n ≥ n₀, ∀ y ∈ U, c < F n y := by
  rw [gammaLiminf_def] at hc
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hc
  obtain ⟨hs_nhds, hcs⟩ := lt_iSup_iff.mp hs
  obtain ⟨U, hUs, hUopen, hxU⟩ := mem_nhds_iff.mp hs_nhds
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hcs)
  refine ⟨U, n₀, hUopen, hxU, fun n hn y hyU ↦ (hn₀ n hn).trans_le (iInf₂_le y (hUs hyU))⟩

end GammaInequalities

/-! ### Unique-minimizer convergence (Dal Maso Prop. 7.18) -/

section UniqueMinimizer

variable {X : Type*} [TopologicalSpace X]

/-- **Dal Maso Proposition 7.18 (convergence of minimizers to a unique minimizer)**: if `F` is
equicoercive, `TendstoGamma F f` on a first-countable space `X`, each `u n` is a global minimizer
of `F n`, and `x₀` is the unique global minimizer of `f`, then `u n → x₀`. -/
theorem TendstoGamma.tendsto_of_unique_isMinOn [FirstCountableTopology X]
    {F : ℕ → X → EReal} {f : X → EReal} {u : ℕ → X} {x₀ : X}
    (h : TendstoGamma F f) (hc : Equicoercive F)
    (hu : ∀ n, IsMinOn (F n) univ (u n))
    (huniq : ∀ y : X, IsMinOn f univ y → y = x₀) :
    Tendsto u atTop (𝓝 x₀) := by
  have : Nonempty X := ⟨x₀⟩
  have hmin : IsMinOn f univ x₀ := by
    obtain ⟨x₁, hx₁⟩ := h.exists_isMinOn hc
    rwa [← huniq x₁ hx₁]
  rcases eq_or_ne (f x₀) ⊤ with htop | hne_top
  · -- If `f x₀ = ⊤`, then `f` is identically `⊤`, so every point minimizes `f` and `u n = x₀`.
    have hconst : u = fun _ ↦ x₀ := funext fun n ↦ huniq (u n) fun y _ ↦ by
      have hfy : f y = ⊤ := eq_top_iff.mpr (htop ▸ hmin (mem_univ y))
      simp [hfy]
    rw [hconst]
    exact tendsto_const_nhds
  · -- `f x₀ < ⊤`, so eventually `F n (u n) ≤ t` for a real `t > f x₀`, placing `u n` in a single
    -- compact set `K`; every subsequence has a sub-subsequence converging to a minimizer `x₀`.
    have hlim : Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (f x₀)) := by
      have hEq : (fun n ↦ F n (u n)) = fun n ↦ ⨅ x, F n x :=
        funext fun n ↦ le_antisymm (le_iInf fun y ↦ hu n (mem_univ y)) (iInf_le _ (u n))
      have hfEq : (⨅ x, f x) = f x₀ :=
        le_antisymm (iInf_le f x₀) (le_iInf fun y ↦ hmin (mem_univ y))
      rw [hEq, ← hfEq]
      exact h.tendsto_iInf hc
    obtain ⟨t, ht⟩ : ∃ t : ℝ, f x₀ < (t : EReal) := by
      rcases EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hne_top) with ⟨t, ht1, _⟩
      exact ⟨t, ht1⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds ht))
    obtain ⟨K, hK, hFK⟩ := equicoercive_def.mp hc t
    refine tendsto_nhds_of_isCompact_of_subseq (K := K) hK
      (eventually_atTop.mpr ⟨N, fun n hn ↦ hFK n (u n) (hN n hn).le⟩) fun {_φ} hφ y hy ↦ ?_
    exact huniq y (h.isMinOn_of_tendsto hu hφ.tendsto_atTop hy)
where
  tendsto_nhds_of_isCompact_of_subseq {K : Set X} (hK : IsCompact K)
      (hev : ∀ᶠ n in atTop, u n ∈ K)
      (hsub : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ y : X, Tendsto (u ∘ φ) atTop (𝓝 y) → y = x₀) :
      Tendsto u atTop (𝓝 x₀) := by
    by_contra hnot
    rw [tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨V, hVopen, hx₀V, hnotmem⟩ := hnot
    have hfreq : ∃ᶠ n in atTop, u n ∉ V := not_eventually.mp hnotmem
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hfreq' : ∃ᶠ n in atTop, n ≥ N ∧ u n ∉ V :=
      (hfreq.and_eventually (eventually_ge_atTop N)).mono fun _ h ↦ ⟨h.2, h.1⟩
    obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hfreq'
    obtain ⟨y, -, ψ, hψ, hy⟩ := hK.tendsto_subseq fun k ↦ hN (φ k) (hφP k).1
    have hyEq : y = x₀ := hsub (hφ.comp hψ) y hy
    subst hyEq
    obtain ⟨k, hk⟩ := (hy.eventually (hVopen.mem_nhds hx₀V)).exists
    exact (hφP (ψ k)).2 hk

end UniqueMinimizer

end TauCeti
