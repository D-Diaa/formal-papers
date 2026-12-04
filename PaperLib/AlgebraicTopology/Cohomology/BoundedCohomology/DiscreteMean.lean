/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.GroupTheory.Amenable.Abelian
public import TauCeti.GroupTheory.Amenable.Discrete
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Discrete Invariant Means and Iterated Integer Means

This module packages left-invariant means on bounded real-valued functions for discrete amenable
groups (characterized by counting-measure Følner sets `TauCeti.HasFoelnerSets`), specializes them
to arbitrary abelian groups `A` via `TauCeti.Amenable.of_commGroup`, and constructs the iterated
mean `iterMean` on `Fin r → ℤ` used in Ivanov's Whitehead-tower proof of bounded-cohomology
vanishing for simply connected spaces.

## Main declarations

* `PaperLib.BoundedCohomology.IsBoundedFun`: uniform boundedness of a real-valued function.
* `PaperLib.BoundedCohomology.groupMean`: normalized positive left-invariant mean on bounded real
  functions on any group `G` admitting counting-measure Følner sets (`TauCeti.HasFoelnerSets G`).
* `PaperLib.BoundedCohomology.addMean`: specialization to any abelian group `A`.
* `PaperLib.BoundedCohomology.addMean_int_eq_zero_of_finite_support`: every finitely supported
  function on `ℤ` has mean `0`.
* `PaperLib.BoundedCohomology.iterMean`: iterated mean on `(Fin r → ℤ) → ℝ`, linear,
  `1`-Lipschitz, face-invariant (`iterMean_comp_succAbove`), and vanishing on functions supported
  away from injective tuples (`iterMean_eq_zero_of_injective`).

## References

* M. Gromov, *Volume and bounded cohomology*, Inst. Hautes Études Sci. Publ. Math. 56 (1982),
  5–99, §3.1.
* N. V. Ivanov, *Foundations of the theory of bounded cohomology*, J. Soviet Math. 37 (1987),
  1090–1115 (Zap. Nauchn. Sem. LOMI 143 (1985), 69–109).
* R. Frigerio, *Bounded cohomology of discrete groups*, Math. Surveys Monogr. 227, Amer. Math.
  Soc., Providence, RI, 2017, §5.9.
-/

public noncomputable section

open scoped BoundedContinuousFunction

namespace PaperLib.BoundedCohomology

/-- A real-valued function `f : α → ℝ` is bounded if there is `C` with `|f x| ≤ C` for all `x`. -/
@[expose]
def IsBoundedFun {α : Type*} (f : α → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : α, |f x| ≤ C

theorem isBoundedFun_const {α : Type*} (c : ℝ) : IsBoundedFun (fun _ : α ↦ c) :=
  ⟨|c|, fun _ ↦ le_rfl⟩

theorem isBoundedFun_add {α : Type*} {f g : α → ℝ}
    (hf : IsBoundedFun f) (hg : IsBoundedFun g) : IsBoundedFun (fun x ↦ f x + g x) := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  exact ⟨Cf + Cg, fun x ↦ (abs_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩

theorem isBoundedFun_mul_const {α : Type*} (c : ℝ) {f : α → ℝ}
    (hf : IsBoundedFun f) : IsBoundedFun (fun x ↦ c * f x) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨|c| * max 0 C, fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_right 0 C)) (abs_nonneg c)⟩

theorem isBoundedFun_abs {α : Type*} {f : α → ℝ}
    (hf : IsBoundedFun f) : IsBoundedFun (fun x ↦ |f x|) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun x ↦ by rw [abs_abs]; exact hC x⟩

theorem isBoundedFun_comp {α β : Type*} {f : β → ℝ} (hf : IsBoundedFun f) (φ : α → β) :
    IsBoundedFun (fun x ↦ f (φ x)) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun x ↦ hC (φ x)⟩

theorem isBoundedFun_sum {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, IsBoundedFun (f i)) : IsBoundedFun (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedFun_const (α := α) 0
  | @insert b t hb ih =>
    simp only [Finset.sum_insert hb]
    exact isBoundedFun_add (hf b (Finset.mem_insert_self b t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Left-Invariant Means on Discrete Amenable Groups -/

private def groupMeanDataAux (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (hG : TauCeti.HasFoelnerSets G) :
    { m : (G →ᵇ ℝ) →ₚ[ℝ] ℝ //
      m 1 = 1 ∧ ∀ (g : G) (f : G →ᵇ ℝ),
        m (f.compContinuous (ContinuousMap.mulLeft g⁻¹)) = m f } := by
  have ham : TauCeti.Amenable G := TauCeti.amenable_iff_hasFoelnerSets.2 hG
  have hex := (TauCeti.amenable_iff_exists_boundedContinuousFunction_mean G).1 ham
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private def toDiscreteBCFAux {G : Type*} [TopologicalSpace G] [DiscreteTopology G] (f : G → ℝ) :
    G →ᵇ ℝ := by
  classical
  exact if h : IsBoundedFun f then
    BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩
      (2 * max 0 (Classical.choose h)) fun x y ↦ by
        have hC := Classical.choose_spec h
        have hle : ∀ z, |f z| ≤ max 0 (Classical.choose h) := fun z ↦
          (hC z).trans (le_max_right 0 _)
        change |f x - f y| ≤ _
        calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
          _ ≤ max 0 (Classical.choose h) + max 0 (Classical.choose h) := add_le_add (hle _) (hle _)
          _ = 2 * max 0 (Classical.choose h) := by ring
  else 0

private lemma toDiscreteBCFAux_apply {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    {f : G → ℝ} (hf : IsBoundedFun f) (x : G) :
    (toDiscreteBCFAux f) x = f x := by
  unfold toDiscreteBCFAux
  simp [hf]

/-- Normalized positive left-invariant mean on bounded real-valued functions on any group `G`
admitting counting-measure Følner sets (returning `0` on unbounded functions). -/
def groupMean (G : Type*) [Group G] (hG : TauCeti.HasFoelnerSets G) (f : G → ℝ) : ℝ :=
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := discreteTopology_bot G
  (groupMeanDataAux G hG).1 (toDiscreteBCFAux f)

theorem groupMean_add {G : Type*} [Group G] (hG : TauCeti.HasFoelnerSets G)
    {f g : G → ℝ} (hf : IsBoundedFun f) (hg : IsBoundedFun g) :
    groupMean G hG (fun x ↦ f x + g x) = groupMean G hG f + groupMean G hG g := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := discreteTopology_bot G
  have hfg : IsBoundedFun (fun x ↦ f x + g x) := isBoundedFun_add hf hg
  have heq : toDiscreteBCFAux (fun x ↦ f x + g x) = toDiscreteBCFAux f + toDiscreteBCFAux g := by
    ext x
    change (toDiscreteBCFAux (fun x ↦ f x + g x)) x =
      (toDiscreteBCFAux f) x + (toDiscreteBCFAux g) x
    rw [toDiscreteBCFAux_apply hfg, toDiscreteBCFAux_apply hf, toDiscreteBCFAux_apply hg]
  change (groupMeanDataAux G hG).1 (toDiscreteBCFAux (fun x ↦ f x + g x)) =
    (groupMeanDataAux G hG).1 (toDiscreteBCFAux f) + (groupMeanDataAux G hG).1 (toDiscreteBCFAux g)
  rw [heq, map_add]

theorem groupMean_mul_const {G : Type*} [Group G] (hG : TauCeti.HasFoelnerSets G)
    (c : ℝ) {f : G → ℝ} (hf : IsBoundedFun f) :
    groupMean G hG (fun x ↦ c * f x) = c * groupMean G hG f := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := discreteTopology_bot G
  have hcf : IsBoundedFun (fun x ↦ c * f x) := isBoundedFun_mul_const c hf
  have heq : toDiscreteBCFAux (fun x ↦ c * f x) = c • toDiscreteBCFAux f := by
    ext x
    change (toDiscreteBCFAux (fun x ↦ c * f x)) x = c * (toDiscreteBCFAux f) x
    rw [toDiscreteBCFAux_apply hcf, toDiscreteBCFAux_apply hf]
  change (groupMeanDataAux G hG).1 (toDiscreteBCFAux (fun x ↦ c * f x)) =
    c * (groupMeanDataAux G hG).1 (toDiscreteBCFAux f)
  rw [heq, map_smul, smul_eq_mul]

@[simp]
theorem groupMean_const {G : Type*} [Group G] (hG : TauCeti.HasFoelnerSets G) (c : ℝ) :
    groupMean G hG (fun _ ↦ c) = c := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := discreteTopology_bot G
  have hc : IsBoundedFun (fun _ : G ↦ c) := isBoundedFun_const c
  have heq : toDiscreteBCFAux (fun _ : G ↦ c) = c • (1 : G →ᵇ ℝ) := by
    ext x
    change (toDiscreteBCFAux (fun _ : G ↦ c)) x = c * 1
    rw [toDiscreteBCFAux_apply hc, mul_one]
  change (groupMeanDataAux G hG).1 (toDiscreteBCFAux (fun _ : G ↦ c)) = c
  rw [heq, map_smul, (groupMeanDataAux G hG).2.1, smul_eq_mul, mul_one]

theorem groupMean_nonneg {G : Type*} [Group G] (hG : TauCeti.HasFoelnerSets G)
    {f : G → ℝ} (hf : IsBoundedFun f) (h0 : ∀ x, 0 ≤ f x) :
    0 ≤ groupMean G hG f := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := discreteTopology_bot G
  have hle : (0 : G →ᵇ ℝ) ≤ toDiscreteBCFAux f := fun x ↦ by
    change 0 ≤ (toDiscreteBCFAux f) x
    rw [toDiscreteBCFAux_apply hf]
    exact h0 x
  exact map_nonneg (groupMeanDataAux G hG).1 hle

theorem groupMean_mono {G : Type*} [Group G] (hG : TauCeti.HasFoelnerSets G)
    {f g : G → ℝ} (hf : IsBoundedFun f) (hg : IsBoundedFun g) (hfg : ∀ x, f x ≤ g x) :
    groupMean G hG f ≤ groupMean G hG g := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := discreteTopology_bot G
  have hle : toDiscreteBCFAux f ≤ toDiscreteBCFAux g := fun x ↦ by
    change (toDiscreteBCFAux f) x ≤ (toDiscreteBCFAux g) x
    rw [toDiscreteBCFAux_apply hf, toDiscreteBCFAux_apply hg]
    exact hfg x
  exact OrderHomClass.mono (groupMeanDataAux G hG).1 hle

theorem abs_groupMean_le {G : Type*} [Group G] (hG : TauCeti.HasFoelnerSets G)
    {f : G → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |groupMean G hG f| ≤ C := by
  have hbd : IsBoundedFun f := ⟨C, hf⟩
  rw [abs_le]
  constructor
  · have h1 := groupMean_mono hG (isBoundedFun_const (-C)) hbd (fun x ↦ (abs_le.1 (hf x)).1)
    rwa [groupMean_const] at h1
  · have h2 := groupMean_mono hG hbd (isBoundedFun_const C) (fun x ↦ (abs_le.1 (hf x)).2)
    rwa [groupMean_const] at h2

theorem groupMean_mul_left {G : Type*} [Group G] (hG : TauCeti.HasFoelnerSets G)
    (g : G) {f : G → ℝ} (hf : IsBoundedFun f) :
    groupMean G hG (fun x ↦ f (g * x)) = groupMean G hG f := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := discreteTopology_bot G
  have hfg : IsBoundedFun (fun x ↦ f (g * x)) := isBoundedFun_comp hf (fun x ↦ g * x)
  have heq : toDiscreteBCFAux (fun x ↦ f (g * x)) =
      (toDiscreteBCFAux f).compContinuous (ContinuousMap.mulLeft g⁻¹⁻¹) := by
    ext x
    change (toDiscreteBCFAux (fun x ↦ f (g * x))) x = (toDiscreteBCFAux f) (g⁻¹⁻¹ * x)
    rw [toDiscreteBCFAux_apply hfg, toDiscreteBCFAux_apply hf, inv_inv]
  change (groupMeanDataAux G hG).1 (toDiscreteBCFAux (fun x ↦ f (g * x))) =
    (groupMeanDataAux G hG).1 (toDiscreteBCFAux f)
  rw [heq]
  exact (groupMeanDataAux G hG).2.2 g⁻¹ (toDiscreteBCFAux f)

theorem groupMean_sum {G ι : Type*} [Group G] (hG : TauCeti.HasFoelnerSets G)
    (s : Finset ι) (f : ι → G → ℝ) (hf : ∀ i ∈ s, IsBoundedFun (f i)) :
    groupMean G hG (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, groupMean G hG (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact groupMean_const hG 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : IsBoundedFun (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : IsBoundedFun (fun x ↦ ∑ i ∈ s, f i x) :=
      isBoundedFun_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [groupMean_add hG hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Specialization to Abelian Groups and Iterated Means on `Fin r → ℤ` -/

/-- Normalized positive translation-invariant mean on bounded real functions on any abelian
group `A`. -/
def addMean (A : Type*) [AddCommGroup A] (f : A → ℝ) : ℝ :=
  groupMean (Multiplicative A) (TauCeti.HasFoelnerSets.of_commGroup (Multiplicative A))
    (fun x ↦ f (Multiplicative.toAdd x))

theorem addMean_add {A : Type*} [AddCommGroup A] {f g : A → ℝ}
    (hf : IsBoundedFun f) (hg : IsBoundedFun g) :
    addMean A (fun x ↦ f x + g x) = addMean A f + addMean A g :=
  groupMean_add _ (isBoundedFun_comp hf _) (isBoundedFun_comp hg _)

theorem addMean_mul_const {A : Type*} [AddCommGroup A] (c : ℝ) {f : A → ℝ}
    (hf : IsBoundedFun f) :
    addMean A (fun x ↦ c * f x) = c * addMean A f :=
  groupMean_mul_const _ c (isBoundedFun_comp hf _)

@[simp]
theorem addMean_const {A : Type*} [AddCommGroup A] (c : ℝ) :
    addMean A (fun _ ↦ c) = c :=
  groupMean_const _ c

theorem addMean_nonneg {A : Type*} [AddCommGroup A] {f : A → ℝ}
    (hf : IsBoundedFun f) (h0 : ∀ x, 0 ≤ f x) :
    0 ≤ addMean A f :=
  groupMean_nonneg _ (isBoundedFun_comp hf _) (fun _ ↦ h0 _)

theorem addMean_mono {A : Type*} [AddCommGroup A] {f g : A → ℝ}
    (hf : IsBoundedFun f) (hg : IsBoundedFun g) (hfg : ∀ x, f x ≤ g x) :
    addMean A f ≤ addMean A g :=
  groupMean_mono _ (isBoundedFun_comp hf _) (isBoundedFun_comp hg _) (fun _ ↦ hfg _)

theorem abs_addMean_le {A : Type*} [AddCommGroup A] {f : A → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) :
    |addMean A f| ≤ C :=
  abs_groupMean_le _ (fun _ ↦ hf _)

theorem addMean_translate {A : Type*} [AddCommGroup A] (a : A) {f : A → ℝ}
    (hf : IsBoundedFun f) :
    addMean A (fun x ↦ f (a + x)) = addMean A f := by
  simpa [addMean] using groupMean_mul_left
    (TauCeti.HasFoelnerSets.of_commGroup (Multiplicative A))
    (Multiplicative.ofAdd a) (isBoundedFun_comp hf Multiplicative.toAdd)

theorem addMean_sum {A ι : Type*} [AddCommGroup A] (s : Finset ι) (f : ι → A → ℝ)
    (hf : ∀ i ∈ s, IsBoundedFun (f i)) :
    addMean A (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, addMean A (f i) :=
  groupMean_sum _ s (fun i x ↦ f i (Multiplicative.toAdd x))
    (fun i hi ↦ isBoundedFun_comp (hf i hi) _)

/-- Any bounded function on `ℤ` with finite support has mean `0`. -/
theorem addMean_int_eq_zero_of_finite_support {f : ℤ → ℝ} (hf : IsBoundedFun f)
    (S : Finset ℤ) (hS : ∀ k : ℤ, k ∉ S → f k = 0) :
    addMean ℤ f = 0 := by
  obtain ⟨C, hC⟩ := hf
  let C' : ℝ := max 0 C
  have hC' : 0 ≤ C' := le_max_left 0 C
  have hf' : ∀ k, |f k| ≤ C' := fun k ↦ (hC k).trans (le_max_right 0 C)
  have habs_le : ∀ N : ℕ, (N : ℝ) * addMean ℤ (fun k ↦ |f k|) ≤ C' := by
    intro N
    let M : ℤ := ((S.sup Int.natAbs : ℕ) : ℤ) * 2 + 1
    have hMpos : 0 < M := by positivity
    have hboundS : ∀ s ∈ S, |s| ≤ ((S.sup Int.natAbs : ℕ) : ℤ) := fun s hs ↦ by
      have h1 : s.natAbs ≤ S.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hs
      have h2 : |s| = (s.natAbs : ℤ) := Int.abs_eq_natAbs s
      omega
    let g : ℤ → ℝ := fun k ↦ ∑ j ∈ Finset.range N, |f (k + (j : ℤ) * M)|
    have hg_le : ∀ k : ℤ, |g k| ≤ C' := by
      intro k
      have hg_nonneg : 0 ≤ g k := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [abs_of_nonneg hg_nonneg]
      by_cases hex : ∃ j ∈ Finset.range N, k + (j : ℤ) * M ∈ S
      · obtain ⟨j₀, hj₀, hmem₀⟩ := hex
        have hother : ∀ j ∈ Finset.range N, j ≠ j₀ → |f (k + (j : ℤ) * M)| = 0 := by
          intro j _ hne
          have hnot : k + (j : ℤ) * M ∉ S := by
            intro hmem
            have h1 := hboundS _ hmem₀
            have h2 := hboundS _ hmem
            have hdiff : |(k + (j : ℤ) * M) - (k + (j₀ : ℤ) * M)| ≤
                2 * ((S.sup Int.natAbs : ℕ) : ℤ) := by
              have := abs_sub (k + (j : ℤ) * M) (k + (j₀ : ℤ) * M)
              omega
            have hdiff2 : (k + (j : ℤ) * M) - (k + (j₀ : ℤ) * M) = ((j : ℤ) - (j₀ : ℤ)) * M := by
              ring
            rw [hdiff2, abs_mul, abs_of_pos hMpos] at hdiff
            have hge1 : (1 : ℤ) ≤ |(j : ℤ) - (j₀ : ℤ)| :=
              Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne))
            have hmul : M ≤ |(j : ℤ) - (j₀ : ℤ)| * M := by nlinarith
            omega
          rw [hS _ hnot, abs_zero]
        have hsum : g k = |f (k + (j₀ : ℤ) * M)| := by
          change ∑ j ∈ Finset.range N, |f (k + (j : ℤ) * M)| = _
          rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ hother j hj hne) (fun h ↦ (h hj₀).elim)]
        rw [hsum]
        exact hf' _
      · push Not at hex
        have hzero : g k = 0 := Finset.sum_eq_zero fun j hj ↦ by
          rw [hS _ (hex j hj), abs_zero]
        rw [hzero]
        exact hC'
    have hmean_g : addMean ℤ g = (N : ℝ) * addMean ℤ (fun k ↦ |f k|) := by
      have hsum := addMean_sum (A := ℤ) (Finset.range N)
        (fun j k ↦ |f (k + (j : ℤ) * M)|)
        (fun j _ ↦ isBoundedFun_comp (isBoundedFun_abs ⟨C', hf'⟩) (fun k ↦ k + (j : ℤ) * M))
      have htr : ∀ j : ℕ, addMean ℤ (fun k ↦ |f (k + (j : ℤ) * M)|) =
          addMean ℤ (fun k ↦ |f k|) := fun j ↦ by
        simpa [add_comm] using addMean_translate (A := ℤ) ((j : ℤ) * M)
          (isBoundedFun_abs ⟨C', hf'⟩)
      simpa [g, htr] using hsum
    have hle := (abs_le.1 (abs_addMean_le hg_le)).2
    rwa [hmean_g] at hle
  have habs_zero : addMean ℤ (fun k ↦ |f k|) = 0 := by
    have hnn : 0 ≤ addMean ℤ (fun k ↦ |f k|) :=
      addMean_nonneg (isBoundedFun_abs ⟨C', hf'⟩) (fun _ ↦ abs_nonneg _)
    by_contra hne
    have hpos : 0 < addMean ℤ (fun k ↦ |f k|) := lt_of_le_of_ne hnn (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (C' / addMean ℤ (fun k ↦ |f k|))
    have h1 : C' < (N : ℝ) * addMean ℤ (fun k ↦ |f k|) := (div_lt_iff₀ hpos).1 hN
    linarith [habs_le N]
  have h1 : addMean ℤ f ≤ addMean ℤ (fun k ↦ |f k|) :=
    addMean_mono ⟨C', hf'⟩ (isBoundedFun_abs ⟨C', hf'⟩) (fun k ↦ le_abs_self (f k))
  have h2 : addMean ℤ (fun k ↦ -|f k|) ≤ addMean ℤ f :=
    addMean_mono (isBoundedFun_mul_const (-1) (isBoundedFun_abs ⟨C', hf'⟩) |> fun ⟨D, hD⟩ ↦
      ⟨D, fun k ↦ by simpa using hD k⟩) ⟨C', hf'⟩ (fun k ↦ neg_abs_le (f k))
  have hneg : addMean ℤ (fun k ↦ -|f k|) = 0 := by
    have := addMean_mul_const (A := ℤ) (-1) (isBoundedFun_abs ⟨C', hf'⟩)
    simpa [habs_zero] using this
  linarith

/-- Iterated discrete mean on `(Fin r → ℤ) → ℝ`, integrating out coordinates from last to first. -/
def iterMean : (r : ℕ) → ((Fin r → ℤ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | r + 1, F => iterMean r (fun v ↦ addMean ℤ (fun z ↦ F (Fin.snoc v z)))

theorem abs_iterMean_le (r : ℕ) {F : (Fin r → ℤ) → ℝ} {C : ℝ} (hF : ∀ w, |F w| ≤ C) :
    |iterMean r F| ≤ C := by
  induction r with
  | zero => exact hF Fin.elim0
  | succ r ih =>
    exact ih fun v ↦ abs_addMean_le fun z ↦ hF (Fin.snoc v z)

@[simp]
theorem iterMean_const (r : ℕ) (c : ℝ) : iterMean r (fun _ ↦ c) = c := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [iterMean, addMean_const]
    exact ih

theorem iterMean_add (r : ℕ) {F G : (Fin r → ℤ) → ℝ}
    (hF : IsBoundedFun F) (hG : IsBoundedFun G) :
    iterMean r (fun w ↦ F w + G w) = iterMean r F + iterMean r G := by
  induction r with
  | zero => rfl
  | succ r ih =>
    obtain ⟨CF, hCF⟩ := hF
    obtain ⟨CG, hCG⟩ := hG
    simp only [iterMean]
    have hpt : (fun v : Fin r → ℤ ↦ addMean ℤ (fun z ↦ F (Fin.snoc v z) + G (Fin.snoc v z))) =
        fun v ↦ addMean ℤ (fun z ↦ F (Fin.snoc v z)) + addMean ℤ (fun z ↦ G (Fin.snoc v z)) := by
      funext v
      exact addMean_add ⟨CF, fun z ↦ hCF _⟩ ⟨CG, fun z ↦ hCG _⟩
    rw [hpt]
    exact ih ⟨CF, fun v ↦ abs_addMean_le fun z ↦ hCF _⟩ ⟨CG, fun v ↦ abs_addMean_le fun z ↦ hCG _⟩

theorem iterMean_mul_const (r : ℕ) (c : ℝ) {F : (Fin r → ℤ) → ℝ} (hF : IsBoundedFun F) :
    iterMean r (fun w ↦ c * F w) = c * iterMean r F := by
  induction r with
  | zero => rfl
  | succ r ih =>
    obtain ⟨C, hC⟩ := hF
    simp only [iterMean]
    have hpt : (fun v : Fin r → ℤ ↦ addMean ℤ (fun z ↦ c * F (Fin.snoc v z))) =
        fun v ↦ c * addMean ℤ (fun z ↦ F (Fin.snoc v z)) := by
      funext v
      exact addMean_mul_const c ⟨C, fun z ↦ hC _⟩
    rw [hpt]
    exact ih ⟨C, fun v ↦ abs_addMean_le fun z ↦ hC _⟩

theorem iterMean_sum {ι : Type*} (r : ℕ) (s : Finset ι) (F : ι → (Fin r → ℤ) → ℝ)
    (hF : ∀ i ∈ s, IsBoundedFun (F i)) :
    iterMean r (fun w ↦ ∑ i ∈ s, F i w) = ∑ i ∈ s, iterMean r (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact iterMean_const r 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hFa : IsBoundedFun (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : IsBoundedFun (fun w ↦ ∑ i ∈ s, F i w) :=
      isBoundedFun_sum s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [iterMean_add r hFa hFs, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma snoc_comp_succAbove_castSucc {r : ℕ} (v : Fin (r + 1) → ℤ) (z : ℤ)
    (j : Fin (r + 1)) :
    (fun k : Fin (r + 1) ↦ (Fin.snoc v z : Fin (r + 2) → ℤ) (j.castSucc.succAbove k)) =
      Fin.snoc (fun t : Fin r ↦ v (j.succAbove t)) z := by
  funext k
  refine Fin.lastCases ?_ (fun t ↦ ?_) k
  · have hlt : j.castSucc < Fin.last (r + 1) := Fin.castSucc_lt_last j
    have h1 : j.castSucc.succAbove (Fin.last r) = Fin.last (r + 1) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.2 hlt)]
      exact Fin.succ_last r
    rw [h1, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc]

private lemma snoc_comp_succAbove_last {r : ℕ} (v : Fin (r + 1) → ℤ) (z : ℤ) :
    (fun k : Fin (r + 1) ↦ (Fin.snoc v z : Fin (r + 2) → ℤ) ((Fin.last (r + 1)).succAbove k)) =
      v := by
  funext k
  rw [Fin.succAbove_last, Fin.snoc_castSucc]

theorem iterMean_comp_succAbove (r : ℕ) (i : Fin (r + 2)) {F : (Fin (r + 1) → ℤ) → ℝ}
    (hF : IsBoundedFun F) :
    iterMean (r + 2) (fun w ↦ F (fun k ↦ w (i.succAbove k))) = iterMean (r + 1) F := by
  induction r with
  | zero =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [iterMean]
      have h1 : ∀ v : Fin 1 → ℤ,
          (fun z : ℤ ↦ F (fun k ↦ (Fin.snoc v z : Fin 2 → ℤ) ((Fin.last 1).succAbove k))) =
            fun _ ↦ F v := fun v ↦ by
        funext z; rw [snoc_comp_succAbove_last]
      simp_rw [h1, addMean_const]
    · have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      simp only [iterMean]
      have h1 : ∀ v : Fin 1 → ℤ,
          (fun z : ℤ ↦ F (fun k ↦ (Fin.snoc v z : Fin 2 → ℤ) ((0 : Fin 1).castSucc.succAbove k))) =
            fun z ↦ F (Fin.snoc Fin.elim0 z) := fun v ↦ by
        funext z
        rw [snoc_comp_succAbove_castSucc]
        congr 2
        funext t
        exact Fin.elim0 t
      simp_rw [h1, addMean_const]
  | succ r ih =>
    obtain ⟨C, hC⟩ := hF
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [iterMean]
      have h1 : ∀ v : Fin (r + 2) → ℤ,
          (fun z : ℤ ↦
            F (fun k ↦ (Fin.snoc v z : Fin (r + 3) → ℤ) ((Fin.last (r + 2)).succAbove k))) =
            fun _ ↦ F v := fun v ↦ by
        funext z; rw [snoc_comp_succAbove_last]
      simp_rw [h1, addMean_const]
    · simp only [iterMean]
      have h1 : ∀ v : Fin (r + 2) → ℤ,
          (fun z : ℤ ↦ F (fun k ↦ (Fin.snoc v z : Fin (r + 3) → ℤ) (j.castSucc.succAbove k))) =
            fun z ↦ F (Fin.snoc (fun t ↦ v (j.succAbove t)) z) := fun v ↦ by
        funext z; rw [snoc_comp_succAbove_castSucc]
      simp_rw [h1]
      exact ih j ⟨C, fun u ↦ abs_addMean_le fun z ↦ hC _⟩

theorem iterMean_eq_zero_of_injective (r : ℕ) {F : (Fin r → ℤ) → ℝ}
    (hF : IsBoundedFun F) (hinj : ∀ w : Fin r → ℤ, Function.Injective w → F w = 0) :
    iterMean r F = 0 := by
  induction r with
  | zero => exact hinj Fin.elim0 fun a ↦ Fin.elim0 a
  | succ r ih =>
    obtain ⟨C, hC⟩ := hF
    simp only [iterMean]
    refine ih ⟨C, fun v ↦ abs_addMean_le fun z ↦ hC _⟩ fun v hv ↦ ?_
    refine addMean_int_eq_zero_of_finite_support ⟨C, fun z ↦ hC _⟩
      (Finset.univ.image v) fun z hz ↦ ?_
    apply hinj
    intro a b hab
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => rfl
      | cast b' =>
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact (hz (Finset.mem_image.2 ⟨b', Finset.mem_univ b', hab.symm⟩)).elim
    | cast a' =>
      cases b using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact (hz (Finset.mem_image.2 ⟨a', Finset.mem_univ a', hab⟩)).elim
      | cast b' =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hv hab)

end PaperLib.BoundedCohomology
