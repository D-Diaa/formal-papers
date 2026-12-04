module

public import PaperLib.Probability.RandomWalk.RandomEnvironment.EscapeDichotomy
public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.StrongLaw

/-!
# Directional Transience Renewal Law and Kac Integrability for RWRE

Building on `PaperLib.Probability.RandomWalk.RandomEnvironment.Regeneration` and
`PaperLib.Probability.RandomWalk.RandomEnvironment.EscapeDichotomy`, this module establishes
the Sznitman–Zerner directional strong law of large numbers on each coordinate transience event
`{x | Tendsto (fun n ↦ x n i) atTop atTop}` for arbitrary nearest-neighbor i.i.d. RWRE on `ℤ^d`
without ellipticity assumptions (Sznitman–Zerner 1999; Zerner 2002; Holmes–Salisbury 2014):

1. **Renewal shift and cumulative slab increments** (`regenShift`, `regenObs`, `cumRegenTime`,
   `cumRegenPos`): exact joint annealed factorization of `(regenObs i, regenShift i)`, measure
   preservation of `regenShift i` under the conditional non-backtracking law, and pairwise
   independence plus identical distribution of post-regeneration increments.
2. **Kac spatial integrability**: finite expected spatial slab increment proved via level-hitting
   density and dominated convergence, ruling out infinite-mean spatial jumps.
3. **Directional transience SLLN** (`exists_velocity_on_coordTransient`): deterministic asymptotic
   speed `v ≥ 0` on `{x n i → +∞}` across both finite-mean and infinite-mean regeneration-time
   regimes.

## Main declarations

- `ProbabilityTheory.RWRE.regenShift`, `ProbabilityTheory.RWRE.regenObs`,
  `ProbabilityTheory.RWRE.cumRegenTime`, `ProbabilityTheory.RWRE.cumRegenPos`,
  `ProbabilityTheory.RWRE.measurable_regenShift`, `ProbabilityTheory.RWRE.measurable_regenObs`
- `ProbabilityTheory.RWRE.exists_velocity_on_coordTransient`,
  `ProbabilityTheory.RWRE.cumRegenPos_detOrbit_const`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Topology

namespace ProbabilityTheory.RWRE

/-! ### 1. Renewal Shift, Cumulative Increments, and Joint Factorization -/

/-- Post-regeneration centered trajectory `pathDelta τ₁ x` (defaulting to `0` if `τ₁ = ⊤`). -/
def regenShift {d : ℕ} (i : Fin d) (x : ℕ → Site d) : ℕ → Site d :=
  match firstRegenTime i x with
  | ⊤ => 0
  | (t : ℕ) => pathDelta t x

/-- First regeneration increment pair `(τ₁, (x τ₁ i - x 0 i).toNat)` in `ℕ × ℕ` (`(0, 0)` if
`τ₁ = ⊤`). -/
def regenObs {d : ℕ} (i : Fin d) (x : ℕ → Site d) : ℕ × ℕ :=
  match firstRegenTime i x with
  | ⊤ => (0, 0)
  | (t : ℕ) => (t, (x t i - x 0 i).toNat)

/-- Cumulative regeneration time `τ_m : ℕ` summed along the first `m` iterates of `regenShift`. -/
def cumRegenTime {d : ℕ} (i : Fin d) (m : ℕ) (x : ℕ → Site d) : ℕ :=
  ∑ k ∈ Finset.range m, (regenObs i ((regenShift i)^[k] x)).1

/-- Cumulative coordinate advance `X_{τ_m} · e_i` in `ℕ` summed along the first `m` iterates of
`regenShift`. -/
def cumRegenPos {d : ℕ} (i : Fin d) (m : ℕ) (x : ℕ → Site d) : ℕ :=
  ∑ k ∈ Finset.range m, (regenObs i ((regenShift i)^[k] x)).2

/-- `regenShift i` is measurable on trajectory space. -/
@[fun_prop] theorem measurable_regenShift {d : ℕ} (i : Fin d) :
    Measurable (regenShift i : (ℕ → Site d) → ℕ → Site d) := by
  intro s hs
  have heq : regenShift i ⁻¹' s =
      ({x | firstRegenTime i x ≠ ⊤}ᶜ ∩ (fun _ : ℕ → Site d ↦ (0 : ℕ → Site d)) ⁻¹' s) ∪
      ⋃ t : ℕ, ({x | firstRegenTime i x = (t : ℕ∞)} ∩ pathDelta t ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, Set.mem_iUnion, regenShift, Classical.not_not]
    cases h : firstRegenTime i x with
    | top =>
      refine ⟨fun hsx ↦ Or.inl ⟨rfl, hsx⟩, ?_⟩
      rintro (⟨-, hsx⟩ | ⟨t, htop, -⟩)
      · exact hsx
      · exact absurd htop.symm (ENat.natCast_ne_top t)
    | coe t =>
      refine ⟨fun hsx ↦ Or.inr ⟨t, rfl, hsx⟩, ?_⟩
      rintro (⟨htop, -⟩ | ⟨t', htt', hsx⟩)
      · exact absurd htop (ENat.natCast_ne_top t)
      · cases ENat.natCast_inj.mp htt'; exact hsx
  rw [heq]
  exact ((measurableSet_firstRegenTime_ne_top i).compl.inter (measurable_const hs)).union
    (MeasurableSet.iUnion fun t ↦
      (measurableSet_firstRegenTime_eq_coe i t).inter ((measurable_pathDelta t) hs))

/-- `regenObs i` is measurable on trajectory space. -/
@[fun_prop] theorem measurable_regenObs {d : ℕ} (i : Fin d) :
    Measurable (regenObs i : (ℕ → Site d) → ℕ × ℕ) := by
  intro s hs
  have heq : regenObs i ⁻¹' s =
      ({x | firstRegenTime i x ≠ ⊤}ᶜ ∩ (fun _ : ℕ → Site d ↦ ((0, 0) : ℕ × ℕ)) ⁻¹' s) ∪
      ⋃ t : ℕ, ({x | firstRegenTime i x = (t : ℕ∞)} ∩
        {x | (t, (x t i - x 0 i).toNat) ∈ s}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, Set.mem_iUnion, regenObs, Classical.not_not]
    cases h : firstRegenTime i x with
    | top =>
      refine ⟨fun hsx ↦ Or.inl ⟨rfl, hsx⟩, ?_⟩
      rintro (⟨-, hsx⟩ | ⟨t, htop, -⟩)
      · exact hsx
      · exact absurd htop.symm (ENat.natCast_ne_top t)
    | coe t =>
      refine ⟨fun hsx ↦ Or.inr ⟨t, rfl, hsx⟩, ?_⟩
      rintro (⟨htop, -⟩ | ⟨t', htt', hsx⟩)
      · exact absurd htop (ENat.natCast_ne_top t)
      · cases ENat.natCast_inj.mp htt'; exact hsx
  rw [heq]
  refine ((measurableSet_firstRegenTime_ne_top i).compl.inter
    (measurable_const hs)).union (MeasurableSet.iUnion fun t ↦ ?_)
  refine (measurableSet_firstRegenTime_eq_coe i t).inter
    (measurableSet_of_prefix_congr t fun x y hxy ↦ ?_)
  rw [hxy t le_rfl, hxy 0 (Nat.zero_le t)]

/-- Deterministic witness: along the ballistic orbit in direction `(i, true)`, the cumulative
spatial regeneration position at step `m` equals `m`. -/
@[simp]
theorem cumRegenPos_detOrbit_const {d : ℕ} (i : Fin d) (m : ℕ) :
    cumRegenPos i m (detOrbit fun _ : Site d ↦ (i, true)) = m := by
  let x := detOrbit fun _ : Site d ↦ (i, true)
  have hx_shift : regenShift i x = x := by
    have h1 : firstRegenTime i x = ((1 : ℕ) : ℕ∞) := firstRegenTime_detOrbit_const i
    rw [regenShift, h1]
    change pathDelta 1 x = x
    ext n j
    have hdet : ∀ k : ℕ, x k = (k : ℤ) • stepVec d (i, true) := by
      intro k; induction k with
      | zero => simp [x]
      | succ k ih => simp [x, detOrbit_succ, ih, add_smul, one_smul]
    simp only [pathDelta_apply, hdet (1 + n), hdet 1, hdet n, Pi.sub_apply, Pi.smul_apply]
    push_cast; ring
  have hx_iter : ∀ k : ℕ, (regenShift i)^[k] x = x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hx_shift]
  have hx_obs : (regenObs i x).2 = 1 := by
    rw [regenObs, firstRegenTime_detOrbit_const i]
    change (x 1 i - x 0 i).toNat = 1
    simp [x, detOrbit_succ]
  change ∑ k ∈ Finset.range m, (regenObs i ((regenShift i)^[k] x)).2 = m
  simp [hx_iter, hx_obs]

private theorem regenStage_fst_lt_of_lt {d : ℕ} (i : Fin d) (m₀ : ℤ) {k₁ k₂ t₁ t₂ : ℕ}
    {x : ℕ → Site d} (hk : k₁ < k₂) (ht₁ : (regenStage i m₀ k₁ x).1 = (t₁ : ℕ∞))
    (ht₂ : (regenStage i m₀ k₂ x).1 = (t₂ : ℕ∞)) :
    t₁ < t₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  clear hk
  induction m generalizing t₂ with
  | zero =>
    cases hr : (regenStage i m₀ k₁ x).2 with
    | top =>
      rw [regenStage_succ_fst_of_snd_eq_top i m₀ k₁ hr] at ht₂
      exact absurd ht₂.symm (ENat.natCast_ne_top t₂)
    | coe r =>
      obtain ⟨s, hsr, hs, -⟩ := (regenStage_snd_eq_coe_iff i m₀ k₁ x r).mp hr
      cases ENat.natCast_inj.mp (ht₁.symm.trans hs)
      exact Nat.lt_of_le_of_lt hsr (regenStage_snd_lt_succ_fst i m₀ k₁ r t₂ hr ht₂)
  | succ m ih =>
    rw [← Nat.add_assoc k₁ m 1] at ht₂
    cases hr : (regenStage i m₀ (k₁ + m + 1) x).2 with
    | top =>
      rw [regenStage_succ_fst_of_snd_eq_top i m₀ (k₁ + m + 1) hr] at ht₂
      exact absurd ht₂.symm (ENat.natCast_ne_top t₂)
    | coe r =>
      obtain ⟨s, hsr, hs, -⟩ := (regenStage_snd_eq_coe_iff i m₀ (k₁ + m + 1) x r).mp hr
      exact lt_trans (ih hs)
        (Nat.lt_of_le_of_lt hsr (regenStage_snd_lt_succ_fst i m₀ (k₁ + m + 1) r t₂ hr ht₂))

private theorem annealed_firstRegen_mul_eq {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (B : Set (ℕ × ℕ)) {C : Set (ℕ → Site d)} (hC : MeasurableSet C) (req : Bool) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
        {x | firstRegenTime i x ≠ ⊤ ∧ (req = true → backtrackTime i x = ⊤) ∧
          regenObs i x ∈ B ∧ regenShift i x ∈ C} *
      annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) {y | backtrackTime i y = ⊤} =
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
        {x | firstRegenTime i x ≠ ⊤ ∧ (req = true → backtrackTime i x = ⊤) ∧
          regenObs i x ∈ B} *
      annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
        (C ∩ {y | backtrackTime i y = ⊤}) := by
  have : NeZero d := neZero_of_measure_localEnv ν
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  let P := annealedPathLaw Q
  let Dtop : Set (ℕ → Site d) := {y | backtrackTime i y = ⊤}
  let Ppref (p : ℕ × ℕ) (x : ℕ → Site d) : Prop :=
    x 0 = 0 ∧ (regenStage i 1 p.1 x).1 = (p.2 : ℕ∞) ∧
      (req = true → ∀ j ≤ p.2, x 0 i ≤ x j i) ∧ (p.2, (x p.2 i - x 0 i).toNat) ∈ B
  have hPpref_congr (p : ℕ × ℕ) :
      ∀ x y : ℕ → Site d, (∀ j ≤ p.2, x j = y j) → (Ppref p x ↔ Ppref p y) := fun x y hxy ↦ by
    dsimp only [Ppref]
    rw [hxy 0 (Nat.zero_le p.2), hxy p.2 le_rfl]
    exact and_congr_right fun _ ↦ and_congr ((regenStage_props i le_rfl p.1).1 p.2 x y hxy)
      (and_congr_left fun _ ↦ imp_congr_right fun _ ↦ forall₂_congr fun j hj ↦ by rw [hxy j hj])
  have hPpref_disj (S : Set (ℕ → Site d)) : Pairwise fun p₁ p₂ : ℕ × ℕ ↦
      Disjoint {x | Ppref p₁ x ∧ pathDelta p₁.2 x ∈ S ∩ Dtop}
        {x | Ppref p₂ x ∧ pathDelta p₂.2 x ∈ S ∩ Dtop} := fun p₁ p₂ hne ↦ by
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ hne ?_
    dsimp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Ppref, Dtop] at hx1 hx2
    have hf1 : firstRegenTime i x = (p₁.2 : ℕ∞) :=
      (firstRegenTime_eq_coe_iff i x p₁.2).mpr ⟨p₁.1, hx1.1.2.1, hx1.2.2⟩
    have hf2 : firstRegenTime i x = (p₂.2 : ℕ∞) :=
      (firstRegenTime_eq_coe_iff i x p₂.2).mpr ⟨p₂.1, hx2.1.2.1, hx2.2.2⟩
    have ht : p₁.2 = p₂.2 := ENat.natCast_inj.mp (hf1.symm.trans hf2)
    have hk : p₁.1 = p₂.1 := by
      rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
      · exact False.elim (Nat.ne_of_lt (regenStage_fst_lt_of_lt i 1 hlt hx1.1.2.1 hx2.1.2.1) ht)
      · exact heq
      · exact False.elim (Nat.ne_of_gt (regenStage_fst_lt_of_lt i 1 hgt hx2.1.2.1 hx1.1.2.1) ht)
    exact Prod.ext hk ht
  have h_ae_decomp (S : Set (ℕ → Site d)) (hS : MeasurableSet S) :
      P {x | firstRegenTime i x ≠ ⊤ ∧ (req = true → backtrackTime i x = ⊤) ∧
          regenObs i x ∈ B ∧ regenShift i x ∈ S} =
        ∑' p : ℕ × ℕ, P {x | Ppref p x ∧ pathDelta p.2 x ∈ S ∩ Dtop} := by
    have hae0 : ∀ᵐ x ∂P, x 0 = 0 :=
      (ae_isNearestNeighborPath_annealedPathLaw Q).mono fun _ h ↦
        ((isNearestNeighborPath_iff _).mp h).1
    have hcongr : P {x | firstRegenTime i x ≠ ⊤ ∧ (req = true → backtrackTime i x = ⊤) ∧
          regenObs i x ∈ B ∧ regenShift i x ∈ S} =
        P (⋃ p : ℕ × ℕ, {x | Ppref p x ∧ pathDelta p.2 x ∈ S ∩ Dtop}) := by
      refine measure_congr (hae0.mono fun x hx0 ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Ppref, Dtop]
      constructor
      · rintro ⟨hfin, hreq, hobs, hsh⟩
        set t := (firstRegenTime i x).toNat
        have ht : firstRegenTime i x = (t : ℕ∞) := (ENat.natCast_toNat hfin).symm
        obtain ⟨k, hkt, hbt⟩ := (firstRegenTime_eq_coe_iff i x t).mp ht
        refine ⟨(k, t), ⟨hx0, hkt, fun hr j _ ↦ (backtrackTime_eq_top_iff i x).mp (hreq hr) j, ?_⟩,
          ?_, hbt⟩
        · simpa [regenObs, ht] using hobs
        · simpa [regenShift, ht] using hsh
      · rintro ⟨⟨k, t⟩, ⟨_, hkt, hreq, hobs⟩, hsh, hbt⟩
        have ht : firstRegenTime i x = (t : ℕ∞) :=
          (firstRegenTime_eq_coe_iff i x t).mpr ⟨k, hkt, hbt⟩
        refine ⟨ht ▸ ENat.natCast_ne_top t, fun hr ↦ ?_, by simpa [regenObs, ht] using hobs,
          by simpa [regenShift, ht] using hsh⟩
        rw [backtrackTime_eq_top_iff]
        intro n
        rcases le_or_gt n t with hle | hgt
        · exact hreq hr n hle
        · have hge_t := ((regenStage_props i le_rfl k).2 t x hkt).2.1
          have hpost := (backtrackTime_eq_top_iff i (pathDelta t x)).mp hbt (n - t)
          simp only [pathDelta_apply, Pi.sub_apply, Nat.add_zero, sub_self,
            show t + (n - t) = n by omega] at hpost
          omega
    rw [hcongr, measure_iUnion (hPpref_disj S)
      (fun p ↦ (measurableSet_of_prefix_congr p.2 (hPpref_congr p)).inter
        ((measurable_pathDelta p.2) (hS.inter (measurableSet_backtrackTime_eq_top i))))]
  have h1 := h_ae_decomp C hC
  have h2 := h_ae_decomp Set.univ MeasurableSet.univ
  have huniv_eq : {x : ℕ → Site d | firstRegenTime i x ≠ ⊤ ∧
      (req = true → backtrackTime i x = ⊤) ∧ regenObs i x ∈ B ∧ regenShift i x ∈ Set.univ} =
    {x | firstRegenTime i x ≠ ⊤ ∧ (req = true → backtrackTime i x = ⊤) ∧ regenObs i x ∈ B} := by
    ext x; simp
  rw [huniv_eq, Set.univ_inter] at h2
  rw [h1, h2, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p ↦ ?_
  have hf1 := annealedPathLaw_prefix_inter_of_nonneg_local i ν p.2 (hPpref_congr p)
    (fun x _ hx ↦ ((regenStage_props i le_rfl p.1).2 p.2 x hx.2.1).2.2)
    (hC.inter (measurableSet_backtrackTime_eq_top i))
    (fun _ _ hω ↦ quenchedPathLaw_inter_backtrackTime_eq_top_congr hω hC)
  have hf2 := annealedPathLaw_prefix_inter_of_nonneg_local i ν p.2 (hPpref_congr p)
    (fun x _ hx ↦ ((regenStage_props i le_rfl p.1).2 p.2 x hx.2.1).2.2)
    (measurableSet_backtrackTime_eq_top i)
    (fun _ _ hω ↦ by
      simpa using quenchedPathLaw_inter_backtrackTime_eq_top_congr hω MeasurableSet.univ)
  change P {x | Ppref p x ∧ pathDelta p.2 x ∈ C ∩ Dtop} * P Dtop =
    P {x | Ppref p x ∧ pathDelta p.2 x ∈ Dtop} * P (C ∩ Dtop)
  dsimp only [P, Q, Dtop]
  rw [hf1, hf2]
  ac_rfl

private theorem identDistrib_and_pairwise_indepFun_iterate {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {T : Ω → Ω} {f : Ω → α}
    (hT : MeasurePreserving T μ μ) (hf : Measurable f) (hind : IndepFun f T μ) :
    (∀ m : ℕ, IdentDistrib (f ∘ T^[m]) f μ μ) ∧
      Pairwise fun m₁ m₂ : ℕ ↦ IndepFun (f ∘ T^[m₁]) (f ∘ T^[m₂]) μ := by
  have hident : ∀ m : ℕ, IdentDistrib (f ∘ T^[m]) f μ μ := fun m ↦
    ⟨(hf.comp (hT.measurable.iterate m)).aemeasurable, hf.aemeasurable, by
      rw [← Measure.map_map hf (hT.measurable.iterate m), (hT.iterate m).map_eq]⟩
  have hlt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → IndepFun (f ∘ T^[m₁]) (f ∘ T^[m₂]) μ := by
    intro m₁ m₂ h12
    let g : Ω → α := f ∘ T^[m₂ - m₁ - 1]
    have hg : Measurable g := hf.comp (hT.measurable.iterate _)
    have hg_ind : IndepFun f (g ∘ T) μ := hind.comp measurable_id hg
    have hcomp : (f ∘ T^[m₂]) = (g ∘ T) ∘ T^[m₁] := by
      ext ω
      dsimp only [Function.comp_apply, g]
      rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
      congr 2; omega
    rw [hcomp, indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hmp := hT.iterate m₁
    have hpre : (f ∘ T^[m₁]) ⁻¹' s ∩ ((g ∘ T) ∘ T^[m₁]) ⁻¹' t =
        T^[m₁] ⁻¹' (f ⁻¹' s ∩ (g ∘ T) ⁻¹' t) := rfl
    rw [hpre, hmp.measure_preimage ((hf hs).inter ((hg.comp hT.measurable) ht)).nullMeasurableSet,
      indepFun_iff_measure_inter_preimage_eq_mul.mp hg_ind s t hs ht,
      ← hmp.measure_preimage (hf hs).nullMeasurableSet,
      ← hmp.measure_preimage ((hg.comp hT.measurable) ht).nullMeasurableSet]
    rfl
  refine ⟨hident, fun m₁ m₂ hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h12 | h21
  · exact hlt h12
  · exact (hlt h21).symm

/-! ### 2. Level Hitting Along Cumulative Regeneration Times -/

private theorem exists_firstRegenTime_le_of_hitLevel_backtrack_top {d : ℕ} {i : Fin d}
    {x : ℕ → Site d} (hnn : IsNearestNeighborPath x) {l : ℤ} (hl : 1 ≤ l) {t : ℕ}
    (hhit : hitLevel i l x = (t : ℕ∞)) (hbt : backtrackTime i (pathDelta t x) = ⊤) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ t ∧ firstRegenTime i x = (s : ℕ∞) := by
  have hx0i : x 0 i = 0 := by rw [((isNearestNeighborPath_iff _).mp hnn).1]; rfl
  obtain ⟨hge_l, hlt_l⟩ := (hitLevel_eq_coe_iff i l x t).mp hhit
  have ht1 : 1 ≤ t := by by_contra! ht0; interval_cases t; omega
  have hxt_eq : x t i = l := by
    have hp := hlt_l (t - 1) (by omega)
    have hst := abs_sub_coord_le_one_of_isNearestNeighborPath hnn (t - 1) i
    rw [show t - 1 + 1 = t by omega, abs_le] at hst; omega
  have hpost : ∀ n ≥ t, l ≤ x n i := fun n hn ↦ by
    have hb := (backtrackTime_eq_top_iff i (pathDelta t x)).mp hbt (n - t)
    simp only [pathDelta_apply, Pi.sub_apply, Nat.add_zero, sub_self,
      show t + (n - t) = n by omega] at hb
    omega
  have hind : ∀ k : ℕ,
      (∃ j < k, ∃ s ≤ t, (regenStage i 1 j x).1 = (s : ℕ∞) ∧ (regenStage i 1 j x).2 = ⊤) ∨
      (∃ s : ℕ, k < s ∧ s ≤ t ∧ (regenStage i 1 k x).1 = (s : ℕ∞)) := by
    intro k; induction k with
    | zero =>
      right
      have hne : hitLevel i (x 0 i + 1) x ≠ ⊤ :=
        (hitLevel_ne_top_iff i _ x).mpr ⟨t, by omega⟩
      set s₀ := (hitLevel i (x 0 i + 1) x).toNat
      have hs₀ : hitLevel i (x 0 i + 1) x = (s₀ : ℕ∞) := (ENat.natCast_toNat hne).symm
      obtain ⟨hge0, hlt0⟩ := (hitLevel_eq_coe_iff i (x 0 i + 1) x s₀).mp hs₀
      have hs₀_pos : 0 < s₀ := by by_contra! h0; interval_cases s₀; omega
      have hs₀_le : s₀ ≤ t := by by_contra! hgt; have := hlt0 t hgt; omega
      exact ⟨s₀, hs₀_pos, hs₀_le, (regenStage_zero_fst i 1 x).trans hs₀⟩
    | succ k ih =>
      rcases ih with ⟨j, hjk, s, hst, hs, hr⟩ | ⟨s, hks, hst, hs⟩
      · exact Or.inl ⟨j, Nat.lt_succ_of_lt hjk, s, hst, hs, hr⟩
      · rcases eq_or_ne (regenStage i 1 k x).2 ⊤ with hrtop | hrne
        · exact Or.inl ⟨k, Nat.lt_succ_self k, s, hst, hs, hrtop⟩
        · right
          set r := ((regenStage i 1 k x).2).toNat
          have hr : (regenStage i 1 k x).2 = (r : ℕ∞) := (ENat.natCast_toNat hrne).symm
          obtain ⟨s', hsr, hs', hbt_s⟩ := (regenStage_snd_eq_coe_iff i 1 k x r).mp hr
          cases ENat.natCast_inj.mp (hs.symm.trans hs')
          have hst_lt : s < t := by
            rcases lt_or_eq_of_le hst with hlt | rfl
            · exact hlt
            · exact absurd ((regenStage_snd_eq_top_iff_of_fst_eq_coe i 1 k s hs).mpr hbt) hrne
          have hxr_lt : x r i < l := by
            have hb_lt := ((backtrackTime_eq_coe_iff i (pathDelta s x) (r - s)).mp hbt_s).1
            simp only [pathDelta_apply, Pi.sub_apply, Nat.add_zero, sub_self,
              show s + (r - s) = r by omega] at hb_lt
            have : x r i < x s i := by omega
            exact lt_trans this (hlt_l s hst_lt)
          have hrt : r < t := by by_contra! htr; exact not_le_of_gt hxr_lt (hpost r htr)
          have hM_lt : ((Finset.range (r + 1)).image (fun j ↦ x j i)).max' (by simp) < l := by
            rw [Finset.max'_lt_iff]
            rintro _ hj
            obtain ⟨j, hjr, rfl⟩ := Finset.mem_image.mp hj
            exact hlt_l j (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hjr)) hrt)
          have hnext_ne : hitLevel i
              (((Finset.range (r + 1)).image (fun j ↦ x j i)).max' (by simp) + 1) x ≠ ⊤ :=
            (hitLevel_ne_top_iff i _ x).mpr ⟨t, by omega⟩
          set s₁ := (hitLevel i
            (((Finset.range (r + 1)).image (fun j ↦ x j i)).max' (by simp) + 1) x).toNat
          have hs₁_hit : hitLevel i
              (((Finset.range (r + 1)).image (fun j ↦ x j i)).max' (by simp) + 1) x = (s₁ : ℕ∞) :=
            (ENat.natCast_toNat hnext_ne).symm
          have hs₁ : (regenStage i 1 (k + 1) x).1 = (s₁ : ℕ∞) :=
            (regenStage_succ_fst_of_snd_eq_coe i 1 k r hr).trans hs₁_hit
          have hrs₁ : r < s₁ := regenStage_snd_lt_succ_fst i 1 k r s₁ hr hs₁
          have hs₁_le : s₁ ≤ t := by
            by_contra! hgt
            have := ((hitLevel_eq_coe_iff i _ x s₁).mp hs₁_hit).2 t hgt
            omega
          exact ⟨s₁, by omega, hs₁_le, hs₁⟩
  rcases hind t with ⟨j, _, s, hst, hs, hr⟩ | ⟨s, hts, hst, _⟩
  · refine ⟨s, ((regenStage_props i le_rfl j).2 s x hs).1, hst, ?_⟩
    exact (firstRegenTime_eq_coe_iff i x s).mpr
      ⟨j, hs, (regenStage_snd_eq_top_iff_of_fst_eq_coe i 1 j s hs).mp hr⟩
  · omega

private theorem cumRegenPos_succ_eq {d : ℕ} (i : Fin d) (m : ℕ) (x : ℕ → Site d) :
    cumRegenPos i (m + 1) x = (regenObs i x).2 + cumRegenPos i m (regenShift i x) := by
  simp only [cumRegenPos, Finset.sum_range_succ', Function.iterate_zero, id_eq,
    Function.iterate_succ_apply]
  omega

private theorem exists_cumRegenPos_eq_of_hitLevel_backtrack_top {d : ℕ} {i : Fin d} :
    ∀ (t : ℕ) {x : ℕ → Site d} (_ : IsNearestNeighborPath x) {l : ℕ} (_ : 1 ≤ l),
      hitLevel i (l : ℤ) x = (t : ℕ∞) → backtrackTime i (pathDelta t x) = ⊤ →
      ∃ m : ℕ, cumRegenPos i m x = l := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro x hnn l hl hhit hbt
    have hx0i : x 0 i = 0 := by rw [((isNearestNeighborPath_iff _).mp hnn).1]; rfl
    obtain ⟨s, hs1, hst, hs_reg⟩ :=
      exists_firstRegenTime_le_of_hitLevel_backtrack_top hnn (by exact_mod_cast hl) hhit hbt
    obtain ⟨hge_l, hlt_l⟩ := (hitLevel_eq_coe_iff i (l : ℤ) x t).mp hhit
    have ht1 : 1 ≤ t := by omega
    have hxt_eq : x t i = (l : ℤ) := by
      have hp := hlt_l (t - 1) (by omega)
      have hst1 := abs_sub_coord_le_one_of_isNearestNeighborPath hnn (t - 1) i
      rw [show t - 1 + 1 = t by omega, abs_le] at hst1; omega
    obtain ⟨k₀, hk₀, -⟩ := (firstRegenTime_eq_coe_iff i x s).mp hs_reg
    have hxs_ge : 1 ≤ x s i := by
      have := ((regenStage_props i le_rfl k₀).2 s x hk₀).2.1; omega
    have hobs_snd : (regenObs i x).2 = (x s i).toNat := by simp [regenObs, hs_reg, hx0i]
    have hsh : regenShift i x = pathDelta s x := by simp [regenShift, hs_reg]
    rcases eq_or_lt_of_le hst with rfl | hslt
    · refine ⟨1, ?_⟩
      rw [cumRegenPos_succ_eq, hobs_snd, hxt_eq]; simp [cumRegenPos]
    · have hxs_lt : x s i < (l : ℤ) := hlt_l s hslt
      let l' : ℕ := l - (x s i).toNat
      have hl'1 : 1 ≤ l' := by dsimp [l']; omega
      have hl'_cast : (l' : ℤ) = (l : ℤ) - x s i := by dsimp [l']; omega
      have hhit' : hitLevel i (l' : ℤ) (pathDelta s x) = ((t - s : ℕ) : ℕ∞) := by
        rw [hitLevel_eq_coe_iff, hl'_cast]
        refine ⟨?_, fun j hj ↦ ?_⟩
        · simp only [pathDelta_apply, Pi.sub_apply, show s + (t - s) = t by omega, hxt_eq]; rfl
        · simp only [pathDelta_apply, Pi.sub_apply]
          have := hlt_l (s + j) (by omega); omega
      have hbt' : backtrackTime i (pathDelta (t - s) (pathDelta s x)) = ⊤ := by
        rwa [pathDelta_pathDelta, show s + (t - s) = t by omega]
      obtain ⟨m, hm⟩ :=
        ih (t - s) (by omega) (isNearestNeighborPath_pathDelta hnn s) hl'1 hhit' hbt'
      refine ⟨m + 1, ?_⟩
      rw [cumRegenPos_succ_eq, hobs_snd, hsh, hm]
      dsimp [l']; omega

private def AllRegen {d : ℕ} (i : Fin d) (x : ℕ → Site d) : Prop :=
  IsNearestNeighborPath x ∧ ∀ k : ℕ, firstRegenTime i ((regenShift i)^[k] x) ≠ ⊤

private theorem allRegen_props {d : ℕ} {i : Fin d} {x : ℕ → Site d} (hx : AllRegen i x) :
    (∀ m : ℕ, (regenShift i)^[m] x = pathDelta (cumRegenTime i m x) x) ∧
    (∀ m : ℕ, x (cumRegenTime i m x) i = (cumRegenPos i m x : ℤ)) ∧
    (∀ m : ℕ, cumRegenTime i m x < cumRegenTime i (m + 1) x) ∧
    (∀ m : ℕ, cumRegenPos i m x < cumRegenPos i (m + 1) x) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, cumRegenTime i m x ≤ n → (cumRegenPos i m x : ℤ) ≤ x n i) ∧
    (∀ m n : ℕ, cumRegenTime i m x ≤ n → n < cumRegenTime i (m + 1) x →
      x n i < (cumRegenPos i (m + 1) x : ℤ)) := by
  have hx0 : x 0 = 0 := ((isNearestNeighborPath_iff _).mp hx.1).1
  have htime_succ (m : ℕ) : cumRegenTime i (m + 1) x =
      cumRegenTime i m x + (regenObs i ((regenShift i)^[m] x)).1 := Finset.sum_range_succ _ m
  have hpos_succ (m : ℕ) : cumRegenPos i (m + 1) x =
      cumRegenPos i m x + (regenObs i ((regenShift i)^[m] x)).2 := Finset.sum_range_succ _ m
  have hshift_eq : ∀ m : ℕ, (regenShift i)^[m] x = pathDelta (cumRegenTime i m x) x := by
    intro m; induction m with
    | zero => ext n; simp [cumRegenTime, hx0]
    | succ m ih =>
      rw [Function.iterate_succ_apply', htime_succ m, ih]
      set y := pathDelta (cumRegenTime i m x) x
      have hfin : firstRegenTime i y ≠ ⊤ := by rw [← ih]; exact hx.2 m
      set t := (firstRegenTime i y).toNat
      have ht : firstRegenTime i y = (t : ℕ∞) := (ENat.natCast_toNat hfin).symm
      have hobs1 : (regenObs i y).1 = t := by simp [regenObs, ht]
      have hsh1 : regenShift i y = pathDelta t y := by simp [regenShift, ht]
      rw [hobs1, hsh1, pathDelta_pathDelta]
  have hstep_info (k : ℕ) :
      let y := pathDelta (cumRegenTime i k x) x
      let t := (regenObs i y).1
      1 ≤ t ∧ firstRegenTime i y = (t : ℕ∞) ∧ 1 ≤ y t i ∧
        (regenObs i y).2 = (y t i).toNat ∧ backtrackTime i (pathDelta t y) = ⊤ ∧
        ∀ j < t, y j i < y t i := by
    dsimp only
    set y := pathDelta (cumRegenTime i k x) x
    have hfin : firstRegenTime i y ≠ ⊤ := by dsimp [y]; rw [← hshift_eq k]; exact hx.2 k
    set t := (firstRegenTime i y).toNat
    have ht : firstRegenTime i y = (t : ℕ∞) := (ENat.natCast_toNat hfin).symm
    have hobs1 : (regenObs i y).1 = t := by simp [regenObs, ht]
    obtain ⟨j, hj, hbt⟩ := (firstRegenTime_eq_coe_iff i y t).mp ht
    obtain ⟨ht1, hlow, hrec⟩ := (regenStage_props i le_rfl j).2 t y hj
    have hy0 : y 0 i = 0 := by simp [y]
    have hyt_pos : 1 ≤ y t i := by omega
    have hobs2 : (regenObs i y).2 = (y t i).toNat := by simp [regenObs, ht, hy0]
    rw [hobs1]; exact ⟨ht1, ht, hyt_pos, hobs2, hbt, hrec⟩
  have hpos_eq : ∀ m : ℕ, x (cumRegenTime i m x) i = (cumRegenPos i m x : ℤ) := by
    intro m; induction m with
    | zero => simp [cumRegenTime, cumRegenPos, hx0]
    | succ m ih =>
      obtain ⟨_, _, hyt_pos, hobs2, _, _⟩ := hstep_info m
      rw [htime_succ m, hpos_succ m, hshift_eq m, Nat.cast_add, ← ih, hobs2,
        Int.toNat_of_nonneg (by omega)]
      simp only [pathDelta_apply, Pi.sub_apply]; ring
  refine ⟨hshift_eq, hpos_eq, ?_, ?_, ?_, ?_⟩
  · intro m
    obtain ⟨ht1, _, _, _, _, _⟩ := hstep_info m
    rw [htime_succ m, hshift_eq m]; omega
  · intro m
    obtain ⟨_, _, hyt_pos, hobs2, _, _⟩ := hstep_info m
    rw [hpos_succ m, hshift_eq m, hobs2]; omega
  · intro m hm n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hk_eq : 1 + k = k + 1 := Nat.add_comm 1 k
    rw [hk_eq] at hn ⊢
    obtain ⟨_, _, _, _, hbt, _⟩ := hstep_info k
    have htau : cumRegenTime i (k + 1) x =
        cumRegenTime i k x + (regenObs i (pathDelta (cumRegenTime i k x) x)).1 := by
      rw [htime_succ k, hshift_eq k]
    have hbt' : backtrackTime i (pathDelta (cumRegenTime i (k + 1) x) x) = ⊤ := by
      rwa [htau, ← pathDelta_pathDelta]
    have hge := (backtrackTime_eq_top_iff i (pathDelta (cumRegenTime i (k + 1) x) x)).mp hbt'
      (n - cumRegenTime i (k + 1) x)
    simp only [pathDelta_apply, Pi.sub_apply, Nat.add_zero, sub_self,
      show cumRegenTime i (k + 1) x + (n - cumRegenTime i (k + 1) x) = n by omega,
      hpos_eq (k + 1)] at hge
    omega
  · intro m n hmn hnlt
    obtain ⟨_, _, _, _, _, hrec⟩ := hstep_info m
    have htau : cumRegenTime i (m + 1) x =
        cumRegenTime i m x + (regenObs i (pathDelta (cumRegenTime i m x) x)).1 := by
      rw [htime_succ m, hshift_eq m]
    have hlt := hrec (n - cumRegenTime i m x) (by omega)
    simp only [pathDelta_apply, Pi.sub_apply,
      show cumRegenTime i m x + (n - cumRegenTime i m x) = n by omega,
      ← htau, hpos_eq (m + 1)] at hlt
    omega

/-! ### 3. Deterministic Renewal Asymptotics, Kac Integrability, and Directional SLLN -/

private theorem tendsto_density_zero_of_tendsto_div_atTop {pos : ℕ → ℕ}
    [DecidablePred fun l ↦ ∃ m : ℕ, pos m = l]
    (h0 : pos 0 = 0) (hmono : ∀ m : ℕ, m ≤ pos m)
    (htend : Tendsto (fun m : ℕ ↦ (pos m : ℝ) / (m : ℝ)) atTop atTop) :
    Tendsto (fun N : ℕ ↦
      (((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, pos m = l)).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Filter.tendsto_atTop_atTop.mp htend (2 / ε)
  refine ⟨max 1 (Nat.ceil ((2 * (M₀ + 1 : ℝ)) / ε) + 1), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hcard_le : ((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, pos m = l)).card ≤
      ((Finset.Icc 1 N).filter (fun m ↦ pos m ≤ N)).card := by
    calc ((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, pos m = l)).card
        ≤ (((Finset.Icc 1 N).filter (fun m ↦ pos m ≤ N)).image pos).card := by
          refine Finset.card_le_card fun l hl ↦ ?_
          obtain ⟨hl_mem, m, rfl⟩ := Finset.mem_filter.mp hl
          obtain ⟨hl1, hlN⟩ := Finset.mem_Icc.mp hl_mem
          have hm1 : 1 ≤ m := by by_contra! hm0; interval_cases m; omega
          exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hm1, le_trans (hmono m) hlN⟩, hlN⟩, rfl⟩
      _ ≤ _ := Finset.card_image_le
  let K : ℕ := Nat.floor ((ε / 2) * (N : ℝ))
  have hsub_range : (Finset.Icc 1 N).filter (fun m ↦ pos m ≤ N) ⊆ Finset.range (M₀ + K + 1) := by
    intro m hm
    obtain ⟨hm_icc, hpos_le⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_range]
    rcases lt_or_ge m M₀ with hlt | hge
    · omega
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm_icc).1; omega)
      have hdiv := hM₀ m hge
      rw [le_div_iff₀ hm_pos] at hdiv
      have hpos_R : (pos m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpos_le
      have hm_le : (m : ℝ) ≤ (ε / 2) * (N : ℝ) := by
        have h1 : (2 / ε) * (m : ℝ) ≤ (N : ℝ) := le_trans hdiv hpos_R
        have h2 : (m : ℝ) = (ε / 2) * ((2 / ε) * (m : ℝ)) := by field_simp
        rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hm_le_K : m ≤ K := Nat.le_floor hm_le
      omega
  have hcard_bound : (((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, pos m = l)).card : ℝ) ≤
      (M₀ + 1 : ℝ) + (ε / 2) * (N : ℝ) := by
    have h1 : ((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, pos m = l)).card ≤ M₀ + K + 1 :=
      le_trans hcard_le (le_trans (Finset.card_le_card hsub_range) (by simp))
    have h1R : (((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, pos m = l)).card : ℝ) ≤
        (M₀ : ℝ) + (K : ℝ) + 1 := by exact_mod_cast h1
    have hKR : (K : ℝ) ≤ (ε / 2) * (N : ℝ) := Nat.floor_le (by positivity)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le)]
  have hdiv_bound : (((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, pos m = l)).card : ℝ) / (N : ℝ) ≤
      (M₀ + 1 : ℝ) / (N : ℝ) + ε / 2 := by
    calc (((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, pos m = l)).card : ℝ) / (N : ℝ)
        ≤ ((M₀ + 1 : ℝ) + (ε / 2) * (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcard_bound hN_pos.le
      _ = (M₀ + 1 : ℝ) / (N : ℝ) + ε / 2 := by
          rw [add_div, mul_div_cancel_right₀ _ hN_pos.ne']
  have hN_gt : (2 * (M₀ + 1 : ℝ)) / ε < (N : ℝ) := by
    have hceil_lt : Nat.ceil ((2 * (M₀ + 1 : ℝ)) / ε) < N := by
      have := le_trans (le_max_right 1 _) hN; omega
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hceil_lt)
  have hterm_lt : (M₀ + 1 : ℝ) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hε).mp hN_gt
    linarith
  linarith

private theorem tendsto_sandwich_of_renewal {τ pos : ℕ → ℕ} {z : ℕ → ℤ} {μ_X : ℝ}
    (hτ0 : τ 0 = 0) (hτ_strict : ∀ m : ℕ, τ m < τ (m + 1))
    (hsand : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, τ m ≤ n → n < τ (m + 1) →
      (pos m : ℝ) ≤ (z n : ℝ) ∧ (z n : ℝ) ≤ (pos (m + 1) : ℝ))
    (hpos_lim : Tendsto (fun m : ℕ ↦ (pos m : ℝ) / (m : ℝ)) atTop (𝓝 μ_X)) :
    (∀ {μ_τ : ℝ}, 0 < μ_τ →
      Tendsto (fun m : ℕ ↦ (τ m : ℝ) / (m : ℝ)) atTop (𝓝 μ_τ) →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (z n : ℝ)) atTop (𝓝 (μ_X / μ_τ))) ∧
    (Tendsto (fun m : ℕ ↦ (τ m : ℝ) / (m : ℝ)) atTop atTop →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (z n : ℝ)) atTop (𝓝 0)) := by
  have hτ_ge : ∀ m : ℕ, m ≤ τ m := fun m ↦ by
    induction m with
    | zero => simp [hτ0]
    | succ m ih => have := hτ_strict m; omega
  let idx (n : ℕ) : ℕ :=
    ((Finset.range (n + 1)).filter (fun m ↦ τ m ≤ n)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hτ0]⟩⟩
  have hidx_mem (n : ℕ) : idx n ∈ (Finset.range (n + 1)).filter (fun m ↦ τ m ≤ n) :=
    Finset.max'_mem _ _
  have hidx_le (n : ℕ) : τ (idx n) ≤ n := (Finset.mem_filter.mp (hidx_mem n)).2
  have hidx_lt (n : ℕ) : n < τ (idx n + 1) := by
    by_contra! hle
    have hm1 : idx n + 1 ≤ n := le_trans (hτ_ge (idx n + 1)) hle
    have hmem : idx n + 1 ∈ (Finset.range (n + 1)).filter (fun m ↦ τ m ≤ n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show idx n + 1 < n + 1 by omega), hle⟩
    have hle_max : idx n + 1 ≤ idx n := Finset.le_max' _ _ hmem
    omega
  have hidx_tend : Tendsto idx atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨τ M, fun n hn ↦ ?_⟩
    have hM_le : M ≤ n := le_trans (hτ_ge M) hn
    exact Finset.le_max' _ _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show M < n + 1 by omega), hn⟩)
  have hscale : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    have hev : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) =ᶠ[atTop]
        fun m : ℕ ↦ 1 + (m : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_succ, add_div, div_self hm0, one_div]
    simpa only [add_zero] using
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr'
        hev.symm
  have hpos_succ : Tendsto (fun m : ℕ ↦ (pos (m + 1) : ℝ) / (m : ℝ)) atTop (𝓝 μ_X) := by
    have hev : (fun m : ℕ ↦ (pos (m + 1) : ℝ) / (m : ℝ)) =ᶠ[atTop]
        fun m : ℕ ↦ ((pos (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with m _
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    simpa only [mul_one] using
      ((hpos_lim.comp (tendsto_add_atTop_nat 1)).mul hscale).congr' hev.symm
  have hbounds : ∀ᶠ n in atTop,
      (pos (idx n) : ℝ) / (τ (idx n + 1) : ℝ) ≤ (n : ℝ)⁻¹ * (z n : ℝ) ∧
      (n : ℝ)⁻¹ * (z n : ℝ) ≤ (pos (idx n + 1) : ℝ) / (τ (idx n) : ℝ) := by
    filter_upwards [eventually_ge_atTop (τ 1)] with n hn
    have hidx1 : 1 ≤ idx n := by
      have h1_le : 1 ≤ n := le_trans (hτ_ge 1) hn
      exact Finset.le_max' _ _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show 1 < n + 1 by omega), hn⟩)
    have hτ_pos : (0 : ℝ) < τ (idx n) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hτ_ge (idx n)))
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hτ_pos (by exact_mod_cast hidx_le n)
    obtain ⟨hz1, hz2⟩ := hsand (idx n) hidx1 n (hidx_le n) (hidx_lt n)
    rw [inv_mul_eq_div]
    refine ⟨?_, ?_⟩
    · calc (pos (idx n) : ℝ) / (τ (idx n + 1) : ℝ)
          ≤ (pos (idx n) : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_pos
              (le_of_lt (by exact_mod_cast hidx_lt n))
        _ ≤ (z n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hz1 hn_pos.le
    · calc (z n : ℝ) / (n : ℝ)
          ≤ (pos (idx n + 1) : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hz2 hn_pos.le
        _ ≤ (pos (idx n + 1) : ℝ) / (τ (idx n) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hτ_pos (by exact_mod_cast hidx_le n)
  constructor
  · intro μ_τ hμ_τ hτ_lim
    have hτ_succ : Tendsto (fun m : ℕ ↦ (τ (m + 1) : ℝ) / (m : ℝ)) atTop (𝓝 μ_τ) := by
      have hev : (fun m : ℕ ↦ (τ (m + 1) : ℝ) / (m : ℝ)) =ᶠ[atTop]
          fun m : ℕ ↦ ((τ (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with m _
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      simpa only [mul_one] using
        ((hτ_lim.comp (tendsto_add_atTop_nat 1)).mul hscale).congr' hev.symm
    have hlow_m : Tendsto (fun m : ℕ ↦ (pos m : ℝ) / (τ (m + 1) : ℝ)) atTop (𝓝 (μ_X / μ_τ)) := by
      have hev : (fun m : ℕ ↦ (pos m : ℝ) / (τ (m + 1) : ℝ)) =ᶠ[atTop]
          fun m : ℕ ↦ ((pos m : ℝ) / (m : ℝ)) / ((τ (m + 1) : ℝ) / (m : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [div_div_div_cancel_right₀ hm0]
      exact (hpos_lim.div hτ_succ hμ_τ.ne').congr' hev.symm
    have hhigh_m : Tendsto (fun m : ℕ ↦ (pos (m + 1) : ℝ) / (τ m : ℝ)) atTop (𝓝 (μ_X / μ_τ)) := by
      have hev : (fun m : ℕ ↦ (pos (m + 1) : ℝ) / (τ m : ℝ)) =ᶠ[atTop]
          fun m : ℕ ↦ ((pos (m + 1) : ℝ) / (m : ℝ)) / ((τ m : ℝ) / (m : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [div_div_div_cancel_right₀ hm0]
      exact (hpos_succ.div hτ_lim hμ_τ.ne').congr' hev.symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow_m.comp hidx_tend)
      (hhigh_m.comp hidx_tend) (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  · intro hτ_top
    have hev : (fun m : ℕ ↦ (pos (m + 1) : ℝ) / (τ m : ℝ)) =ᶠ[atTop]
        fun m : ℕ ↦ ((pos (m + 1) : ℝ) / (m : ℝ)) * ((τ m : ℝ) / (m : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hτm0 : (τ m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hτ_ge m; omega)
      field_simp
    have hhigh_zero : Tendsto (fun m : ℕ ↦ (pos (m + 1) : ℝ) / (τ m : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (hpos_succ.mul (tendsto_inv_atTop_zero.comp hτ_top)).congr' hev.symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hhigh_zero.comp hidx_tend)
      (hbounds.mono fun _ h ↦ le_trans (by positivity) h.1)
      (hbounds.mono fun _ h ↦ h.2)

private theorem tendsto_add_one_avg_nhds {f : ℕ → ℝ} {a c : ℝ}
    (hlim : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, f k) / (m : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ ↦ (a + ∑ k ∈ Finset.range m, f k) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 c) := by
  have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun m : ℕ ↦ a * ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul a
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hev : (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) =ᶠ[atTop]
        fun m : ℕ ↦ 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 0] with m _
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp; ring
    simpa only [sub_zero] using (tendsto_const_nhds.sub hinv).congr' hev.symm
  have hsum : Tendsto (fun m : ℕ ↦ a * ((m + 1 : ℕ) : ℝ)⁻¹ +
      ((∑ k ∈ Finset.range m, f k) / (m : ℝ)) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)))
      atTop (𝓝 c) := by
    simpa only [zero_add, mul_one] using h1.add (hlim.mul hratio)
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private theorem tendsto_avg_from_succ_nhds {g : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun m : ℕ ↦ g (m + 1) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ ↦ g m / (m : ℝ)) atTop (𝓝 c) :=
  (tendsto_add_atTop_iff_nat 1).mp h

private theorem tendsto_add_one_avg_atTop {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hlim : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, f k) / (m : ℝ)) atTop atTop) :
    Tendsto (fun m : ℕ ↦ (a + ∑ k ∈ Finset.range m, f k) / ((m + 1 : ℕ) : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hlim (2 * max B 0)
  refine ⟨max M 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_ge : 2 * max B 0 * (m : ℝ) ≤ ∑ k ∈ Finset.range m, f k :=
    (le_div_iff₀ hm_pos).mp (hM m (le_trans (le_max_left M 1) hm))
  have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hle_2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
  rw [le_div_iff₀ hm1_pos]
  calc B * ((m + 1 : ℕ) : ℝ)
      ≤ max B 0 * ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left B 0) hm1_pos.le
    _ ≤ max B 0 * (2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_2m (le_max_right B 0)
    _ ≤ a + ∑ k ∈ Finset.range m, f k := by linarith

private def nonBacktrackLaw {d : ℕ} (i : Fin d) (ν : Measure (LocalEnv d)) :
    Measure (ℕ → Site d) :=
  let P := annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
  let Dtop : Set (ℕ → Site d) := {y | backtrackTime i y = ⊤}
  (P Dtop)⁻¹ • P.restrict Dtop

private def firstRegenLaw {d : ℕ} (i : Fin d) (ν : Measure (LocalEnv d)) :
    Measure (ℕ → Site d) :=
  let P := annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
  let Ffin : Set (ℕ → Site d) := {x | firstRegenTime i x ≠ ⊤}
  (P Ffin)⁻¹ • P.restrict Ffin

private theorem annealed_firstRegen_ne_top_eq_coordTransient {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (hA : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} ≠ 0) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) {x | firstRegenTime i x ≠ ⊤} =
      annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
        {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} := by
  let P := annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
  let Tr : Set (ℕ → Site d) := {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop}
  let Ffin : Set (ℕ → Site d) := {x | firstRegenTime i x ≠ ⊤}
  have h1 := annealed_firstRegen_ne_top_not_transient_eq_zero i ν hA
  have h2 := annealed_transient_firstRegenTime_eq_top_eq_zero i ν
  have hle1 : P Ffin ≤ P Tr := by
    calc P Ffin
        ≤ P (Tr ∪ {x | firstRegenTime i x ≠ ⊤ ∧ ¬ Tendsto (fun n ↦ x n i) atTop atTop}) :=
          measure_mono fun x hx ↦ by
            by_cases ht : Tendsto (fun n ↦ x n i) atTop atTop
            · exact Or.inl ht
            · exact Or.inr ⟨hx, ht⟩
      _ ≤ P Tr + 0 := by rw [← h1]; exact measure_union_le _ _
      _ = P Tr := add_zero _
  have hle2 : P Tr ≤ P Ffin := by
    calc P Tr
        ≤ P (Ffin ∪ {x | Tendsto (fun n ↦ x n i) atTop atTop ∧ firstRegenTime i x = ⊤}) :=
          measure_mono fun x hx ↦ by
            rcases eq_or_ne (firstRegenTime i x) ⊤ with ht | hnt
            · exact Or.inr ⟨hx, ht⟩
            · exact Or.inl hnt
      _ ≤ P Ffin + 0 := by rw [← h2]; exact measure_union_le _ _
      _ = P Ffin := add_zero _
  exact le_antisymm hle1 hle2

private theorem renewal_laws_of_transient {d : ℕ} (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (hA : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} ≠ 0) :
    let P := annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
    let P_inf := nonBacktrackLaw i ν
    let Pi_1 := firstRegenLaw i ν
    P {x | firstRegenTime i x ≠ ⊤} = P {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} ∧
      IsProbabilityMeasure P_inf ∧
      IsProbabilityMeasure Pi_1 ∧
      MeasurePreserving (regenShift i) Pi_1 P_inf ∧
      MeasurePreserving (regenShift i) P_inf P_inf ∧
      IndepFun (regenObs i) (regenShift i) P_inf ∧
      (∀ᵐ y ∂P_inf, firstRegenTime i y ≠ ⊤) ∧
      (∀ᵐ x ∂Pi_1, AllRegen i x) := by
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  let P := annealedPathLaw Q
  let Tr : Set (ℕ → Site d) := {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop}
  let Dtop : Set (ℕ → Site d) := {y | backtrackTime i y = ⊤}
  let Ffin : Set (ℕ → Site d) := {x | firstRegenTime i x ≠ ⊤}
  let P_inf := nonBacktrackLaw i ν
  let Pi_1 := firstRegenLaw i ν
  have hF_meas : MeasurableSet Ffin := measurableSet_firstRegenTime_ne_top i
  have hD : P Dtop ≠ 0 := fun h0 ↦
    hA (annealed_coordTransient_eq_zero_of_backtrack_eq_zero i ν h0)
  have hD_top : P Dtop ≠ ⊤ := measure_ne_top _ _
  have hF_eq_Tr : P Ffin = P Tr := annealed_firstRegen_ne_top_eq_coordTransient i ν hA
  have hF : P Ffin ≠ 0 := hF_eq_Tr.symm ▸ hA
  have hF_top : P Ffin ≠ ⊤ := measure_ne_top _ _
  have hprob_inf : IsProbabilityMeasure P_inf := ⟨by
    change (P Dtop)⁻¹ * (P.restrict Dtop) Set.univ = 1
    rw [Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hD hD_top⟩
  have hprob_pi1 : IsProbabilityMeasure Pi_1 := ⟨by
    change (P Ffin)⁻¹ * (P.restrict Ffin) Set.univ = 1
    rw [Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hF hF_top⟩
  have hmp_Pi1 : MeasurePreserving (regenShift i) Pi_1 P_inf := by
    refine ⟨measurable_regenShift i, Measure.ext fun C hC ↦ ?_⟩
    rw [Measure.map_apply (measurable_regenShift i) hC]
    simp only [Pi_1, firstRegenLaw, P_inf, nonBacktrackLaw, smul_apply, smul_eq_mul,
      Measure.restrict_apply hC, Measure.restrict_apply ((measurable_regenShift i) hC)]
    have hmul : P {x | firstRegenTime i x ≠ ⊤ ∧ (false = true → backtrackTime i x = ⊤) ∧
          regenObs i x ∈ Set.univ ∧ regenShift i x ∈ C} * P Dtop =
        P {x | firstRegenTime i x ≠ ⊤ ∧ (false = true → backtrackTime i x = ⊤) ∧
          regenObs i x ∈ Set.univ} * P (C ∩ Dtop) :=
      annealed_firstRegen_mul_eq i ν Set.univ hC false
    have hlhs : {x : ℕ → Site d | firstRegenTime i x ≠ ⊤ ∧ (false = true → backtrackTime i x = ⊤) ∧
        regenObs i x ∈ Set.univ ∧ regenShift i x ∈ C} = regenShift i ⁻¹' C ∩ Ffin := by
      ext x; simp [Ffin]; tauto
    have hrhs : {x : ℕ → Site d | firstRegenTime i x ≠ ⊤ ∧ (false = true → backtrackTime i x = ⊤) ∧
        regenObs i x ∈ Set.univ} = Ffin := by ext x; simp [Ffin]
    rw [hlhs, hrhs] at hmul
    change (P Ffin)⁻¹ * P (regenShift i ⁻¹' C ∩ Ffin) = (P Dtop)⁻¹ * P (C ∩ Dtop)
    calc (P Ffin)⁻¹ * P (regenShift i ⁻¹' C ∩ Ffin)
        = (P Ffin)⁻¹ * (P (regenShift i ⁻¹' C ∩ Ffin) * (P Dtop * (P Dtop)⁻¹)) := by
          rw [ENNReal.mul_inv_cancel hD hD_top, mul_one]
      _ = (P Ffin)⁻¹ * ((P (regenShift i ⁻¹' C ∩ Ffin) * P Dtop) * (P Dtop)⁻¹) := by ac_rfl
      _ = ((P Ffin)⁻¹ * P Ffin) * ((P Dtop)⁻¹ * P (C ∩ Dtop)) := by rw [hmul]; ac_rfl
      _ = (P Dtop)⁻¹ * P (C ∩ Dtop) := by rw [ENNReal.inv_mul_cancel hF hF_top, one_mul]
  have hPinf_prod (B : Set (ℕ × ℕ)) {C : Set (ℕ → Site d)} (hC : MeasurableSet C) :
      P_inf (regenObs i ⁻¹' B ∩ regenShift i ⁻¹' C) = P_inf (regenObs i ⁻¹' B) * P_inf C := by
    have hB_meas : MeasurableSet B := (Set.to_countable B).measurableSet
    simp only [P_inf, nonBacktrackLaw, smul_apply, smul_eq_mul,
      Measure.restrict_apply (((measurable_regenObs i) hB_meas).inter
        ((measurable_regenShift i) hC)),
      Measure.restrict_apply ((measurable_regenObs i) hB_meas),
      Measure.restrict_apply hC]
    have hnull := annealed_backtrack_top_firstRegen_top_eq_zero i ν hA
    have htrim (S : Set (ℕ → Site d)) :
        P (S ∩ Dtop) = P ({x | firstRegenTime i x ≠ ⊤ ∧ backtrackTime i x = ⊤} ∩ S) := by
      refine le_antisymm ?_ (measure_mono fun x hx ↦ ⟨hx.2, hx.1.2⟩)
      calc P (S ∩ Dtop)
          ≤ P (({x | firstRegenTime i x ≠ ⊤ ∧ backtrackTime i x = ⊤} ∩ S) ∪
              {x | backtrackTime i x = ⊤ ∧ firstRegenTime i x = ⊤}) :=
            measure_mono fun x ⟨hxS, hxD⟩ ↦ by
              rcases eq_or_ne (firstRegenTime i x) ⊤ with ht | hnt
              · exact Or.inr ⟨hxD, ht⟩
              · exact Or.inl ⟨⟨hnt, hxD⟩, hxS⟩
        _ ≤ P ({x | firstRegenTime i x ≠ ⊤ ∧ backtrackTime i x = ⊤} ∩ S) + 0 := by
            rw [← hnull]; exact measure_union_le _ _
        _ = _ := add_zero _
    have hmul : P {x | firstRegenTime i x ≠ ⊤ ∧ (true = true → backtrackTime i x = ⊤) ∧
          regenObs i x ∈ B ∧ regenShift i x ∈ C} * P Dtop =
        P {x | firstRegenTime i x ≠ ⊤ ∧ (true = true → backtrackTime i x = ⊤) ∧
          regenObs i x ∈ B} * P (C ∩ Dtop) :=
      annealed_firstRegen_mul_eq i ν B hC true
    have hlhs : {x : ℕ → Site d | firstRegenTime i x ≠ ⊤ ∧ (true = true → backtrackTime i x = ⊤) ∧
        regenObs i x ∈ B ∧ regenShift i x ∈ C} =
        {x | firstRegenTime i x ≠ ⊤ ∧ backtrackTime i x = ⊤} ∩
          (regenObs i ⁻¹' B ∩ regenShift i ⁻¹' C) := by ext x; simp; tauto
    have hrhs : {x : ℕ → Site d | firstRegenTime i x ≠ ⊤ ∧ (true = true → backtrackTime i x = ⊤) ∧
        regenObs i x ∈ B} =
        {x | firstRegenTime i x ≠ ⊤ ∧ backtrackTime i x = ⊤} ∩ regenObs i ⁻¹' B := by
      ext x; simp; tauto
    rw [hlhs, hrhs, ← htrim, ← htrim] at hmul
    change (P Dtop)⁻¹ * P ((regenObs i ⁻¹' B ∩ regenShift i ⁻¹' C) ∩ Dtop) =
      ((P Dtop)⁻¹ * P (regenObs i ⁻¹' B ∩ Dtop)) * ((P Dtop)⁻¹ * P (C ∩ Dtop))
    calc (P Dtop)⁻¹ * P ((regenObs i ⁻¹' B ∩ regenShift i ⁻¹' C) ∩ Dtop)
        = (P Dtop)⁻¹ * ((P ((regenObs i ⁻¹' B ∩ regenShift i ⁻¹' C) ∩ Dtop) * P Dtop) *
            (P Dtop)⁻¹) := by
          rw [mul_assoc (P (_ ∩ Dtop)), ENNReal.mul_inv_cancel hD hD_top, mul_one]
      _ = ((P Dtop)⁻¹ * P (regenObs i ⁻¹' B ∩ Dtop)) * ((P Dtop)⁻¹ * P (C ∩ Dtop)) := by
          rw [hmul]; ac_rfl
  have hmp_Pinf : MeasurePreserving (regenShift i) P_inf P_inf := by
    refine ⟨measurable_regenShift i, Measure.ext fun C hC ↦ ?_⟩
    rw [Measure.map_apply (measurable_regenShift i) hC]
    have h := hPinf_prod Set.univ hC
    simpa [hprob_inf.measure_univ] using h
  have hind_Pinf : IndepFun (regenObs i) (regenShift i) P_inf := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro B C _ hC
    rw [hPinf_prod B hC, ← hmp_Pinf.measure_preimage hC.nullMeasurableSet]
  have hae_Pinf_fin : ∀ᵐ y ∂P_inf, firstRegenTime i y ≠ ⊤ := by
    rw [ae_iff]
    change (P Dtop)⁻¹ * (P.restrict Dtop) Ffinᶜ = 0
    rw [Measure.restrict_apply hF_meas.compl]
    have heq : Ffinᶜ ∩ Dtop = {x | backtrackTime i x = ⊤ ∧ firstRegenTime i x = ⊤} := by
      ext x; simp [Ffin, Dtop]; tauto
    rw [heq, annealed_backtrack_top_firstRegen_top_eq_zero i ν hA, mul_zero]
  have hae_AllRegen : ∀ᵐ x ∂Pi_1, AllRegen i x := by
    have hnn : ∀ᵐ x ∂Pi_1, IsNearestNeighborPath x := by
      rw [ae_iff]
      change (P Ffin)⁻¹ * (P.restrict Ffin) {x | IsNearestNeighborPath x}ᶜ = 0
      rw [Measure.restrict_apply measurableSet_isNearestNeighborPath.compl]
      have h0 : P ({x | IsNearestNeighborPath x}ᶜ ∩ Ffin) = 0 :=
        measure_mono_null Set.inter_subset_left
          (ae_iff.mp (ae_isNearestNeighborPath_annealedPathLaw Q))
      rw [h0, mul_zero]
    have hk : ∀ k : ℕ, ∀ᵐ x ∂Pi_1, firstRegenTime i ((regenShift i)^[k] x) ≠ ⊤ := fun k ↦ by
      cases k with
      | zero =>
        rw [ae_iff]
        change (P Ffin)⁻¹ * (P.restrict Ffin) Ffinᶜ = 0
        rw [Measure.restrict_apply hF_meas.compl, Set.compl_inter_self, measure_empty, mul_zero]
      | succ m =>
        have hmp_m : MeasurePreserving ((regenShift i)^[m + 1]) Pi_1 P_inf := by
          have hfn : (regenShift i)^[m + 1] = (regenShift i)^[m] ∘ regenShift i :=
            funext fun x ↦ Function.iterate_succ_apply (regenShift i) m x
          rw [hfn]; exact (hmp_Pinf.iterate m).comp hmp_Pi1
        exact hmp_m.quasiMeasurePreserving.ae hae_Pinf_fin
    filter_upwards [hnn, ae_all_iff.mpr hk] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  exact ⟨hF_eq_Tr, hprob_inf, hprob_pi1, hmp_Pi1, hmp_Pinf, hind_Pinf, hae_Pinf_fin, hae_AllRegen⟩

private theorem nonBacktrack_le_firstRegenLaw_exists_cumRegenPos {d : ℕ} [NeZero d] (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (hA : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} ≠ 0) {l : ℕ} (hl : 1 ≤ l) :
    annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν) {y | backtrackTime i y = ⊤} ≤
      firstRegenLaw i ν {x | ∃ m : ℕ, cumRegenPos i m x = l} := by
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  let P := annealedPathLaw Q
  let Tr : Set (ℕ → Site d) := {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop}
  let Dtop : Set (ℕ → Site d) := {y | backtrackTime i y = ⊤}
  let Ffin : Set (ℕ → Site d) := {x | firstRegenTime i x ≠ ⊤}
  let E_hit : Set (ℕ → Site d) := {x | ∃ m : ℕ, cumRegenPos i m x = l}
  have hD_meas : MeasurableSet Dtop := measurableSet_backtrackTime_eq_top i
  have hF_eq_Tr : P Ffin = P Tr := annealed_firstRegen_ne_top_eq_coordTransient i ν hA
  have hF : P Ffin ≠ 0 := hF_eq_Tr.symm ▸ hA
  have hF_top : P Ffin ≠ ⊤ := measure_ne_top _ _
  have hE_hit_meas : MeasurableSet E_hit := by
    have heq : E_hit = ⋃ m : ℕ, cumRegenPos i m ⁻¹' {l} := by ext x; simp [E_hit]
    rw [heq]
    refine MeasurableSet.iUnion fun m ↦ ?_
    have hcm : Measurable (cumRegenPos i m) :=
      Finset.measurable_sum (Finset.range m) fun k _ ↦
        measurable_snd.comp ((measurable_regenObs i).comp ((measurable_regenShift i).iterate k))
    exact hcm (measurableSet_singleton l)
  let R_l : Set (ℕ → Site d) :=
    ⋃ t : ℕ, ({x | hitLevel i (l : ℤ) x = (t : ℕ∞)} ∩ pathDelta t ⁻¹' Dtop)
  have hRl_eq : P R_l = P {x | hitLevel i (l : ℤ) x ≠ ⊤} * P Dtop := by
    have hu : {x : ℕ → Site d | hitLevel i (l : ℤ) x ≠ ⊤} =
        ⋃ t : ℕ, {x | hitLevel i (l : ℤ) x = (t : ℕ∞)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ ⟨(hitLevel i (l : ℤ) x).toNat, (ENat.natCast_toNat h).symm⟩,
        fun ⟨t, ht⟩ ↦ ht ▸ ENat.natCast_ne_top t⟩
    rw [measure_iUnion (fun (t₁ t₂ : ℕ) h12 ↦ Set.disjoint_left.mpr fun _ (hx1 : _ = _ ∧ _)
        (hx2 : _ = _ ∧ _) ↦ h12 (ENat.natCast_inj.mp (hx1.1.symm.trans hx2.1)))
        (fun t ↦ (measurableSet_hitLevel_eq_coe i (l : ℤ) t).inter
          ((measurable_pathDelta t) hD_meas)),
      hu, measure_iUnion (fun (t₁ t₂ : ℕ) h12 ↦ Set.disjoint_left.mpr fun _ (hx1 : _ = _)
        (hx2 : _ = _) ↦ h12 (ENat.natCast_inj.mp (hx1.symm.trans hx2)))
        (measurableSet_hitLevel_eq_coe i (l : ℤ)),
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun t ↦ annealedPathLaw_prefix_inter_of_nonneg_local i ν t
      (fun _ _ hxy ↦ hitLevel_prefix_congr i (l : ℤ) t hxy)
      (fun x _ hx j hj ↦ lt_of_lt_of_le (((hitLevel_eq_coe_iff i (l : ℤ) x t).mp hx).2 j hj)
        ((hitLevel_eq_coe_iff i (l : ℤ) x t).mp hx).1)
      hD_meas (fun _ _ hω ↦ by
        simpa [Dtop] using quenchedPathLaw_inter_backtrackTime_eq_top_congr hω MeasurableSet.univ)
  have hTr_sub_hit : Tr ⊆ {x | hitLevel i (l : ℤ) x ≠ ⊤} := fun x hx ↦ by
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hx (l : ℤ)
    exact (hitLevel_ne_top_iff i (l : ℤ) x).mpr ⟨N, hN N le_rfl⟩
  have hRl_sub : R_l ∩ {x | IsNearestNeighborPath x} ⊆ E_hit ∩ Ffin := by
    rintro x ⟨hxR, hnn⟩
    obtain ⟨t, ht, hbt⟩ := Set.mem_iUnion.mp hxR
    obtain ⟨s, -, -, hs_reg⟩ :=
      exists_firstRegenTime_le_of_hitLevel_backtrack_top hnn (by exact_mod_cast hl) ht hbt
    exact ⟨exists_cumRegenPos_eq_of_hitLevel_backtrack_top t hnn hl ht hbt,
      show firstRegenTime i x ≠ ⊤ by rw [hs_reg]; exact ENat.natCast_ne_top s⟩
  have hRl_nn : P R_l = P (R_l ∩ {x | IsNearestNeighborPath x}) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hnn0 : P {x | ¬ IsNearestNeighborPath x} = 0 :=
      ae_iff.mp (ae_isNearestNeighborPath_annealedPathLaw Q)
    calc P R_l
        ≤ P ((R_l ∩ {x | IsNearestNeighborPath x}) ∪ {x | ¬ IsNearestNeighborPath x}) :=
          measure_mono fun x hx ↦ by
            by_cases h : IsNearestNeighborPath x
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr h
      _ ≤ P (R_l ∩ {x | IsNearestNeighborPath x}) + 0 := by
          rw [← hnn0]; exact measure_union_le _ _
      _ = _ := add_zero _
  change P Dtop ≤ (P Ffin)⁻¹ * (P.restrict Ffin) E_hit
  rw [Measure.restrict_apply hE_hit_meas]
  calc P Dtop
      = ((P Ffin)⁻¹ * P Ffin) * P Dtop := by
        rw [ENNReal.inv_mul_cancel hF hF_top, one_mul]
    _ = (P Ffin)⁻¹ * (P Tr * P Dtop) := by rw [hF_eq_Tr, mul_assoc]
    _ ≤ (P Ffin)⁻¹ * (P {x | hitLevel i (l : ℤ) x ≠ ⊤} * P Dtop) :=
        mul_le_mul_right (mul_le_mul_left (measure_mono hTr_sub_hit) _) _
    _ = (P Ffin)⁻¹ * P (R_l ∩ {x | IsNearestNeighborPath x}) := by rw [← hRl_nn, hRl_eq]
    _ ≤ (P Ffin)⁻¹ * P (E_hit ∩ Ffin) := mul_le_mul_right (measure_mono hRl_sub) _

private theorem integrable_regenObs_snd_of_transient {d : ℕ} [NeZero d] (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν]
    (hA : annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
      {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop} ≠ 0) :
    Integrable (fun y ↦ ((regenObs i y).2 : ℝ)) (nonBacktrackLaw i ν) := by
  obtain ⟨_, hprob_inf, hprob_pi1, hmp_Pi1, hmp_Pinf, hind_Pinf, -, hae_AllRegen⟩ :=
    renewal_laws_of_transient i ν hA
  obtain ⟨hident_obs, hindep_obs⟩ :=
    identDistrib_and_pairwise_indepFun_iterate hmp_Pinf (measurable_regenObs i) hind_Pinf
  let Q := Measure.infinitePi fun _ : Site d ↦ ν
  let P := annealedPathLaw Q
  let Dtop : Set (ℕ → Site d) := {y | backtrackTime i y = ⊤}
  let P_inf := nonBacktrackLaw i ν
  let Pi_1 := firstRegenLaw i ν
  have : IsProbabilityMeasure P_inf := hprob_inf
  have : IsProbabilityMeasure Pi_1 := hprob_pi1
  have hD : P Dtop ≠ 0 := fun h0 ↦
    hA (annealed_coordTransient_eq_zero_of_backtrack_eq_zero i ν h0)
  let φ_pos : ℕ × ℕ → ℝ := fun p ↦ (p.2 : ℝ)
  have hφ_pos_m : Measurable φ_pos := Measurable.of_discrete
  let X_pos (k : ℕ) : (ℕ → Site d) → ℝ := (φ_pos ∘ regenObs i) ∘ (regenShift i)^[k]
  have hX_pos_ind : Pairwise fun k₁ k₂ ↦ IndepFun (X_pos k₁) (X_pos k₂) P_inf :=
    fun _ _ hne ↦ (hindep_obs hne).comp hφ_pos_m hφ_pos_m
  have hX_pos_id : ∀ k : ℕ, IdentDistrib (X_pos k) (X_pos 0) P_inf P_inf :=
    fun k ↦ (hident_obs k).comp hφ_pos_m
  have hm0 : Measurable (X_pos 0) := hφ_pos_m.comp (measurable_regenObs i)
  refine ⟨hm0.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
  rw [lt_top_iff_ne_top]
  intro htop
  classical
  have hX_pos_neg : ∫⁻ y, ENNReal.ofReal (-X_pos 0 y) ∂P_inf ≠ ⊤ := by
    simp [X_pos, φ_pos, ENNReal.ofReal_of_nonpos]
  have hslln_top := TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top
    X_pos hX_pos_ind hX_pos_id hX_pos_neg htop
  have hae_Pi1_div_top :
      ∀ᵐ x ∂Pi_1, Tendsto (fun m : ℕ ↦ (cumRegenPos i m x : ℝ) / (m : ℝ)) atTop atTop := by
    filter_upwards [hmp_Pi1.quasiMeasurePreserving.ae hslln_top] with x hx
    have hsucc : Tendsto (fun m : ℕ ↦ (cumRegenPos i (m + 1) x : ℝ) / ((m + 1 : ℕ) : ℝ))
        atTop atTop := by
      have h1 := tendsto_add_one_avg_atTop (a := ((regenObs i x).2 : ℝ)) (Nat.cast_nonneg _) hx
      exact h1.congr fun m ↦ by rw [cumRegenPos_succ_eq]; push_cast [cumRegenPos]; rfl
    exact (tendsto_add_atTop_iff_nat 1).mp hsucc
  let E_hit (l : ℕ) : Set (ℕ → Site d) := {x | ∃ m : ℕ, cumRegenPos i m x = l}
  have hE_hit_meas (l : ℕ) : MeasurableSet (E_hit l) := by
    have heq : E_hit l = ⋃ m : ℕ, cumRegenPos i m ⁻¹' {l} := by ext x; simp [E_hit]
    rw [heq]
    refine MeasurableSet.iUnion fun m ↦ ?_
    have hcm : Measurable (cumRegenPos i m) :=
      Finset.measurable_sum (Finset.range m) fun k _ ↦
        measurable_snd.comp ((measurable_regenObs i).comp ((measurable_regenShift i).iterate k))
    exact hcm (measurableSet_singleton l)
  let g (N : ℕ) (x : ℕ → Site d) : ℝ≥0∞ :=
    ENNReal.ofReal
      ((((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, cumRegenPos i m x = l)).card : ℝ) / (N : ℝ))
  have hg_meas (N : ℕ) : Measurable (g N) := by
    have hcard_eq : ∀ x : ℕ → Site d,
        (((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, cumRegenPos i m x = l)).card : ℝ) =
        ∑ l ∈ Finset.Icc 1 N, (E_hit l).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : ∃ m : ℕ, cumRegenPos i m x = l <;> simp [E_hit, hl]
    dsimp only [g]; simp_rw [hcard_eq]
    exact ENNReal.measurable_ofReal.comp
      ((Finset.measurable_sum (Finset.Icc 1 N) fun l _ ↦
        measurable_const.indicator (hE_hit_meas l)).div_const (N : ℝ))
  have hg_le_one (N : ℕ) : g N ≤ᵐ[Pi_1] fun _ ↦ (1 : ℝ≥0∞) := by
    refine ae_of_all _ fun x ↦ ?_
    dsimp only [g]
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · have hle : ((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, cumRegenPos i m x = l)).card ≤ N :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hdiv_le :
          (((Finset.Icc 1 N).filter (fun l ↦ ∃ m : ℕ, cumRegenPos i m x = l)).card : ℝ) /
            (N : ℝ) ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast hle)
      simpa using ENNReal.ofReal_le_ofReal hdiv_le
  have hg_ae_zero : ∀ᵐ x ∂Pi_1, Tendsto (fun N : ℕ ↦ g N x) atTop (𝓝 0) := by
    filter_upwards [hae_AllRegen, hae_Pi1_div_top] with x hx_all hx_div
    have hstrict := (allRegen_props hx_all).2.2.2.1
    have hmono : ∀ m : ℕ, m ≤ cumRegenPos i m x := fun m ↦ by
      induction m with
      | zero => simp [cumRegenPos]
      | succ m ih => have := hstrict m; omega
    have ht0 := tendsto_density_zero_of_tendsto_div_atTop (by simp [cumRegenPos]) hmono hx_div
    simpa only [g, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ht0
  have hlint_zero := tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
    hg_meas hg_le_one (by simp) hg_ae_zero
  rw [lintegral_zero] at hlint_zero
  have hlint_ge (N : ℕ) (hN : 1 ≤ N) : P Dtop ≤ ∫⁻ x, g N x ∂Pi_1 := by
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    have hg_eq_sum : ∀ x : ℕ → Site d,
        g N x = (N : ℝ≥0∞)⁻¹ *
          ∑ l ∈ Finset.Icc 1 N, (E_hit l).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
      dsimp only [g]
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (by omega)), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : ∃ m : ℕ, cumRegenPos i m x = l <;> simp [E_hit, hl]
    simp_rw [hg_eq_sum]
    have hsum_meas : Measurable fun x : ℕ → Site d ↦
        ∑ l ∈ Finset.Icc 1 N, (E_hit l).indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
      Finset.measurable_sum (Finset.Icc 1 N) fun l _ ↦
        measurable_const.indicator (hE_hit_meas l)
    rw [lintegral_const_mul _ hsum_meas]
    have hsum_lint : ∀ s : Finset ℕ, ∫⁻ x, ∑ l ∈ s,
        (E_hit l).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂Pi_1 =
        ∑ l ∈ s, Pi_1 (E_hit l) := fun s ↦ by
      refine Finset.cons_induction_on s (by simp) fun l s _ ih ↦ ?_
      simp_rw [Finset.sum_cons]
      rw [lintegral_add_left (measurable_const.indicator (hE_hit_meas l)),
        lintegral_indicator_const (hE_hit_meas l) 1, one_mul, ih]
    rw [hsum_lint (Finset.Icc 1 N)]
    calc P Dtop
        = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * P Dtop) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hN_top, one_mul]
      _ = (N : ℝ≥0∞)⁻¹ * ∑ _l ∈ Finset.Icc 1 N, P Dtop := by
          simp [Nat.card_Icc, show N + 1 - 1 = N by omega]
      _ ≤ (N : ℝ≥0∞)⁻¹ * ∑ l ∈ Finset.Icc 1 N, Pi_1 (E_hit l) :=
          mul_le_mul_right (Finset.sum_le_sum fun l hl ↦
            nonBacktrack_le_firstRegenLaw_exists_cumRegenPos i ν hA (Finset.mem_Icc.mp hl).1) _
  have hle_zero : P Dtop ≤ 0 :=
    ge_of_tendsto hlint_zero (eventually_ge_atTop 1 |>.mono hlint_ge)
  exact hD (le_antisymm hle_zero zero_le)

/-- **Sznitman–Zerner Directional Transience Strong Law**: for every coordinate `i : Fin d` and
every single-site probability measure `ν` on `LocalEnv d`, there exists a deterministic nonnegative
speed `v ≥ 0` such that under `annealedPathLaw (Measure.infinitePi fun _ ↦ ν)`, almost every
trajectory satisfying `x n i → +∞` has asymptotic coordinate velocity `(x n i) / n → v`. -/
theorem exists_velocity_on_coordTransient {d : ℕ} [NeZero d] (i : Fin d)
    (ν : Measure (LocalEnv d)) [IsProbabilityMeasure ν] :
    ∃ v : ℝ, 0 ≤ v ∧
      ∀ᵐ x ∂annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν),
        Tendsto (fun n : ℕ ↦ x n i) atTop atTop →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 v) := by
  let P := annealedPathLaw (Measure.infinitePi fun _ : Site d ↦ ν)
  let Tr : Set (ℕ → Site d) := {x | Tendsto (fun n : ℕ ↦ x n i) atTop atTop}
  by_cases hA : P Tr = 0
  · refine ⟨0, le_rfl, ?_⟩
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hA
    push Not at hx; exact hx.1
  · obtain ⟨_, hprob_inf, hprob_pi1, hmp_Pi1, hmp_Pinf, hind_Pinf, hae_Pinf_fin, hae_AllRegen⟩ :=
      renewal_laws_of_transient i ν hA
    obtain ⟨hident_obs, hindep_obs⟩ :=
      identDistrib_and_pairwise_indepFun_iterate hmp_Pinf (measurable_regenObs i) hind_Pinf
    let P_inf := nonBacktrackLaw i ν
    let Pi_1 := firstRegenLaw i ν
    have : IsProbabilityMeasure P_inf := hprob_inf
    have : IsProbabilityMeasure Pi_1 := hprob_pi1
    let Ffin : Set (ℕ → Site d) := {x | firstRegenTime i x ≠ ⊤}
    have hF_top : P Ffin ≠ ⊤ := measure_ne_top _ _
    let φ_pos : ℕ × ℕ → ℝ := fun p ↦ (p.2 : ℝ)
    let φ_time : ℕ × ℕ → ℝ := fun p ↦ (p.1 : ℝ)
    have hφ_pos_m : Measurable φ_pos := Measurable.of_discrete
    have hφ_time_m : Measurable φ_time := Measurable.of_discrete
    let X_pos (k : ℕ) : (ℕ → Site d) → ℝ := (φ_pos ∘ regenObs i) ∘ (regenShift i)^[k]
    let X_time (k : ℕ) : (ℕ → Site d) → ℝ := (φ_time ∘ regenObs i) ∘ (regenShift i)^[k]
    have hX_pos_ind : Pairwise fun k₁ k₂ ↦ IndepFun (X_pos k₁) (X_pos k₂) P_inf :=
      fun _ _ hne ↦ (hindep_obs hne).comp hφ_pos_m hφ_pos_m
    have hX_pos_id : ∀ k : ℕ, IdentDistrib (X_pos k) (X_pos 0) P_inf P_inf :=
      fun k ↦ (hident_obs k).comp hφ_pos_m
    have hX_time_ind : Pairwise fun k₁ k₂ ↦ IndepFun (X_time k₁) (X_time k₂) P_inf :=
      fun _ _ hne ↦ (hindep_obs hne).comp hφ_time_m hφ_time_m
    have hX_time_id : ∀ k : ℕ, IdentDistrib (X_time k) (X_time 0) P_inf P_inf :=
      fun k ↦ (hident_obs k).comp hφ_time_m
    have hInt_pos : Integrable (X_pos 0) P_inf := integrable_regenObs_snd_of_transient i ν hA
    set μ_X : ℝ := ∫ y, X_pos 0 y ∂P_inf
    have hμ_X_nonneg : 0 ≤ μ_X := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hslln_pos := ProbabilityTheory.strong_law_ae_real X_pos hInt_pos hX_pos_ind hX_pos_id
    have hae_Pi1_pos : ∀ᵐ x ∂Pi_1,
        Tendsto (fun m : ℕ ↦ (cumRegenPos i m x : ℝ) / (m : ℝ)) atTop (𝓝 μ_X) := by
      filter_upwards [hmp_Pi1.quasiMeasurePreserving.ae hslln_pos] with x hx
      refine tendsto_avg_from_succ_nhds ?_
      have h1 := tendsto_add_one_avg_nhds (a := ((regenObs i x).2 : ℝ)) hx
      exact h1.congr fun m ↦ by rw [cumRegenPos_succ_eq]; push_cast [cumRegenPos]; rfl
    have htransfer (v : ℝ)
        (hPi1 : ∀ᵐ x ∂Pi_1, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 v)) :
        ∀ᵐ x ∂P, Tendsto (fun n : ℕ ↦ x n i) atTop atTop →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 v) := by
      have hPi1_zero :
          Pi_1 {x | ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 v)} = 0 :=
        ae_iff.mp hPi1
      have hbad_meas : MeasurableSet
          {x : ℕ → Site d | ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 v)} := by
        have hfun : ∀ n : ℕ, Measurable fun x : ℕ → Site d ↦ (n : ℝ)⁻¹ * (x n i : ℝ) := fun n ↦
          ((Measurable.of_discrete (f := fun z : Site d ↦ (z i : ℝ))).comp
            (measurable_pi_apply n)).const_mul _
        exact (MeasureTheory.measurableSet_tendsto_fun hfun measurable_const).compl
      change (P Ffin)⁻¹ * (P.restrict Ffin)
        {x | ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (x n i : ℝ)) atTop (𝓝 v)} = 0 at hPi1_zero
      rw [Measure.restrict_apply hbad_meas, mul_eq_zero, ENNReal.inv_eq_zero] at hPi1_zero
      have hPi1_zero' := hPi1_zero.resolve_left hF_top
      have h2 := annealed_transient_firstRegenTime_eq_top_eq_zero i ν
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hPi1_zero' h2)
      push Not at hx
      rcases eq_or_ne (firstRegenTime i x) ⊤ with ht | hnt
      · exact Or.inr ⟨hx.1, ht⟩
      · exact Or.inl ⟨hx.2, hnt⟩
    by_cases hτ_top : ∫⁻ y, ENNReal.ofReal (X_time 0 y) ∂P_inf = ⊤
    · refine ⟨0, le_rfl, htransfer 0 ?_⟩
      have hX_time_neg : ∫⁻ y, ENNReal.ofReal (-X_time 0 y) ∂P_inf ≠ ⊤ := by
        simp [X_time, φ_time, ENNReal.ofReal_of_nonpos]
      have hslln_time_top := TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top
        X_time hX_time_ind hX_time_id hX_time_neg hτ_top
      filter_upwards [hae_AllRegen, hae_Pi1_pos,
        hmp_Pi1.quasiMeasurePreserving.ae hslln_time_top] with x hx_all hx_pos hx_time
      obtain ⟨_, _, hτ_st, _, hlow, hhigh⟩ := allRegen_props hx_all
      have hτ_div_top : Tendsto (fun m : ℕ ↦ (cumRegenTime i m x : ℝ) / (m : ℝ)) atTop atTop := by
        have h1 := tendsto_add_one_avg_atTop (a := ((regenObs i x).1 : ℝ)) (Nat.cast_nonneg _)
          hx_time
        have h2 : Tendsto (fun m : ℕ ↦ (cumRegenTime i (m + 1) x : ℝ) / ((m + 1 : ℕ) : ℝ))
            atTop atTop :=
          h1.congr fun m ↦ by
            dsimp only [X_time, φ_time, Function.comp_apply]
            simp only [cumRegenTime, Finset.sum_range_succ', Function.iterate_zero, id_eq,
              Function.iterate_succ_apply]
            push_cast; ring
        exact (tendsto_add_atTop_iff_nat 1).mp h2
      exact (tendsto_sandwich_of_renewal (by simp [cumRegenTime]) hτ_st
        (fun m hm n hmn hnlt ↦ ⟨by exact_mod_cast hlow m hm n hmn,
          by exact_mod_cast le_of_lt (hhigh m n hmn hnlt)⟩) hx_pos).2 hτ_div_top
    · have hInt_time : Integrable (X_time 0) P_inf :=
        ⟨(hφ_time_m.comp (measurable_regenObs i)).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)).mpr
            (lt_top_iff_ne_top.mpr hτ_top)⟩
      set μ_τ : ℝ := ∫ y, X_time 0 y ∂P_inf
      have hμ_τ_ge_one : 1 ≤ μ_τ := by
        have hae_one : (fun _ : ℕ → Site d ↦ (1 : ℝ)) ≤ᵐ[P_inf] X_time 0 := by
          filter_upwards [hae_Pinf_fin] with y hy
          set t := (firstRegenTime i y).toNat
          have ht : firstRegenTime i y = (t : ℕ∞) := (ENat.natCast_toNat hy).symm
          obtain ⟨k, hk, -⟩ := (firstRegenTime_eq_coe_iff i y t).mp ht
          have ht1 := ((regenStage_props i le_rfl k).2 t y hk).1
          have hobs1 : X_time 0 y = (t : ℝ) := by simp [X_time, φ_time, regenObs, ht]
          rw [hobs1]; exact_mod_cast ht1
        have hint1 : Integrable (fun _ : ℕ → Site d ↦ (1 : ℝ)) P_inf := integrable_const (1 : ℝ)
        have hmono := integral_mono_ae hint1 hInt_time hae_one
        rw [integral_const, probReal_univ (μ := P_inf), one_smul] at hmono
        exact hmono
      have hμ_τ_pos : 0 < μ_τ := lt_of_lt_of_le zero_lt_one hμ_τ_ge_one
      refine ⟨μ_X / μ_τ, div_nonneg hμ_X_nonneg hμ_τ_pos.le, htransfer (μ_X / μ_τ) ?_⟩
      have hslln_time := ProbabilityTheory.strong_law_ae_real X_time hInt_time hX_time_ind
        hX_time_id
      filter_upwards [hae_AllRegen, hae_Pi1_pos,
        hmp_Pi1.quasiMeasurePreserving.ae hslln_time] with x hx_all hx_pos hx_time
      obtain ⟨_, _, hτ_st, _, hlow, hhigh⟩ := allRegen_props hx_all
      have hτ_div : Tendsto (fun m : ℕ ↦ (cumRegenTime i m x : ℝ) / (m : ℝ)) atTop (𝓝 μ_τ) := by
        refine tendsto_avg_from_succ_nhds ?_
        have h1 := tendsto_add_one_avg_nhds (a := ((regenObs i x).1 : ℝ)) hx_time
        exact h1.congr fun m ↦ by
          dsimp only [X_time, φ_time, Function.comp_apply]
          simp only [cumRegenTime, Finset.sum_range_succ', Function.iterate_zero, id_eq,
            Function.iterate_succ_apply]
          push_cast; ring
      exact (tendsto_sandwich_of_renewal (by simp [cumRegenTime]) hτ_st
        (fun m hm n hmn hnlt ↦ ⟨by exact_mod_cast hlow m hm n hmn,
          by exact_mod_cast le_of_lt (hhigh m n hmn hnlt)⟩) hx_pos).1 hμ_τ_pos hτ_div

end ProbabilityTheory.RWRE

end

end
