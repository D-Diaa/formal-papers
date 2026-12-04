/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Geometry.Manifold.Riemannian.EDistComparison
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import TauCeti.Geometry.Manifold.Riemannian.ArcLength

/-!
# Riemannian Systoles, Closed Geodesics, and Deck Displacements

This file defines contractible and non-contractible loops, the Riemannian homotopy `1`-systole,
the closed-geodesic systole, the minimal universal-cover deck displacement, the scale-invariant
systolic ratio, and the Loewner surface predicate, all under standard Lean axioms.

## Main declarations

* `PaperLib.Riemannian.IsContractibleLoop`: a continuous loop on `[0, 1]` that is freely homotopic
  to a constant loop.
* `PaperLib.Riemannian.exists_lift_Icc_of_isCoveringMap`,
  `PaperLib.Riemannian.lift_eq_of_isContractibleLoop`,
  `PaperLib.Riemannian.isContractibleLoop_iff_lift_eq`: covering-lift characterization of
  contractible loops.
* `PaperLib.Riemannian.IsNonContractiblePiecewiseLoop`: non-contractible piecewise `C¹` loops on
  `[0, 1]`.
* `PaperLib.Riemannian.IsPiecewiseContMDiffOn.edist_le_pathELength`,
  `PaperLib.Riemannian.IsPiecewiseContMDiffOn.pathELength_comp_of_isLocalRiemannianIsometry`,
  `PaperLib.Riemannian.IsPiecewiseContMDiffOn.pathELength_lt_top`: length helpers for piecewise
  `C¹` paths.
* `PaperLib.Riemannian.riemannianSystole`, `PaperLib.Riemannian.riemannianSystoleReal`: the
  Riemannian homotopy `1`-systole in `ℝ≥0∞` and `ℝ`.
* `PaperLib.Riemannian.closedGeodesicSystole`: the minimal length among non-contractible
  `1`-periodic geodesics.
* `PaperLib.Riemannian.coveringDeckSystole`, `PaperLib.Riemannian.coveringDeckSystoleReal`: the
  infimal positive deck displacement of a covering map.
* `PaperLib.Riemannian.systolicRatio`, `PaperLib.Riemannian.IsLoewnerSurface`: the systolic ratio
  `sys(Σ)^2 / Area(Σ)` and the Loewner inequality predicate `≤ 2 / √3`.

## References

* M. G. Katz, *Systolic Geometry and Topology*, Mathematical Surveys and Monographs 137,
  American Mathematical Society, Providence, RI, 2007, doi:10.1090/surv/137.
* M. Berger, *A Panoramic View of Riemannian Geometry*, Springer-Verlag, Berlin, 2003,
  doi:10.1007/978-3-642-18245-7.
* M. Gromov, *Filling Riemannian manifolds*, J. Differential Geometry (1983),
  doi:10.4310/jdg/1214509283.
* P. M. Pu, *Some inequalities in certain nonorientable Riemannian manifolds*, Pacific J. Math.
  (1952), doi:10.2140/pjm.1952.2.55.
-/

public section

open Bundle Filter Function MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace PaperLib.Riemannian

universe u v

/-! ### Contractible and non-contractible loops -/

section ContractibleLoop

variable {M : Type u} [TopologicalSpace M]

/-- A curve `γ : ℝ → M` is a **contractible loop** on `[0, 1]` if it is continuous on `[0, 1]`,
satisfies `γ 0 = γ 1`, and admits a free homotopy on `[0, 1] × [0, 1]` from `γ` to a constant
loop, keeping the two endpoints `H (s, 0) = H (s, 1)` glued at every time `s ∈ [0, 1]`. -/
def IsContractibleLoop (γ : ℝ → M) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧
    ∃ (c : M) (H : ℝ × ℝ → M),
      ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) = γ t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H (1, t) = c) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = H (s, 1))

/-- Definitional characterization of `IsContractibleLoop`. -/
theorem isContractibleLoop_def (γ : ℝ → M) :
    IsContractibleLoop γ ↔
      ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧
        ∃ (c : M) (H : ℝ × ℝ → M),
          ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) = γ t) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, H (1, t) = c) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = H (s, 1)) :=
  Iff.rfl

/-- A contractible loop is continuous on `[0, 1]`. -/
theorem IsContractibleLoop.continuousOn {γ : ℝ → M} (h : IsContractibleLoop γ) :
    ContinuousOn γ (Set.Icc 0 1) :=
  h.1

/-- A contractible loop satisfies `γ 0 = γ 1`. -/
theorem IsContractibleLoop.loop_eq {γ : ℝ → M} (h : IsContractibleLoop γ) : γ 0 = γ 1 :=
  h.2.1

/-- Being a contractible loop on `[0, 1]` depends only on the values of `γ` on `[0, 1]`. -/
theorem IsContractibleLoop.congr {γ δ : ℝ → M} (h : IsContractibleLoop γ)
    (he : Set.EqOn δ γ (Set.Icc 0 1)) : IsContractibleLoop δ := by
  obtain ⟨hγ, hloop, c, H, hH, h0, h1, hs⟩ := h
  refine ⟨hγ.congr he, ?_, c, H, hH, fun t ht ↦ (h0 t ht).trans (he ht).symm, h1, hs⟩
  exact (he ⟨le_rfl, zero_le_one⟩).trans (hloop.trans (he ⟨zero_le_one, le_rfl⟩).symm)

/-- Constant loops are contractible. -/
@[simp]
theorem isContractibleLoop_const (x : M) : IsContractibleLoop (fun _ : ℝ ↦ x) :=
  ⟨continuousOn_const, rfl, x, fun _ ↦ x, continuousOn_const,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A loop whose restriction to `[0, 1]` is homotopic relative to endpoints to a constant path is
contractible. -/
theorem isContractibleLoop_of_path_homotopic {x₀ : M} {p : Path x₀ x₀}
    (hp : Path.Homotopic p (Path.refl x₀)) {γ : ℝ → M}
    (hγ : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), γ t = p ⟨t, ht⟩) :
    IsContractibleLoop γ := by
  obtain ⟨F⟩ := hp
  have hcont : ContinuousOn (fun t : ℝ ↦ p (Set.projIcc 0 1 zero_le_one t)) (Set.Icc 0 1) :=
    (p.continuous.comp continuous_projIcc).continuousOn
  have h0_mem : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
  have h1_mem : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
  refine ⟨hcont.congr fun t ht ↦ ?_, ?_,
    x₀, fun z ↦ F (Set.projIcc 0 1 zero_le_one z.1, Set.projIcc 0 1 zero_le_one z.2),
    ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun s _ ↦ ?_⟩
  · dsimp only
    rw [Set.projIcc_of_mem zero_le_one ht, hγ t ht]
  · rw [hγ 0 ⟨le_rfl, zero_le_one⟩, hγ 1 ⟨zero_le_one, le_rfl⟩]
    exact p.source.trans p.target.symm
  · exact (F.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd))).continuousOn
  · dsimp only
    rw [h0_mem, Set.projIcc_of_mem zero_le_one ht, F.apply_zero, hγ t ht]
    rfl
  · dsimp only
    rw [h1_mem, Set.projIcc_of_mem zero_le_one ht, F.apply_one]
    rfl
  · dsimp only
    rw [h0_mem, h1_mem, F.source, F.target]

/-- In a simply connected space, every continuous loop on `[0, 1]` is contractible. -/
theorem isContractibleLoop_of_simplyConnectedSpace [SimplyConnectedSpace M] {γ : ℝ → M}
    (hγ : ContinuousOn γ (Set.Icc 0 1)) (hloop : γ 0 = γ 1) : IsContractibleLoop γ := by
  let p : Path (γ 0) (γ 0) :=
    ⟨⟨fun t ↦ γ t, continuousOn_iff_continuous_domRestrict.mp hγ⟩, rfl, hloop.symm⟩
  exact isContractibleLoop_of_path_homotopic (SimplyConnectedSpace.paths_homotopic p (Path.refl _))
    fun _ _ ↦ rfl

private theorem IsContractibleLoop.comp_continuous {N : Type v} [TopologicalSpace N]
    {f : M → N} (hf : Continuous f) {γ : ℝ → M} (h : IsContractibleLoop γ) :
    IsContractibleLoop (f ∘ γ) := by
  obtain ⟨hγ, hloop, c, H, hH, h0, h1, hs⟩ := h
  exact ⟨hf.comp_continuousOn hγ, congrArg f hloop, f c, f ∘ H, hf.comp_continuousOn hH,
    fun t ht ↦ congrArg f (h0 t ht), fun t ht ↦ congrArg f (h1 t ht),
    fun s hs_mem ↦ congrArg f (hs s hs_mem)⟩

/-- Homeomorphisms preserve contractible loops. -/
theorem isContractibleLoop_comp_iff_of_homeomorph {N : Type v} [TopologicalSpace N]
    (Φ : M ≃ₜ N) (γ : ℝ → M) :
    IsContractibleLoop (Φ ∘ γ) ↔ IsContractibleLoop γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_continuous Φ.continuous⟩
  have h' := h.comp_continuous Φ.symm.continuous
  have hcomp : (Φ.symm : N → M) ∘ (Φ ∘ γ) = γ := funext fun t ↦ Φ.symm_apply_apply (γ t)
  rwa [hcomp] at h'

end ContractibleLoop

section CoveringLift

variable {M' : Type*} {M : Type*} [TopologicalSpace M'] [TopologicalSpace M]

/-- Any continuous path on `[0, 1]` in the base of a covering map lifts to a continuous path on
`[0, 1]` starting at any prescribed point in the fiber over `γ 0`. -/
theorem exists_lift_Icc_of_isCoveringMap {p : M' → M} (hp : IsCoveringMap p)
    {γ : ℝ → M} (hγ : ContinuousOn γ (Set.Icc 0 1)) {x₀ : M'} (hx₀ : p x₀ = γ 0) :
    ∃ γ' : ℝ → M', ContinuousOn γ' (Set.Icc 0 1) ∧ γ' 0 = x₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p (γ' t) = γ t := by
  let γ₀ : C(unitInterval, M) := ⟨fun t ↦ γ t, continuousOn_iff_continuous_domRestrict.mp hγ⟩
  obtain ⟨Γ, hΓp, hΓ0⟩ := hp.exists_path_lifts γ₀ x₀ hx₀.symm
  refine ⟨fun t ↦ Γ (Set.projIcc 0 1 zero_le_one t),
    (Γ.continuous.comp continuous_projIcc).continuousOn, ?_, fun t ht ↦ ?_⟩
  · have h0_mem : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
    dsimp only
    rw [h0_mem, hΓ0]
  · simp only [Set.projIcc_of_mem zero_le_one ht]
    exact congrFun hΓp ⟨t, ht⟩

/-- Any lift of a contractible loop along a covering map has equal endpoints `γ' 1 = γ' 0`. -/
theorem lift_eq_of_isContractibleLoop {p : M' → M} (hp : IsCoveringMap p)
    {γ : ℝ → M} (hγ : IsContractibleLoop γ) {γ' : ℝ → M'}
    (hγ' : ContinuousOn γ' (Set.Icc 0 1)) (hlift : ∀ t ∈ Set.Icc (0 : ℝ) 1, p (γ' t) = γ t) :
    γ' 1 = γ' 0 := by
  obtain ⟨-, -, c, H, hH, h0, h1, hs⟩ := hγ
  have hH₀_cont : Continuous (fun z : unitInterval × unitInterval ↦ H (z.1, z.2)) := by
    have hmap : Continuous (fun z : unitInterval × unitInterval ↦
        (⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩ : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))) :=
      Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) _
    exact (continuousOn_iff_continuous_domRestrict.mp hH).comp hmap
  let H₀ : C(unitInterval × unitInterval, M) := ⟨fun z ↦ H (z.1, z.2), hH₀_cont⟩
  let γ'₀ : C(unitInterval, M') := ⟨fun t ↦ γ' t, continuousOn_iff_continuous_domRestrict.mp hγ'⟩
  have hH0_init : ∀ t : unitInterval, H₀ (0, t) = p (γ'₀ t) := fun t ↦
    (h0 t t.2).trans (hlift t t.2).symm
  let H' : C(unitInterval × unitInterval, M') := hp.liftHomotopy H₀ γ'₀ hH0_init
  have hH'_lifts : ∀ s t : unitInterval, p (H' (s, t)) = H (s, t) := fun s t ↦
    congrFun (hp.liftHomotopy_lifts H₀ γ'₀ hH0_init) (s, t)
  have htop_const : H' (1, 0) = H' (1, 1) := by
    refine hp.const_of_comp (H'.continuous.comp (continuous_const.prodMk continuous_id)) ?_ 0 1
    intro t t'
    dsimp only [Function.comp_apply, id_eq]
    rw [hH'_lifts 1 t, hH'_lifts 1 t']
    exact (h1 t t.2).trans (h1 t' t'.2).symm
  let g₀ : unitInterval → M' := fun s ↦ H' (s, 0)
  let g₁ : unitInterval → M' := fun s ↦ H' (s, 1)
  have hg : g₀ = g₁ := by
    refine hp.eq_of_comp_eq (H'.continuous.comp (continuous_id.prodMk continuous_const))
      (H'.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 1 htop_const
    funext s
    exact (hH'_lifts s 0).trans ((hs s s.2).trans (hH'_lifts s 1).symm)
  have h0_eq : H' (0, 0) = H' (0, 1) := congrFun hg 0
  have hleft : H' (0, 0) = γ' 0 := hp.liftHomotopy_zero H₀ γ'₀ hH0_init 0
  have hright : H' (0, 1) = γ' 1 := hp.liftHomotopy_zero H₀ γ'₀ hH0_init 1
  exact (hright.symm.trans h0_eq.symm).trans hleft

/-- **Covering-lift characterization of contractible loops**: when the total space `M'` of a
covering map `p : M' → M` is simply connected, a curve `γ` with lift `γ'` on `[0, 1]` is a
contractible loop if and only if `γ' 1 = γ' 0`. -/
theorem isContractibleLoop_iff_lift_eq [SimplyConnectedSpace M'] {p : M' → M}
    (hp : IsCoveringMap p) {γ : ℝ → M} {γ' : ℝ → M'} (hγ' : ContinuousOn γ' (Set.Icc 0 1))
    (hlift : ∀ t ∈ Set.Icc (0 : ℝ) 1, p (γ' t) = γ t) :
    IsContractibleLoop γ ↔ γ' 1 = γ' 0 := by
  refine ⟨fun h ↦ lift_eq_of_isContractibleLoop hp h hγ' hlift, fun h ↦ ?_⟩
  have hγ'_contr : IsContractibleLoop γ' := isContractibleLoop_of_simplyConnectedSpace hγ' h.symm
  exact (hγ'_contr.comp_continuous hp.continuous).congr fun t ht ↦ (hlift t ht).symm

end CoveringLift

section NonContractiblePiecewiseLoop

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A curve `γ : ℝ → M` is a **non-contractible piecewise `C¹` loop** on `[0, 1]` if it is
piecewise `C¹` on `[0, 1]`, closes up (`γ 0 = γ 1`), and is not contractible on `[0, 1]`. -/
def IsNonContractiblePiecewiseLoop (I : ModelWithCorners ℝ E H)
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] (γ : ℝ → M) : Prop :=
  IsPiecewiseContMDiffOn I 1 γ 0 1 ∧ γ 0 = γ 1 ∧ ¬ IsContractibleLoop γ

variable {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- Definitional equality for `IsNonContractiblePiecewiseLoop`. -/
theorem isNonContractiblePiecewiseLoop_def (I : ModelWithCorners ℝ E H) (γ : ℝ → M) :
    IsNonContractiblePiecewiseLoop I γ =
      (IsPiecewiseContMDiffOn I 1 γ 0 1 ∧ γ 0 = γ 1 ∧ ¬ IsContractibleLoop γ) := by
  rfl

/-- Characterization of `IsNonContractiblePiecewiseLoop`. -/
@[grind =]
theorem isNonContractiblePiecewiseLoop_iff (I : ModelWithCorners ℝ E H) (γ : ℝ → M) :
    IsNonContractiblePiecewiseLoop I γ ↔
      IsPiecewiseContMDiffOn I 1 γ 0 1 ∧ γ 0 = γ 1 ∧ ¬ IsContractibleLoop γ :=
  Iff.rfl

/-- A non-contractible piecewise `C¹` loop is piecewise `C¹` on `[0, 1]`. -/
theorem IsNonContractiblePiecewiseLoop.isPiecewiseContMDiffOn {γ : ℝ → M}
    (h : IsNonContractiblePiecewiseLoop I γ) : IsPiecewiseContMDiffOn I 1 γ 0 1 :=
  h.1

/-- A non-contractible piecewise `C¹` loop is continuous on `[0, 1]`. -/
theorem IsNonContractiblePiecewiseLoop.continuousOn {γ : ℝ → M}
    (h : IsNonContractiblePiecewiseLoop I γ) : ContinuousOn γ (Set.Icc 0 1) :=
  h.1.continuousOn

/-- A non-contractible piecewise `C¹` loop satisfies `γ 0 = γ 1`. -/
theorem IsNonContractiblePiecewiseLoop.loop_eq {γ : ℝ → M}
    (h : IsNonContractiblePiecewiseLoop I γ) : γ 0 = γ 1 :=
  h.2.1

/-- A non-contractible piecewise `C¹` loop is not contractible. -/
theorem IsNonContractiblePiecewiseLoop.not_isContractibleLoop {γ : ℝ → M}
    (h : IsNonContractiblePiecewiseLoop I γ) : ¬ IsContractibleLoop γ :=
  h.2.2

/-- Being a non-contractible piecewise `C¹` loop on `[0, 1]` depends only on the values of `γ` on
`[0, 1]`. -/
theorem IsNonContractiblePiecewiseLoop.congr {γ δ : ℝ → M}
    (h : IsNonContractiblePiecewiseLoop I γ) (he : Set.EqOn δ γ (Set.Icc 0 1)) :
    IsNonContractiblePiecewiseLoop I δ := by
  refine ⟨h.1.congr he, ?_, fun hδ ↦ h.2.2 (hδ.congr he.symm)⟩
  exact (he ⟨le_rfl, zero_le_one⟩).trans (h.2.1.trans (he ⟨zero_le_one, le_rfl⟩).symm)

private theorem piecewiseContMDiffOn_comp_contMDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (hf : ContMDiff I J 1 f) {γ : ℝ → M} {a b : ℝ} (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    IsPiecewiseContMDiffOn J 1 (f ∘ γ) a b :=
  hγ.induction_on (fun _ _ huv hpiece ↦ .of_contMDiffOn huv (hf.comp_contMDiffOn hpiece))
    fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂

/-- Diffeomorphisms of regularity at least `1` preserve non-contractible piecewise `C¹` loops. -/
theorem isNonContractiblePiecewiseLoop_comp_iff_of_diffeomorph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω} (hn : 1 ≤ n)
    (Φ : M ≃ₘ^n⟮I, J⟯ N) (γ : ℝ → M) :
    IsNonContractiblePiecewiseLoop J (Φ ∘ γ) ↔ IsNonContractiblePiecewiseLoop I γ := by
  have hΦ : ContMDiff I J 1 Φ := Φ.contMDiff.of_le hn
  have hΦ_symm : ContMDiff J I 1 Φ.symm := Φ.symm.contMDiff.of_le hn
  have hhomeo : (Φ.toHomeomorph : M → N) = (Φ : M → N) := rfl
  constructor
  · intro h
    refine ⟨?_, Φ.injective h.2.1, ?_⟩
    · have hinv : (Φ.symm : N → M) ∘ (Φ ∘ γ) = γ := funext fun t ↦ Φ.symm_apply_apply (γ t)
      rw [← hinv]
      exact piecewiseContMDiffOn_comp_contMDiff hΦ_symm h.1
    · rw [← isContractibleLoop_comp_iff_of_homeomorph Φ.toHomeomorph γ, hhomeo]
      exact h.2.2
  · intro h
    refine ⟨piecewiseContMDiffOn_comp_contMDiff hΦ h.1, congrArg Φ h.2.1, ?_⟩
    rw [← hhomeo, isContractibleLoop_comp_iff_of_homeomorph Φ.toHomeomorph γ]
    exact h.2.2

/-- Smooth Riemannian isometries preserve non-contractible piecewise `C¹` loops. -/
theorem isNonContractiblePiecewiseLoop_comp_iff_of_riemannianIsometry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (γ : ℝ → M) :
    IsNonContractiblePiecewiseLoop J (Φ ∘ γ) ↔ IsNonContractiblePiecewiseLoop I γ :=
  isNonContractiblePiecewiseLoop_comp_iff_of_diffeomorph (by simp) Φ.toDiffeomorph γ

end NonContractiblePiecewiseLoop

section PiecewiseLengthHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- In a Riemannian manifold, the extended distance between the endpoints of a piecewise `C¹` path
is at most the length of the path. -/
theorem IsPiecewiseContMDiffOn.edist_le_pathELength {M : Type u} [PseudoEMetricSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {γ : ℝ → M} {a b : ℝ} (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    edist (γ a) (γ b) ≤ Manifold.pathELength I γ a b :=
  hγ.edist_le_pathELength_of_subset le_rfl hγ.lt.le le_rfl

/-- A local Riemannian isometry preserves the `Manifold.pathELength` of every piecewise `C¹`
path. -/
theorem IsPiecewiseContMDiffOn.pathELength_comp_of_isLocalRiemannianIsometry
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    Manifold.pathELength J (f ∘ γ) a b = Manifold.pathELength I γ a b := by
  refine hγ.induction_on (fun u v huv hpiece ↦ ?_) fun u v w huv hvw h₁ h₂ ↦ ?_
  · rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      (hpiece.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    rw [mfderiv_comp_apply t (hf.mdifferentiableAt (γ t)) hγt, ← ofReal_norm, ← ofReal_norm]
    congr 1
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    exact congrArg Real.sqrt (hf.inner_mfderiv (γ t) _ _)
  · rw [← Manifold.pathELength_add huv.le hvw.le, ← Manifold.pathELength_add huv.le hvw.le,
      h₁, h₂]

/-- Every piecewise `C¹` path in a manifold with a continuous Riemannian metric has finite
Riemannian length. -/
theorem IsPiecewiseContMDiffOn.pathELength_lt_top {M : Type u} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {a b : ℝ} (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    Manifold.pathELength I γ a b < ⊤ :=
  hγ.induction_on
    (fun _ _ _ hpiece ↦ by
      rw [hpiece.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl]
      exact ENNReal.ofReal_lt_top)
    (fun _ _ _ huv hvw h₁ h₂ ↦ by
      rw [← Manifold.pathELength_add huv.le hvw.le]
      exact ENNReal.add_lt_top.2 ⟨h₁, h₂⟩)

end PiecewiseLengthHelpers

/-! ### Systole invariants and Loewner surfaces -/

section RiemannianSystole

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **Riemannian systole** (homotopy `1`-systole) of `(M, g)`: the infimal Riemannian length
among all non-contractible piecewise `C¹` loops `γ : [0, 1] → M`, taking the value `⊤` when `M`
admits no non-contractible loops (in particular when `M` is simply connected). -/
def riemannianSystole : ℝ≥0∞ :=
  sInf {ℓ : ℝ≥0∞ | ∃ γ : ℝ → M, IsNonContractiblePiecewiseLoop I γ ∧
    ℓ = Manifold.pathELength I γ 0 1}

/-- The real-valued Riemannian systole `(riemannianSystole I M).toReal`, returning `0` when
`riemannianSystole I M = ⊤`. -/
def riemannianSystoleReal : ℝ :=
  (riemannianSystole I M).toReal

/-- Definitional unfolding of `riemannianSystole`. -/
theorem riemannianSystole_def :
    riemannianSystole I M =
      sInf {ℓ : ℝ≥0∞ | ∃ γ : ℝ → M, IsNonContractiblePiecewiseLoop I γ ∧
        ℓ = Manifold.pathELength I γ 0 1} := by
  rfl

/-- Definitional unfolding of `riemannianSystoleReal`. -/
theorem riemannianSystoleReal_def :
    riemannianSystoleReal I M = (riemannianSystole I M).toReal := by
  rfl

variable {I M}

/-- The Riemannian systole is bounded above by the length of any non-contractible piecewise `C¹`
loop. -/
theorem riemannianSystole_le_pathELength {γ : ℝ → M} (hγ : IsNonContractiblePiecewiseLoop I γ) :
    riemannianSystole I M ≤ Manifold.pathELength I γ 0 1 :=
  sInf_le ⟨γ, hγ, rfl⟩

/-- A lower bound valid for every non-contractible piecewise `C¹` loop bounds the Riemannian systole
from below. -/
theorem le_riemannianSystole_of_forall {c : ℝ≥0∞}
    (h : ∀ γ : ℝ → M, IsNonContractiblePiecewiseLoop I γ → c ≤ Manifold.pathELength I γ 0 1) :
    c ≤ riemannianSystole I M :=
  le_sInf fun _ ⟨γ, hγ, hℓ⟩ ↦ hℓ ▸ h γ hγ

variable (I M) in
/-- On a simply connected manifold, the Riemannian systole is `⊤`. -/
@[simp]
theorem riemannianSystole_eq_top_of_simplyConnectedSpace [SimplyConnectedSpace M] :
    riemannianSystole I M = ⊤ := by
  have hempty : {ℓ : ℝ≥0∞ | ∃ γ : ℝ → M, IsNonContractiblePiecewiseLoop I γ ∧
      ℓ = Manifold.pathELength I γ 0 1} = ∅ := by
    ext ℓ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro γ hγ _
    exact hγ.not_isContractibleLoop (isContractibleLoop_of_simplyConnectedSpace hγ.continuousOn
      hγ.loop_eq)
  rw [riemannianSystole_def, hempty, sInf_empty]

variable (I M) in
/-- On a simply connected manifold, the real-valued Riemannian systole vanishes by totalization. -/
@[simp]
theorem riemannianSystoleReal_of_simplyConnectedSpace [SimplyConnectedSpace M] :
    riemannianSystoleReal I M = 0 := by
  simp [riemannianSystoleReal_def]

/-- The real-valued Riemannian systole is nonnegative. -/
theorem riemannianSystoleReal_nonneg : 0 ≤ riemannianSystoleReal I M :=
  ENNReal.toReal_nonneg

/-- Smooth Riemannian isometries preserve the Riemannian systole. -/
theorem riemannianSystole_eq_of_riemannianIsometry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) :
    riemannianSystole I M = riemannianSystole J N := by
  refine le_antisymm ?_ ?_
  · refine le_riemannianSystole_of_forall fun γ hγ ↦ ?_
    have hγ' : IsNonContractiblePiecewiseLoop I (Φ.symm ∘ γ) :=
      (isNonContractiblePiecewiseLoop_comp_iff_of_riemannianIsometry Φ.symm γ).mpr hγ
    calc
      riemannianSystole I M ≤ Manifold.pathELength I (Φ.symm ∘ γ) 0 1 :=
        riemannianSystole_le_pathELength hγ'
      _ = Manifold.pathELength J γ 0 1 := Φ.symm.pathELength_comp
  · refine le_riemannianSystole_of_forall fun γ hγ ↦ ?_
    have hγ' : IsNonContractiblePiecewiseLoop J (Φ ∘ γ) :=
      (isNonContractiblePiecewiseLoop_comp_iff_of_riemannianIsometry Φ γ).mpr hγ
    calc
      riemannianSystole J N ≤ Manifold.pathELength J (Φ ∘ γ) 0 1 :=
        riemannianSystole_le_pathELength hγ'
      _ = Manifold.pathELength I γ 0 1 := Φ.pathELength_comp

/-- Smooth Riemannian isometries preserve the real-valued Riemannian systole. -/
theorem riemannianSystoleReal_eq_of_riemannianIsometry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) :
    riemannianSystoleReal I M = riemannianSystoleReal J N :=
  congrArg ENNReal.toReal (riemannianSystole_eq_of_riemannianIsometry Φ)

end RiemannianSystole

section ClosedGeodesicSystole

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **closed-geodesic systole**: the infimal length on `[0, 1]` among all non-contractible
`1`-periodic smooth geodesics in `(M, g)`. -/
def closedGeodesicSystole : ℝ≥0∞ :=
  sInf {ℓ : ℝ≥0∞ | ∃ σ : ℝ → M, IsGeodesicCurve I σ ∧ Function.Periodic σ 1 ∧
    ¬ IsContractibleLoop σ ∧ ℓ = Manifold.pathELength I σ 0 1}

/-- Definitional unfolding of `closedGeodesicSystole`. -/
theorem closedGeodesicSystole_def :
    closedGeodesicSystole I M =
      sInf {ℓ : ℝ≥0∞ | ∃ σ : ℝ → M, IsGeodesicCurve I σ ∧ Function.Periodic σ 1 ∧
        ¬ IsContractibleLoop σ ∧ ℓ = Manifold.pathELength I σ 0 1} := by
  rfl

variable {I M}

/-- The closed-geodesic systole is bounded above by the length of any non-contractible `1`-periodic
geodesic. -/
theorem closedGeodesicSystole_le_pathELength {σ : ℝ → M} (hσ : IsGeodesicCurve I σ)
    (hper : Function.Periodic σ 1) (hnc : ¬ IsContractibleLoop σ) :
    closedGeodesicSystole I M ≤ Manifold.pathELength I σ 0 1 :=
  sInf_le ⟨σ, hσ, hper, hnc, rfl⟩

/-- The Riemannian systole is at most the closed-geodesic systole, since every non-contractible
`1`-periodic geodesic is a non-contractible piecewise `C¹` loop. -/
theorem riemannianSystole_le_closedGeodesicSystole :
    riemannianSystole I M ≤ closedGeodesicSystole I M := by
  refine le_sInf fun _ ⟨σ, hσ, hper, hnc, hℓ⟩ ↦ ?_
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 σ := (isGeodesicCurve_iff.mp hσ).1
  have hpw : IsPiecewiseContMDiffOn I 1 σ 0 1 :=
    .of_contMDiffOn zero_lt_one (hsmooth.contMDiffOn.of_le one_le_two)
  have hloop : σ 0 = σ 1 := (hper 0).symm.trans (by simp)
  exact hℓ ▸ riemannianSystole_le_pathELength ⟨hpw, hloop, hnc⟩

end ClosedGeodesicSystole

section CoveringDeckSystole

/-- The **minimal universal-cover deck displacement** of a map `p : M' → M`: the infimal extended
distance `edist x (α • x)` over all `x : M'` and all nontrivial deck transformations `α ∈ deck p`,
`α ≠ 1`. -/
def coveringDeckSystole {M' : Type*} [PseudoEMetricSpace M'] {M : Type*} (p : M' → M) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ (x : M') (α : deck p), α ≠ 1 ∧ d = edist x (α.1 x)}

/-- The real-valued minimal deck displacement `(coveringDeckSystole p).toReal`. -/
def coveringDeckSystoleReal {M' : Type*} [PseudoEMetricSpace M'] {M : Type*} (p : M' → M) : ℝ :=
  (coveringDeckSystole p).toReal

/-- Definitional unfolding of `coveringDeckSystole`. -/
theorem coveringDeckSystole_def {M' : Type*} [PseudoEMetricSpace M'] {M : Type*} (p : M' → M) :
    coveringDeckSystole p =
      sInf {d : ℝ≥0∞ | ∃ (x : M') (α : deck p), α ≠ 1 ∧ d = edist x (α.1 x)} := by
  rfl

/-- Definitional unfolding of `coveringDeckSystoleReal`. -/
theorem coveringDeckSystoleReal_def {M' : Type*} [PseudoEMetricSpace M'] {M : Type*}
    (p : M' → M) : coveringDeckSystoleReal p = (coveringDeckSystole p).toReal := by
  rfl

/-- The minimal deck displacement is bounded above by the displacement of any nontrivial deck
transformation at any point. -/
theorem coveringDeckSystole_le_edist {M' : Type*} [PseudoEMetricSpace M'] {M : Type*}
    {p : M' → M} (x : M') {α : deck p} (hα : α ≠ 1) :
    coveringDeckSystole p ≤ edist x (α.1 x) :=
  sInf_le ⟨x, α, hα, rfl⟩

/-- Any lower bound on `edist x (α.1 x)` valid for all points `x` and all nontrivial deck
transformations `α ≠ 1` bounds `coveringDeckSystole p` from below. -/
theorem le_coveringDeckSystole_of_forall {M' : Type*} [PseudoEMetricSpace M'] {M : Type*}
    {p : M' → M} {c : ℝ≥0∞}
    (h : ∀ (x : M') (α : deck p), α ≠ 1 → c ≤ edist x (α.1 x)) :
    c ≤ coveringDeckSystole p :=
  le_sInf fun _ ⟨x, α, hα, hd⟩ ↦ hd ▸ h x α hα

/-- The real-valued minimal deck displacement is nonnegative. -/
theorem coveringDeckSystoleReal_nonneg {M' : Type*} [PseudoEMetricSpace M'] {M : Type*}
    (p : M' → M) : 0 ≤ coveringDeckSystoleReal p :=
  ENNReal.toReal_nonneg

end CoveringDeckSystole

section SystolicRatioAndLoewner

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **systolic ratio** `sys_g(M)^2 / Vol_g(M)` of a compact Riemannian manifold `(M, g)`. -/
def systolicRatio : ℝ :=
  riemannianSystoleReal I M ^ 2 / TauCeti.riemannianTotalVolume I M

/-- Definitional unfolding of `systolicRatio`. -/
theorem systolicRatio_def :
    systolicRatio I M = riemannianSystoleReal I M ^ 2 / TauCeti.riemannianTotalVolume I M := by
  rfl

variable {I M}

/-- The systolic ratio is nonnegative. -/
theorem systolicRatio_nonneg : 0 ≤ systolicRatio I M :=
  div_nonneg (sq_nonneg _) TauCeti.riemannianTotalVolume_nonneg

/-- Smooth Riemannian isometries between compact manifolds preserve the systolic ratio. -/
theorem systolicRatio_eq_of_riemannianIsometry
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N] [CompactSpace N] [IsManifold J 1 N]
    [MeasurableSpace N] [BorelSpace N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) :
    systolicRatio I M = systolicRatio J N := by
  rw [systolicRatio_def, systolicRatio_def,
    riemannianSystoleReal_eq_of_riemannianIsometry Φ, Φ.riemannianTotalVolume_eq]

/-- A compact Riemannian `2`-manifold `S` is a **Loewner surface** if it has finite
systole and satisfies Loewner's inequality `sys(S)^2 / Area(S) ≤ 2 / √3`. -/
def IsLoewnerSurface (S : Type u) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [MeasurableSpace S] [BorelSpace S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)] : Prop :=
  riemannianSystole (𝓡 2) S < ⊤ ∧ systolicRatio (𝓡 2) S ≤ 2 / Real.sqrt 3

/-- Definitional equality for `IsLoewnerSurface`. -/
theorem isLoewnerSurface_def (S : Type u) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [MeasurableSpace S] [BorelSpace S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)] :
    IsLoewnerSurface S =
      (riemannianSystole (𝓡 2) S < ⊤ ∧ systolicRatio (𝓡 2) S ≤ 2 / Real.sqrt 3) := by
  rfl

/-- Characterization of `IsLoewnerSurface`. -/
@[grind =]
theorem isLoewnerSurface_iff (S : Type u) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [MeasurableSpace S] [BorelSpace S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)] :
    IsLoewnerSurface S ↔
      riemannianSystole (𝓡 2) S < ⊤ ∧ systolicRatio (𝓡 2) S ≤ 2 / Real.sqrt 3 :=
  Iff.rfl

/-- Extended-real characterization of `IsLoewnerSurface`: a nonempty compact Riemannian surface
is Loewner if and only if `sys(S)^2 / Area(S) ≤ ENNReal.ofReal (2 / √3)` in `ℝ≥0∞`. -/
theorem isLoewnerSurface_iff_ennreal (S : Type u) [TopologicalSpace S] [CompactSpace S]
    [Nonempty S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [MeasurableSpace S] [BorelSpace S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)] :
    IsLoewnerSurface S ↔
      riemannianSystole (𝓡 2) S ^ 2 / TauCeti.riemannianVolume (𝓡 2) S Set.univ ≤
        ENNReal.ofReal (2 / Real.sqrt 3) := by
  have hvol_pos : 0 < TauCeti.riemannianTotalVolume (𝓡 2) S := TauCeti.riemannianTotalVolume_pos
  have hvol_eq : ENNReal.ofReal (TauCeti.riemannianTotalVolume (𝓡 2) S) =
      TauCeti.riemannianVolume (𝓡 2) S Set.univ :=
    TauCeti.ofReal_riemannianTotalVolume
  have hV_ne_zero : TauCeti.riemannianVolume (𝓡 2) S Set.univ ≠ 0 := by
    rw [← hvol_eq]
    exact (ENNReal.ofReal_pos.mpr hvol_pos).ne'
  have hV_ne_top : TauCeti.riemannianVolume (𝓡 2) S Set.univ ≠ ⊤ := by
    rw [← hvol_eq]
    exact ENNReal.ofReal_ne_top
  rw [isLoewnerSurface_iff, systolicRatio_def, riemannianSystoleReal_def,
    ENNReal.div_le_iff hV_ne_zero hV_ne_top]
  by_cases htop : riemannianSystole (𝓡 2) S = ⊤
  · have hmul_ne_top : ENNReal.ofReal (2 / Real.sqrt 3) *
        TauCeti.riemannianVolume (𝓡 2) S Set.univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_ne_top
    simp [htop, hmul_ne_top]
  · have hlt : riemannianSystole (𝓡 2) S < ⊤ := lt_top_iff_ne_top.mpr htop
    have hsys : ENNReal.ofReal (riemannianSystole (𝓡 2) S).toReal =
        riemannianSystole (𝓡 2) S := ENNReal.ofReal_toReal htop
    simp only [hlt, true_and]
    rw [← hsys, ← hvol_eq, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hvol_pos.le),
      div_le_iff₀ hvol_pos, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- Being a Loewner surface is invariant under smooth Riemannian isometries. -/
theorem IsLoewnerSurface.of_riemannianIsometry
    {S : Type u} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [MeasurableSpace S] [BorelSpace S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    {S' : Type v} [TopologicalSpace S'] [CompactSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) 1 S']
    [MeasurableSpace S'] [BorelSpace S']
    [RiemannianBundle (fun x : S' ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S' ↦ TangentSpace (𝓡 2) x)]
    (Φ : RiemannianIsometry (𝓡 2) (𝓡 2) S S') (hS : IsLoewnerSurface S) :
    IsLoewnerSurface S' := by
  rw [isLoewnerSurface_iff] at hS ⊢
  rw [← riemannianSystole_eq_of_riemannianIsometry Φ,
    ← systolicRatio_eq_of_riemannianIsometry Φ]
  exact hS

/-- A simply connected closed surface is never Loewner, since its systole is `⊤`. -/
theorem not_isLoewnerSurface_of_simplyConnectedSpace
    (S : Type u) [TopologicalSpace S] [CompactSpace S]
    [SimplyConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [MeasurableSpace S] [BorelSpace S]
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)] :
    ¬ IsLoewnerSurface S := by
  intro h
  have hlt := h.1
  simp at hlt

end SystolicRatioAndLoewner

end PaperLib.Riemannian
