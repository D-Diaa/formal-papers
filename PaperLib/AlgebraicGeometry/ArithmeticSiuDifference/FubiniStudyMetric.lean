module

public import PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.ArchMetricOps

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Fubini–Study Continuous Metrics from Finite Generating Families

For a normed field `K`, a `K`-scheme `X`, and an invertible sheaf `L : InvertibleSheaf X` equipped
with a finite generating family `s : ι → Γ(L.obj, ⊤)` (`InvertibleSheaf.IsGeneratingSectionFamily`),
this module constructs the `L²` Fubini–Study metric `fubiniStudyMetricOfGeneratingFamily K L s hs`:

1. On the open cover `{X_{s_i}}_{i ∈ ι}`, the local weight at `p` on `s_i` is
   `‖s_i‖(p) = (∑ j, ‖(s_j / s_i)(p)‖²)^{-1/2}`.
2. For any global section `t ∈ Γ(L.obj, ⊤)` and `p.toScheme ∈ L.obj.nonvanishingLocus (s i)`,
   `‖t‖_FS(p) = ‖(t / s_i)(p)‖ / √(∑ j, ‖(s_j / s_i)(p)‖²)`.
3. Every generating section satisfies `s_k ∈ m.smallSections`, the squared norms satisfy the
   exact partition identity `∑ k, ‖s_k‖_FS(p)² = 1`, and `fubiniStudyMetricOfGeneratingFamily`
   commutes functorially with `ArchContinuousMetric.pullback`.

## Main declarations

- `AlgebraicGeometry.fubiniStudyMetricOfGeneratingFamily`: the `L²` Fubini–Study metric attached
  to a finite generating family `L.IsGeneratingSectionFamily s`.
- `AlgebraicGeometry.fubiniStudyMetricOfGeneratingFamily_norm_of_mem`: local coordinate formula on
  `L.obj.nonvanishingLocus (s i)`.
- `AlgebraicGeometry.mem_smallSections_fubiniStudyMetricOfGeneratingFamily`: every generating
  section lies in `smallSections`.
- `AlgebraicGeometry.fubiniStudyMetricOfGeneratingFamily_sum_sq`: identity `∑ k, ‖s_k‖(p)² = 1`.
- `AlgebraicGeometry.isGeneratingSectionFamily_invertiblePullbackSectionLE`: pullback invariance of
  generating families under `invertiblePullbackSectionLE`.
- `AlgebraicGeometry.fubiniStudyMetricOfGeneratingFamily_pullback`: pullback compatibility.
-/

public section

universe u

open CategoryTheory MonoidalCategory Opposite TopologicalSpace

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

section FubiniStudy

section Helpers

variable {K : Type u} [NormedField K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
  {L : InvertibleSheaf X} {ι : Type*} [Fintype ι]

private lemma fubiniStudyWeight_denom_ge_one (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤))
    (i : ι) {p : X.Analytification K} (hp : p.toScheme ∈ L.obj.nonvanishingLocus (s i)) :
    1 ≤ ∑ j : ι, (p.evalNorm (L.obj.nonvanishingLocus (s i))
      (InvertibleSheaf.sectionRatio L (s i) (s j) le_rfl)) ^ 2 := by
  have h1 : (p.evalNorm (L.obj.nonvanishingLocus (s i))
      (InvertibleSheaf.sectionRatio L (s i) (s i) le_rfl)) ^ 2 = 1 := by
    rw [InvertibleSheaf.sectionRatio_self, Scheme.Analytification.evalNorm_one hp, one_pow]
  have hle := Finset.single_le_sum
    (f := fun j : ι ↦ (p.evalNorm (L.obj.nonvanishingLocus (s i))
      (InvertibleSheaf.sectionRatio L (s i) (s j) le_rfl)) ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact h1 ▸ hle

private lemma fubiniStudyWeight_denom_pos (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤))
    (i : ι) {p : X.Analytification K} (hp : p.toScheme ∈ L.obj.nonvanishingLocus (s i)) :
    0 < Real.sqrt (∑ j : ι, (p.evalNorm (L.obj.nonvanishingLocus (s i))
      (InvertibleSheaf.sectionRatio L (s i) (s j) le_rfl)) ^ 2) :=
  Real.sqrt_pos.mpr (zero_lt_one.trans_le (fubiniStudyWeight_denom_ge_one L s i hp))

omit [Fintype ι] in
private lemma continuousOn_sum_evalNorm_sq (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤))
    (i : ι) (S : Finset ι) :
    ContinuousOn (fun p : X.Analytification K ↦ ∑ j ∈ S,
      (p.evalNorm (L.obj.nonvanishingLocus (s i))
        (InvertibleSheaf.sectionRatio L (s i) (s j) le_rfl)) ^ 2)
      {p | p.toScheme ∈ L.obj.nonvanishingLocus (s i)} := by
  classical
  induction S using Finset.induction with
  | empty => simp [continuousOn_const]
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((Scheme.Analytification.continuousOn_evalNorm
      (L.obj.nonvanishingLocus (s i)) _).pow 2).add ih

private lemma res_invertiblePullbackSectionLE_top {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U) (x : Γ(L.obj, ⊤)) :
    ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map V.leTop.op
        (invertiblePullbackSectionLE φ L ⊤ ⊤ φ.preimage_top.ge x) =
      invertiblePullbackSectionLE φ L U V hV
        (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x) := by
  calc ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map V.leTop.op
        (invertiblePullbackSectionLE φ L ⊤ ⊤ φ.preimage_top.ge x)
    _ = invertiblePullbackSectionLE φ L ⊤ V (hV.trans (Set.preimage_mono le_top)) x := by
        rw [invertiblePullbackSectionLE_eq_res, invertiblePullbackSectionLE_eq_res,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        congr 2
    _ = invertiblePullbackSectionLE φ L U V hV
          (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x) :=
        (invertiblePullbackSectionLE_map φ L ⊤ V (hV.trans (Set.preimage_mono le_top))
          (homOfLE le_top) hV x).symm

end Helpers

/-- The canonical `L²` Fubini–Study continuous metric on an invertible sheaf `L` equipped with a
finite generating family `s : ι → Γ(L.obj, ⊤)`. -/
noncomputable def fubiniStudyMetricOfGeneratingFamily (K : Type u) [NormedField K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] (L : InvertibleSheaf X) {ι : Type*}
    [Fintype ι] (s : ι → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) :
    ArchContinuousMetric K L :=
  ArchContinuousMetric.ofLocalBasis L (fun i ↦ L.obj.nonvanishingLocus (s i))
    (fun x ↦ Opens.mem_iSup.mp (by rw [hs.isGloballyGenerated |> fun _ ↦
      InvertibleSheaf.isGeneratingSectionFamily_iff.mp hs]; exact Opens.mem_top x))
    (fun i ↦ L.obj.presheaf.map (homOfLE (L.obj.nonvanishingLocus_le (s i))).op (s i))
    (fun i _ hx ↦ by rw [Scheme.Modules.nonvanishingLocus_map]; exact ⟨hx, hx⟩)
    (fun i p ↦ (Real.sqrt (∑ j : ι, (p.evalNorm (L.obj.nonvanishingLocus (s i))
      (InvertibleSheaf.sectionRatio L (s i) (s j) le_rfl)) ^ 2))⁻¹)
    (fun i p hp ↦ inv_pos.mpr (fubiniStudyWeight_denom_pos L s i hp))
    (fun i ↦ ContinuousOn.inv₀
      (ContinuousOn.sqrt (continuousOn_sum_evalNorm_sq L s i Finset.univ))
      fun p hp ↦ (fubiniStudyWeight_denom_pos L s i hp).ne')
    (fun i j W hi hj u p hpW hu ↦ by
      have hres_eq : u • L.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s i) =
          L.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s j) := by
        simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
          Subsingleton.elim (homOfLE hi ≫ homOfLE (L.obj.nonvanishingLocus_le (s i)))
            (homOfLE (le_top : W ≤ ⊤)),
          Subsingleton.elim (homOfLE hj ≫ homOfLE (L.obj.nonvanishingLocus_le (s j)))
            (homOfLE (le_top : W ≤ ⊤))] using hu
      have hu_pos : 0 < p.evalNorm W u := by
        have hm : p.toScheme ∈ L.obj.nonvanishingLocus
            (L.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s j)) := by
          rw [Scheme.Modules.nonvanishingLocus_map]; exact ⟨hpW, hj hpW⟩
        rw [← hres_eq, Scheme.Modules.nonvanishingLocus_smul] at hm
        exact Scheme.Analytification.evalNorm_pos_of_mem_basicOpen _ hm.1
      have hratio (k : ι) :
          X.presheaf.map (homOfLE hj).op
              (InvertibleSheaf.sectionRatio L (s j) (s k) le_rfl) * u =
            X.presheaf.map (homOfLE hi).op
              (InvertibleSheaf.sectionRatio L (s i) (s k) le_rfl) := by
        rw [InvertibleSheaf.sectionRatio_res, InvertibleSheaf.sectionRatio_res]
        refine InvertibleSheaf.eq_sectionRatio_of_smul_eq L (s i) (s k) hi ?_
        rw [mul_smul]
        have hres_eq' : u • L.obj.presheaf.map W.leTop.op (s i) =
            L.obj.presheaf.map W.leTop.op (s j) := hres_eq
        rw [hres_eq']
        exact InvertibleSheaf.sectionRatio_smul L (s j) (s k) hj
      have hsum : (∑ k : ι, (p.evalNorm (L.obj.nonvanishingLocus (s j))
            (InvertibleSheaf.sectionRatio L (s j) (s k) le_rfl)) ^ 2) * (p.evalNorm W u) ^ 2 =
          ∑ k : ι, (p.evalNorm (L.obj.nonvanishingLocus (s i))
            (InvertibleSheaf.sectionRatio L (s i) (s k) le_rfl)) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_pow, ← Scheme.Analytification.evalNorm_res hj _ hpW,
          ← Scheme.Analytification.evalNorm_mul, hratio k,
          Scheme.Analytification.evalNorm_res hi _ hpW]
      have hsqrt : Real.sqrt (∑ k : ι, (p.evalNorm (L.obj.nonvanishingLocus (s j))
            (InvertibleSheaf.sectionRatio L (s j) (s k) le_rfl)) ^ 2) * p.evalNorm W u =
          Real.sqrt (∑ k : ι, (p.evalNorm (L.obj.nonvanishingLocus (s i))
            (InvertibleSheaf.sectionRatio L (s i) (s k) le_rfl)) ^ 2) := by
        rw [← Real.sqrt_sq hu_pos.le,
          ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hsum]
      rw [← hsqrt, mul_inv, mul_comm _ (p.evalNorm W u)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hu_pos.ne', one_mul])

variable {K : Type u} [NormedField K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
  {L : InvertibleSheaf X} {ι : Type*} [Fintype ι]

/-- Local coordinate formula for `fubiniStudyMetricOfGeneratingFamily` on `X_{s_i}`. -/
theorem fubiniStudyMetricOfGeneratingFamily_norm_of_mem (L : InvertibleSheaf X)
    (s : ι → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (i : ι) (t : Γ(L.obj, ⊤))
    {p : X.Analytification K} (hp : p.toScheme ∈ L.obj.nonvanishingLocus (s i)) :
    (fubiniStudyMetricOfGeneratingFamily K L s hs).norm ⊤ t p =
      p.evalNorm (L.obj.nonvanishingLocus (s i))
          (InvertibleSheaf.sectionRatio L (s i) t le_rfl) /
        Real.sqrt (∑ j : ι, (p.evalNorm (L.obj.nonvanishingLocus (s i))
          (InvertibleSheaf.sectionRatio L (s i) (s j) le_rfl)) ^ 2) := by
  let m := fubiniStudyMetricOfGeneratingFamily K L s hs
  let V := L.obj.nonvanishingLocus (s i)
  have ht : InvertibleSheaf.sectionRatio L (s i) t le_rfl •
      L.obj.presheaf.map (homOfLE (L.obj.nonvanishingLocus_le (s i))).op (s i) =
      L.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t := by
    convert InvertibleSheaf.sectionRatio_smul L (s i) t (le_rfl : V ≤ V) <;>
      exact Subsingleton.elim _ _
  rw [← m.norm_res (le_top : V ≤ ⊤) t p hp, ← ht, m.norm_smul, div_eq_mul_inv]
  congr 1
  dsimp only [m, fubiniStudyMetricOfGeneratingFamily]
  exact ArchContinuousMetric.ofLocalBasis_norm_apply L _ _ _ _ _ _ _ _ i hp

/-- Every generating section `s k` is small (`‖s k‖ ≤ 1`) for the Fubini–Study metric. -/
theorem mem_smallSections_fubiniStudyMetricOfGeneratingFamily (L : InvertibleSheaf X)
    (s : ι → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (k : ι) :
    s k ∈ (fubiniStudyMetricOfGeneratingFamily K L s hs).smallSections := by
  intro p
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    (by rw [InvertibleSheaf.isGeneratingSectionFamily_iff.mp hs]; exact Opens.mem_top p.toScheme)
  rw [fubiniStudyMetricOfGeneratingFamily_norm_of_mem L s hs i (s k) hi]
  have hden_pos := fubiniStudyWeight_denom_pos L s i hi
  rw [div_le_one hden_pos, ← Real.sqrt_sq (Scheme.Analytification.evalNorm_nonneg _ _ _)]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j : ι ↦ (p.evalNorm (L.obj.nonvanishingLocus (s i))
      (InvertibleSheaf.sectionRatio L (s i) (s j) le_rfl)) ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k))

/-- Partition of unity identity `∑ k, ‖s_k‖_FS(p)^2 = 1` for Fubini–Study metrics. -/
theorem fubiniStudyMetricOfGeneratingFamily_sum_sq (L : InvertibleSheaf X)
    (s : ι → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (p : X.Analytification K) :
    ∑ k : ι, ((fubiniStudyMetricOfGeneratingFamily K L s hs).norm ⊤ (s k) p) ^ 2 = 1 := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    (by rw [InvertibleSheaf.isGeneratingSectionFamily_iff.mp hs]; exact Opens.mem_top p.toScheme)
  have hsq : ∀ k : ι,
      ((fubiniStudyMetricOfGeneratingFamily K L s hs).norm ⊤ (s k) p) ^ 2 =
        (p.evalNorm (L.obj.nonvanishingLocus (s i))
            (InvertibleSheaf.sectionRatio L (s i) (s k) le_rfl)) ^ 2 /
          ∑ j : ι, (p.evalNorm (L.obj.nonvanishingLocus (s i))
            (InvertibleSheaf.sectionRatio L (s i) (s j) le_rfl)) ^ 2 := by
    intro k
    rw [fubiniStudyMetricOfGeneratingFamily_norm_of_mem L s hs i (s k) hi, div_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp_rw [hsq, ← Finset.sum_div]
  exact div_self ((zero_lt_one.trans_le (fubiniStudyWeight_denom_ge_one L s i hi)).ne')

/-- Pulling back a generating section family via `invertiblePullbackSectionLE` preserves global
generation. -/
theorem isGeneratingSectionFamily_invertiblePullbackSectionLE {Y : Scheme.{u}} (φ : Y ⟶ X)
    {L : InvertibleSheaf X} {ι : Type*} {s : ι → Γ(L.obj, ⊤)}
    (hs : L.IsGeneratingSectionFamily s) :
    ((InvertibleSheaf.pullback φ).obj L).IsGeneratingSectionFamily
      (fun i ↦ invertiblePullbackSectionLE φ L ⊤ ⊤ φ.preimage_top.ge (s i)) := by
  rw [InvertibleSheaf.isGeneratingSectionFamily_iff] at hs ⊢
  simp only [nonvanishingLocus_invertiblePullbackSectionLE, top_inf_eq, ← Scheme.Hom.preimage_iSup,
    hs, Scheme.Hom.preimage_top]

/-- Fubini–Study metrics pull back functorially along any `K`-morphism `φ : Y ⟶ X`. -/
theorem fubiniStudyMetricOfGeneratingFamily_pullback {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X) [Scheme.Hom.IsOver φ (Spec (.of K))]
    (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) :
    (fubiniStudyMetricOfGeneratingFamily K L s hs).pullback φ =
      fubiniStudyMetricOfGeneratingFamily K ((InvertibleSheaf.pullback φ).obj L)
        (fun i ↦ invertiblePullbackSectionLE φ L ⊤ ⊤ φ.preimage_top.ge (s i))
        (isGeneratingSectionFamily_invertiblePullbackSectionLE φ hs) := by
  refine ArchContinuousMetric.eq_of_exists_norm_eq fun p ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff.mp hs]
    exact Opens.mem_top (φ p.toScheme))
  let s' : ι → Γ(((InvertibleSheaf.pullback φ).obj L).obj, ⊤) :=
    fun j ↦ invertiblePullbackSectionLE φ L ⊤ ⊤ φ.preimage_top.ge (s j)
  have hp_nv : p.toScheme ∈ ((InvertibleSheaf.pullback φ).obj L).obj.nonvanishingLocus (s' i) := by
    dsimp only [s']; rw [nonvanishingLocus_invertiblePullbackSectionLE]
    exact ⟨Opens.mem_top _, hi⟩
  refine ⟨⊤, s' i, hp_nv, ?_⟩
  rw [ArchContinuousMetric.pullback_norm_invertiblePullbackSectionLE_top]
  have hφp : (φ.analytificationMap p).toScheme ∈ L.obj.nonvanishingLocus (s i) := by
    rw [Scheme.Analytification.toScheme_analytificationMap]; exact hi
  rw [fubiniStudyMetricOfGeneratingFamily_norm_of_mem L s hs i (s i) hφp,
    fubiniStudyMetricOfGeneratingFamily_norm_of_mem _ s'
      (isGeneratingSectionFamily_invertiblePullbackSectionLE φ hs) i (s' i) hp_nv,
    InvertibleSheaf.sectionRatio_self, InvertibleSheaf.sectionRatio_self,
    Scheme.Analytification.evalNorm_one hφp, Scheme.Analytification.evalNorm_one hp_nv]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let V' := ((InvertibleSheaf.pullback φ).obj L).obj.nonvanishingLocus (s' i)
  have hsub : V' ≤ φ ⁻¹ᵁ L.obj.nonvanishingLocus (s i) := by
    dsimp only [V', s']; rw [nonvanishingLocus_invertiblePullbackSectionLE]; exact inf_le_right
  have hr : φ.appLE (L.obj.nonvanishingLocus (s i)) V' hsub
      (InvertibleSheaf.sectionRatio L (s i) (s j) le_rfl) =
      InvertibleSheaf.sectionRatio ((InvertibleSheaf.pullback φ).obj L) (s' i) (s' j) le_rfl := by
    refine InvertibleSheaf.eq_sectionRatio_of_smul_eq _ (s' i) (s' j) le_rfl ?_
    change _ • ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map V'.leTop.op (s' i) =
      ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map V'.leTop.op (s' j)
    rw [res_invertiblePullbackSectionLE_top φ L _ V' hsub (s i),
      res_invertiblePullbackSectionLE_top φ L _ V' hsub (s j), ← invertiblePullbackSectionLE_smul]
    exact congrArg (invertiblePullbackSectionLE φ L _ V' hsub)
      (InvertibleSheaf.sectionRatio_smul L (s i) (s j) le_rfl)
  rw [← hr, Scheme.Analytification.evalNorm_analytificationMap]
  change (p.evalNorm _ (φ.app (L.obj.nonvanishingLocus (s i)) _)) ^ 2 =
    (p.evalNorm _ (φ.appLE _ _ _ _)) ^ 2
  rw [← Scheme.Analytification.evalNorm_res hsub (φ.app _ _) hp_nv]
  rfl

end FubiniStudy

end AlgebraicGeometry
