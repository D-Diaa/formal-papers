module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.CohomDimGluing
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic

import Mathlib.Topology.Homotopy.Contractible
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

/-!
# Mayer–Vietoris Complement Bound for Simplicial Complexes

Establishes the Mayer–Vietoris complement bound showing that if the realization `|K|` of an
abstract simplicial complex has integral singular cohomological dimension `≤ n` and the metric
`1/2`-sphere `K.metricSphere σ` of a nonempty face `σ ∈ K` has cohomological dimension `≤ n - 1`,
then the complement `|K| \ |σ|` has cohomological dimension `≤ n`.

## Main declarations

- `AbstractSimplicialComplex.hasCohomDimLE_compl_simplex_of_hasCohomDimLE_metricSphere`:
  Mayer–Vietoris bound `HasCohomDimLE (|K| \ |σ|) n` from `HasCohomDimLE |K| n` and
  `HasCohomDimLE (K.metricSphere σ) (n - 1)`.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti TauCeti.SetLike
open scoped BigOperators

universe u

namespace AbstractSimplicialComplex

section ComplementCohomDim

private abbrev ZModU : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

private lemma hasCohomDimLE_mayerVietoris_right {Z : TopCat.{u}} {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {n : ℕ}
    (hZ : Z.HasCohomDimLE n) (hUdim : (TopCat.of U).HasCohomDimLE 0)
    (hUVdim : (TopCat.of ↥(U ∩ V)).HasCohomDimLE (n - 1)) :
    (TopCat.of V).HasCohomDimLE n := by
  rw [TopCat.hasCohomDimLE_iff_isZero]
  intro k hk
  have hKz : IsZero (Z.singularCohomology ZModU.{u} ℤ ZModU.{u} k) :=
    TopCat.hasCohomDimLE_iff_isZero.mp hZ k hk
  have hUz : IsZero ((TopCat.of U).singularCohomology ZModU.{u} ℤ ZModU.{u} k) :=
    TopCat.hasCohomDimLE_iff_isZero.mp hUdim k (lt_of_le_of_lt n.zero_le hk)
  have hUVz : IsZero ((TopCat.of ↥(U ∩ V)).singularCohomology ZModU.{u} ℤ ZModU.{u} k) :=
    TopCat.hasCohomDimLE_iff_isZero.mp hUVdim k (lt_of_le_of_lt (Nat.sub_le n 1) hk)
  have hex := TopCat.singularCohomologyMayerVietoris_exact₂
    ZModU.{u} ℤ ZModU.{u} hU hV hUV k
  have : Mono (TopCat.singularCohomologyMayerVietorisFromBiprod
      ZModU.{u} ℤ ZModU.{u} U V k) :=
    hex.mono_g (hKz.eq_of_src _ _)
  have hg0 : TopCat.singularCohomologyMayerVietorisFromBiprod
      ZModU.{u} ℤ ZModU.{u} U V k = 0 := hUVz.eq_of_tgt _ _
  have hid0 : 𝟙 ((TopCat.of U).singularCohomology ZModU.{u} ℤ ZModU.{u} k ⊞
      (TopCat.of V).singularCohomology ZModU.{u} ℤ ZModU.{u} k) = 0 :=
    (cancel_mono (TopCat.singularCohomologyMayerVietorisFromBiprod
      ZModU.{u} ℤ ZModU.{u} U V k)).1 (by rw [Category.id_comp, zero_comp, hg0])
  have hmid : IsZero ((TopCat.of U).singularCohomology ZModU.{u} ℤ ZModU.{u} k ⊞
      (TopCat.of V).singularCohomology ZModU.{u} ℤ ZModU.{u} k) :=
    (IsZero.iff_id_eq_zero _).2 hid0
  exact (IsZero.iff_id_eq_zero _).2 (by
    rw [← biprod.inr_snd, hmid.eq_of_src biprod.snd 0, comp_zero])

private def simplexSum {ι : Type u} (K : AbstractSimplicialComplex ι) (σ : Finset ι)
    (y : K.Realization) : ℝ :=
  ∑ v ∈ σ, y.1 v

private lemma continuous_simplexSum {ι : Type u} (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    Continuous (simplexSum K σ) := by
  classical
  unfold simplexSum
  refine Finset.induction_on σ continuous_const fun a s has ih ↦ ?_
  have hfn : (fun y : K.Realization ↦ ∑ v ∈ insert a s, y.1 v) =
      fun y ↦ y.1 a + ∑ v ∈ s, y.1 v :=
    funext fun y ↦ Finset.sum_insert has
  rw [hfn]
  exact ((continuous_apply a).comp (continuous_realization_coe K)).add ih

private lemma simplexSum_lt_one_iff {ι : Type u} (K : AbstractSimplicialComplex ι) (σ : Finset ι)
    (y : K.Realization) :
    simplexSum K σ y < 1 ↔ ¬ ((y.1.support : Set ι) ⊆ σ) := by
  classical
  have hnonneg : ∀ v, 0 ≤ y.1 v := Realization.nonneg K y
  have hsum : ∑ v ∈ y.1.support, y.1 v = 1 := Realization.sum_eq_one K y
  have hsplit : ∑ v ∈ y.1.support, y.1 v =
      (∑ v ∈ y.1.support ∩ σ, y.1 v) + ∑ v ∈ y.1.support \ σ, y.1 v :=
    (Finset.sum_inter_add_sum_sdiff y.1.support σ (fun v ↦ y.1 v)).symm
  have hinter : ∑ v ∈ y.1.support ∩ σ, y.1 v = simplexSum K σ y := by
    rw [simplexSum]
    refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right ?_ (fun _ _ ↦ rfl)
    intro v hv
    rw [Finset.mem_sdiff] at hv
    exact Finsupp.notMem_support_iff.mp fun hsup ↦ hv.2 (Finset.mem_inter.mpr ⟨hsup, hv.1⟩)
  have hsub_iff : (y.1.support : Set ι) ⊆ σ ↔ (y.1.support \ σ) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset, Finset.coe_subset]
  rw [hsub_iff, ← Finset.not_nonempty_iff_eq_empty, not_not]
  constructor
  · intro hlt
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ v ∈ y.1.support \ σ, y.1 v = 0 := by rw [hemp, Finset.sum_empty]
    linarith
  · intro ⟨v₀, hv₀⟩
    have hv₀_pos : 0 < y.1 v₀ := Realization.pos_of_mem_support K y (Finset.mem_sdiff.mp hv₀).1
    have hrem : 0 < ∑ v ∈ y.1.support \ σ, y.1 v :=
      Finset.sum_pos' (fun v _ ↦ hnonneg v) ⟨v₀, hv₀, hv₀_pos⟩
    linarith

private lemma realization_finsupp_of_face {ι : Type u} (K : AbstractSimplicialComplex ι)
    {τ : Finset ι} (hτ : τ ∈ K) (F : ι →₀ ℝ) (hnn : ∀ v, 0 ≤ F v)
    (hsupp : F.support ⊆ τ) (hsum : ∑ v ∈ τ, F v = 1) :
    F ∈ (standardGeometricComplex K).space := by
  classical
  have hne : F.support.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h0 : ∑ v ∈ τ, F v = 0 := Finset.sum_eq_zero fun v _ ↦ by
      rw [← Finsupp.notMem_support_iff, hem]
      exact Finset.notMem_empty v
    linarith
  refine mem_realization_iff.mpr ⟨F.support, (K.isRelLowerSet_faces hτ).2 hsupp hne, ?_⟩
  have hFsum : ∑ v ∈ F.support, F v = 1 := by
    rw [← hsum]
    exact Finset.sum_subset hsupp fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv
  have hFeq : ∑ v ∈ F.support, F v • Finsupp.single v (1 : ℝ) = F := by
    ext u
    rw [Finset.sum_apply']
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    split_ifs with hu
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hu).symm
  convert (convex_convexHull ℝ _).sum_mem (fun v _ ↦ hnn v) hFsum fun v hv ↦
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, rfl⟩)) using 1
  exact hFeq.symm

private lemma continuous_to_standardSimplex {ι X : Type*} [TopologicalSpace X] {σ : Finset ι}
    {f : X → StandardSimplex σ} (hf : ∀ v : ι, Continuous fun x ↦ (f x).1 v) :
    Continuous f :=
  continuous_induced_rng.mpr (continuous_pi hf)

private lemma contractibleSpace_openSimplexNhd {ι : Type u} (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} (hσ : σ ∈ K) (hne : σ.Nonempty) :
    ContractibleSpace { y : K.Realization // (1 / 3 : ℝ) < simplexSum K σ y } := by
  classical
  let U : Set K.Realization := { y | (1 / 3 : ℝ) < simplexSum K σ y }
  have hUopen : IsOpen U := isOpen_Ioi.preimage (continuous_simplexSum K σ)
  obtain ⟨v₀, hv₀⟩ := hne
  let baseF : ι →₀ ℝ := Finsupp.single v₀ 1
  have hbase_mem : baseF ∈ (standardGeometricComplex K).space := by
    refine realization_finsupp_of_face K hσ baseF (fun v ↦ by
      by_cases h : v = v₀ <;> simp [baseF, h]) ?_ ?_
    · intro v hv
      simp only [baseF, Finsupp.mem_support_iff, Finsupp.single_apply] at hv
      split_ifs at hv with h
      · exact h ▸ hv₀
      · exact (hv rfl).elim
    · rw [Finset.sum_eq_single v₀ (fun x _ hx ↦ Finsupp.single_eq_of_ne hx)
        (fun h ↦ (h hv₀).elim)]
      exact Finsupp.single_eq_same
  let πfun : K.Realization → ι →₀ ℝ := fun y ↦
    if 0 < simplexSum K σ y then
      Finsupp.onFinset σ (fun v ↦ if v ∈ σ then y.1 v / simplexSum K σ y else 0)
        fun v hv ↦ by
          by_contra hvσ
          simp [hvσ] at hv
    else baseF
  have hπ_apply : ∀ (y : K.Realization), 0 < simplexSum K σ y → ∀ (v : ι),
      (πfun y) v = if v ∈ σ then y.1 v / simplexSum K σ y else 0 := by
    intro y hs v
    simp [πfun, hs]
  let Hfun : unitInterval × U → U := fun p ↦ by
    let t : ℝ := p.1
    let y : K.Realization := p.2.1
    have hy : (1 / 3 : ℝ) < simplexSum K σ y := p.2.2
    have hpos : 0 < simplexSum K σ y := by linarith
    let F : ι →₀ ℝ := (1 - t) • y.1 + t • πfun y
    have hF_mem : F ∈ (standardGeometricComplex K).space := by
      refine realization_finsupp_of_face K (support_mem K y) F ?_ ?_ ?_
      · intro v
        simp only [F, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hπ_apply y hpos v]
        refine add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) (Realization.nonneg K y v)) ?_
        split_ifs
        · exact mul_nonneg p.1.2.1 (div_nonneg (Realization.nonneg K y v) hpos.le)
        · exact mul_nonneg p.1.2.1 le_rfl
      · intro v hv
        rw [Finsupp.mem_support_iff] at hv
        simp only [F, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hπ_apply y hpos v] at hv
        by_contra hns
        have hy0 : y.1 v = 0 := Finsupp.notMem_support_iff.mp hns
        split_ifs at hv <;> simp [hy0] at hv
      · have hy_sum : ∑ v ∈ y.1.support, y.1 v = 1 := Realization.sum_eq_one K y
        have hsumπ : ∑ v ∈ y.1.support, (πfun y) v = 1 := by
          have hsplit := (Finset.sum_inter_add_sum_sdiff y.1.support σ fun v ↦ (πfun y) v).symm
          have hsdiff0 : ∑ v ∈ y.1.support \ σ, (πfun y) v = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by
              have hvσ : v ∉ σ := (Finset.mem_sdiff.mp hv).2
              simp [hπ_apply y hpos v, hvσ]
          have hinter1 : ∑ v ∈ y.1.support ∩ σ, (πfun y) v =
              (∑ v ∈ y.1.support ∩ σ, y.1 v) / simplexSum K σ y := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun v hv ↦ by
              have hvσ : v ∈ σ := (Finset.mem_inter.mp hv).2
              simp [hπ_apply y hpos v, hvσ]
          have hinter2 : ∑ v ∈ y.1.support ∩ σ, y.1 v = simplexSum K σ y := by
            rw [simplexSum]
            refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right ?_ (fun _ _ ↦ rfl)
            intro v hv
            rw [Finset.mem_sdiff] at hv
            exact Finsupp.notMem_support_iff.mp fun hs' ↦ hv.2 (Finset.mem_inter.mpr ⟨hs', hv.1⟩)
          rw [hsplit, hsdiff0, add_zero, hinter1, hinter2, div_self hpos.ne']
        calc ∑ v ∈ y.1.support, F v
            = (1 - t) * (∑ v ∈ y.1.support, y.1 v) + t * (∑ v ∈ y.1.support, (πfun y) v) := by
                simp only [F, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
                  Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (1 - t) * 1 + t * 1 := by rw [hy_sum, hsumπ]
          _ = 1 := by ring
    have hFU : simplexSum K σ ⟨F, hF_mem⟩ > 1 / 3 := by
      have h1 : ∑ v ∈ σ, (πfun y) v = 1 := by
        have hsum : ∑ v ∈ σ, (πfun y) v = ∑ v ∈ σ, y.1 v / simplexSum K σ y :=
          Finset.sum_congr rfl fun v hv ↦ by simp [hπ_apply y hpos v, hv]
        rw [hsum, ← Finset.sum_div, show ∑ v ∈ σ, y.1 v = simplexSum K σ y from rfl,
          div_self hpos.ne']
      have h2 : simplexSum K σ ⟨F, hF_mem⟩ = (1 - t) * simplexSum K σ y + t := by
        simp only [simplexSum, F, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_one]
      rw [h2]
      have hdiff : (1 - t) * simplexSum K σ y + t - 1 / 3 =
          (1 - t) * (simplexSum K σ y - 1 / 3) + t * (2 / 3) := by ring
      rcases eq_or_lt_of_le p.1.2.2 with h1t | h1t
      · rw [show t = (p.1 : ℝ) from rfl, h1t]; norm_num
      · have hpos' : 0 < (1 - t) * (simplexSum K σ y - 1 / 3) + t * (2 / 3) :=
          add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1t) (by linarith))
            (mul_nonneg p.1.2.1 (by norm_num))
        linarith
    exact ⟨⟨F, hF_mem⟩, hFU⟩
  have hH_cont : Continuous Hfun := by
    apply (continuous_prod_subtype_iff_faceInclusion_of_isOpen hUopen).mpr
    intro τ
    let G : unitInterval × ↥(faceInclusion K τ ⁻¹' U) → StandardSimplex τ.1 := fun p ↦ by
      let y : K.Realization := faceInclusion K τ p.2.1
      have hyU : (1 / 3 : ℝ) < simplexSum K σ y := p.2.2
      refine ⟨(Hfun (p.1, ⟨y, hyU⟩)).1.1, ?_⟩
      change _ ∈ convexHull ℝ ((Finset.image (fun v ↦ Finsupp.single v (1 : ℝ)) τ.1 :
        Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))
      rw [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun v ↦ Realization.nonneg K (Hfun (p.1, ⟨y, hyU⟩)).1 v,
        Realization.sum_eq_one K (Hfun (p.1, ⟨y, hyU⟩)).1, ?_⟩
      intro v hv
      rw [Finsupp.mem_support_iff] at hv
      have hpos : 0 < simplexSum K σ y := by linarith
      change ((1 - (p.1 : ℝ)) • y.1 + (p.1 : ℝ) • πfun y) v ≠ 0 at hv
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hπ_apply y hpos v] at hv
      have hsub := StandardSimplex.support_subset p.2.1
      by_contra hnv
      have hy0 : y.1 v = 0 := by
        rw [← Finsupp.notMem_support_iff]
        intro hs
        exact hnv (hsub (by simpa [y, faceInclusion_val] using hs))
      split_ifs at hv <;> simp [hy0] at hv
    have hG_cont : Continuous G := by
      refine continuous_to_standardSimplex fun v ↦ ?_
      have hcy : Continuous fun p : unitInterval × ↥(faceInclusion K τ ⁻¹' U) ↦
          (faceInclusion K τ p.2.1 : ι →₀ ℝ) v :=
        ((continuous_apply v).comp (continuous_realization_coe K)).comp
          ((continuous_faceInclusion K τ).comp (continuous_subtype_val.comp continuous_snd))
      have hcS : Continuous fun p : unitInterval × ↥(faceInclusion K τ ⁻¹' U) ↦
          simplexSum K σ (faceInclusion K τ p.2.1) :=
        (continuous_simplexSum K σ).comp
          ((continuous_faceInclusion K τ).comp (continuous_subtype_val.comp continuous_snd))
      have hSne0 : ∀ p : unitInterval × ↥(faceInclusion K τ ⁻¹' U),
          simplexSum K σ (faceInclusion K τ p.2.1) ≠ 0 := fun p ↦ by
        have := p.2.2; change (1 / 3 : ℝ) < simplexSum K σ _ at this; linarith
      have ht : Continuous fun p : unitInterval × ↥(faceInclusion K τ ⁻¹' U) ↦ (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hfn : Continuous fun p : unitInterval × ↥(faceInclusion K τ ⁻¹' U) ↦
          (1 - (p.1 : ℝ)) * (faceInclusion K τ p.2.1).1 v +
            (p.1 : ℝ) * if v ∈ σ then (faceInclusion K τ p.2.1).1 v /
              simplexSum K σ (faceInclusion K τ p.2.1) else 0 := by
        by_cases hvσ : v ∈ σ
        · simp only [hvσ, ↓reduceIte]
          exact (((continuous_const (y := (1 : ℝ))).sub ht).mul hcy).add
            (ht.mul (hcy.div hcS hSne0))
        · simp only [hvσ, ↓reduceIte]
          exact (((continuous_const (y := (1 : ℝ))).sub ht).mul hcy).add
            (ht.mul (continuous_const (y := (0 : ℝ))))
      refine hfn.congr fun p ↦ ?_
      have hyU : (1 / 3 : ℝ) < simplexSum K σ (faceInclusion K τ p.2.1) := p.2.2
      have hpos : 0 < simplexSum K σ (faceInclusion K τ p.2.1) := by linarith
      simp [G, Hfun, hπ_apply (faceInclusion K τ p.2.1) hpos v]
    refine Continuous.subtype_mk
      (((continuous_faceInclusion K τ).comp hG_cont).congr fun p ↦ ?_) _
    apply Subtype.ext
    simp [G, Hfun, faceInclusion_val]
  let πU : C(U, StandardSimplex σ) :=
    { toFun := fun y ↦ ⟨πfun y.1, by
        change _ ∈ convexHull ℝ ((Finset.image (fun v ↦ Finsupp.single v (1 : ℝ)) σ :
          Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))
        rw [Finset.coe_image, mem_standardSimplex_iff]
        have hy := y.2; change (1 / 3 : ℝ) < _ at hy
        have hpos : 0 < simplexSum K σ y.1 := by linarith
        refine ⟨fun v ↦ ?_, ?_, ?_⟩
        · rw [hπ_apply y.1 hpos v]
          split_ifs
          · exact div_nonneg (Realization.nonneg K y.1 v) hpos.le
          · exact le_rfl
        · have h1 : ∑ v ∈ σ, (πfun y.1) v = 1 := by
            have hsum : ∑ v ∈ σ, (πfun y.1) v = ∑ v ∈ σ, y.1.1 v / simplexSum K σ y.1 :=
              Finset.sum_congr rfl fun v hv ↦ by simp [hπ_apply y.1 hpos v, hv]
            rw [hsum, ← Finset.sum_div, show ∑ v ∈ σ, y.1.1 v = simplexSum K σ y.1 from rfl,
              div_self hpos.ne']
          rw [← h1]
          exact Finset.sum_subset (fun v hv ↦ by
            rw [Finsupp.mem_support_iff, hπ_apply y.1 hpos v] at hv
            by_contra hvσ; simp [hvσ] at hv) fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv
        · intro v hv
          rw [Finsupp.mem_support_iff, hπ_apply y.1 hpos v] at hv
          by_contra hvσ; simp [hvσ] at hv⟩
      continuous_toFun := by
        refine continuous_to_standardSimplex fun v ↦ ?_
        have hcy : Continuous fun y : U ↦ y.1.1 v :=
          ((continuous_apply v).comp (continuous_realization_coe K)).comp continuous_subtype_val
        have hcS : Continuous fun y : U ↦ simplexSum K σ y.1 :=
          (continuous_simplexSum K σ).comp continuous_subtype_val
        have hSne0 : ∀ y : U, simplexSum K σ y.1 ≠ 0 := fun y ↦ by
          have := y.2; change (1 / 3 : ℝ) < _ at this; linarith
        by_cases hvσ : v ∈ σ
        · exact (hcy.div hcS hSne0).congr fun y ↦ by
            have hy := y.2; change (1 / 3 : ℝ) < _ at hy
            rw [hπ_apply y.1 (by linarith) v]
            simp [hvσ]
        · exact (continuous_const (y := (0 : ℝ))).congr fun y ↦ by
            have hy := y.2; change (1 / 3 : ℝ) < _ at hy
            rw [hπ_apply y.1 (by linarith) v]
            simp [hvσ] }
  have hmem_incS : ∀ z : StandardSimplex σ, faceInclusion K ⟨σ, hσ⟩ z ∈ U := fun z ↦ by
    have hsum : simplexSum K σ (faceInclusion K ⟨σ, hσ⟩ z) = 1 := by
      simp only [simplexSum, faceInclusion_val]
      calc ∑ v ∈ σ, z.1 v
          = ∑ v ∈ z.1.support, z.1 v :=
            (Finset.sum_subset (StandardSimplex.support_subset z) fun v _ hv ↦
              Finsupp.notMem_support_iff.mp hv).symm
        _ = 1 := StandardSimplex.sum_eq_one z
    change (1 / 3 : ℝ) < _
    linarith
  let incS : C(StandardSimplex σ, U) :=
    { toFun := fun z ↦ ⟨faceInclusion K ⟨σ, hσ⟩ z, hmem_incS z⟩
      continuous_toFun := (continuous_faceInclusion K ⟨σ, hσ⟩).subtype_mk hmem_incS }
  have h1 : ContinuousMap.Homotopic (ContinuousMap.id U) (incS.comp πU) := by
    refine ⟨{ toContinuousMap := ⟨Hfun, hH_cont⟩
              map_zero_left := fun y ↦ Subtype.ext (Subtype.ext (by
                ext v
                dsimp [Hfun]
                simp))
              map_one_left := fun y ↦ Subtype.ext (Subtype.ext (by
                ext v
                dsimp [Hfun, incS, πU]
                simp)) }⟩
  have hconv : Convex ℝ
      (convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))) :=
    convex_convexHull ℝ _
  let x₀ : StandardSimplex σ :=
    ⟨baseF, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v₀, hv₀, rfl⟩))⟩
  have hx₀ : ContinuousMap.Homotopic (ContinuousMap.id (StandardSimplex σ))
      (ContinuousMap.const (StandardSimplex σ) x₀) :=
    ⟨{ toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • x₀.1,
        hconv p.2.2 x₀.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)⟩
       continuous_toFun := by
         refine continuous_to_standardSimplex fun v ↦ ?_
         have hcoe : Continuous fun x : StandardSimplex σ ↦ (x.1 : ι → ℝ) :=
           continuous_induced_dom
         have hx : Continuous fun p : unitInterval × StandardSimplex σ ↦ p.2.1 v :=
           ((continuous_apply v).comp hcoe).comp continuous_snd
         have ht : Continuous fun p : unitInterval × StandardSimplex σ ↦ (p.1 : ℝ) :=
           continuous_subtype_val.comp continuous_fst
         exact (((continuous_const (y := (1 : ℝ))).sub ht).mul hx).add
           (ht.mul (continuous_const (y := x₀.1 v))) |>.congr fun p ↦ by
           simp [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
       map_zero_left := fun x ↦ Subtype.ext (by simp)
       map_one_left := fun x ↦ Subtype.ext (by simp) }⟩
  have hnull : ContinuousMap.Homotopic (incS.comp πU) (ContinuousMap.const U (incS x₀)) :=
    (ContinuousMap.Homotopic.refl incS).comp (hx₀.comp (ContinuousMap.Homotopic.refl πU))
  exact (contractible_iff_id_nullhomotopic U).mpr ⟨incS x₀, h1.trans hnull⟩

private lemma mem_combBall_of_simplexSum_pos {ι : Type u} {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} {y : K.Realization} (hy : 0 < simplexSum K σ y) :
    y.1.support ∈ K.combBall σ := by
  classical
  have hsup : y.1.support ∈ K := support_mem K y
  refine mem_combBall_iff.mpr ⟨hsup, y.1.support, hsup, Subset.rfl, ?_⟩
  by_contra hnone
  push Not at hnone
  have h0 : simplexSum K σ y = 0 := Finset.sum_eq_zero fun v hv ↦ by
    by_contra hne
    exact hnone v (Finsupp.mem_support_iff.mpr hne) hv
  linarith

private def interHomotopyEquivMetricSphere {ι : Type u} (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} :
    ContinuousMap.HomotopyEquiv
      { y : K.Realization // (1 / 3 : ℝ) < simplexSum K σ y ∧ simplexSum K σ y < 1 }
      (K.metricSphere σ) := by
  classical
  let W : Set K.Realization := { y | (1 / 3 : ℝ) < simplexSum K σ y ∧ simplexSum K σ y < 1 }
  have hWopen : IsOpen W :=
    (isOpen_Ioi.preimage (continuous_simplexSum K σ)).inter
      (isOpen_Iio.preimage (continuous_simplexSum K σ))
  let rFinsupp : W → ι →₀ ℝ := fun y ↦
    let s := simplexSum K σ y.1
    Finsupp.onFinset y.1.1.support
      (fun v ↦ (if v ∈ σ then 1 / (2 * s) else 1 / (2 * (1 - s))) * y.1.1 v)
      fun v hv ↦ by
        by_contra hnv
        have hy0 : y.1.1 v = 0 := Finsupp.notMem_support_iff.mp hnv
        simp [hy0] at hv
  have hrFinsupp_apply : ∀ (y : W) (v : ι),
      rFinsupp y v = (if v ∈ σ then 1 / (2 * simplexSum K σ y.1)
        else 1 / (2 * (1 - simplexSum K σ y.1))) * y.1.1 v := fun _ _ ↦ rfl
  have hrFinsupp_mem : ∀ y : W, rFinsupp y ∈ (standardGeometricComplex K).space := by
    intro y
    let s := simplexSum K σ y.1
    have hs1 : (1 / 3 : ℝ) < s := y.2.1
    have hs2 : s < 1 := y.2.2
    refine realization_finsupp_of_face K (support_mem K y.1) (rFinsupp y) ?_ ?_ ?_
    · intro v
      rw [hrFinsupp_apply]
      refine mul_nonneg ?_ (Realization.nonneg K y.1 v)
      split_ifs <;> positivity
    · intro v hv
      rw [Finsupp.mem_support_iff, hrFinsupp_apply] at hv
      by_contra hnv
      have hy0 : y.1.1 v = 0 := Finsupp.notMem_support_iff.mp hnv
      simp [hy0] at hv
    · have hsplit := (Finset.sum_inter_add_sum_sdiff y.1.1.support σ fun v ↦ rFinsupp y v).symm
      have hinter : ∑ v ∈ y.1.1.support ∩ σ, rFinsupp y v = 1 / 2 := by
        have h1 : ∑ v ∈ y.1.1.support ∩ σ, rFinsupp y v =
            (1 / (2 * s)) * ∑ v ∈ y.1.1.support ∩ σ, y.1.1 v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v hv ↦ by
            rw [hrFinsupp_apply]
            simp [(Finset.mem_inter.mp hv).2, s]
        have h2 : ∑ v ∈ y.1.1.support ∩ σ, y.1.1 v = s := by
          rw [show s = simplexSum K σ y.1 from rfl, simplexSum]
          refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right ?_ (fun _ _ ↦ rfl)
          intro v hv
          rw [Finset.mem_sdiff] at hv
          exact Finsupp.notMem_support_iff.mp fun hs' ↦ hv.2 (Finset.mem_inter.mpr ⟨hs', hv.1⟩)
        rw [h1, h2]
        field_simp
      have hsdiff : ∑ v ∈ y.1.1.support \ σ, rFinsupp y v = 1 / 2 := by
        have h1 : ∑ v ∈ y.1.1.support \ σ, rFinsupp y v =
            (1 / (2 * (1 - s))) * ∑ v ∈ y.1.1.support \ σ, y.1.1 v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v hv ↦ by
            rw [hrFinsupp_apply]
            simp [(Finset.mem_sdiff.mp hv).2, s]
        have h2 : ∑ v ∈ y.1.1.support ∩ σ, y.1.1 v + ∑ v ∈ y.1.1.support \ σ, y.1.1 v = 1 := by
          rw [Finset.sum_inter_add_sum_sdiff]
          exact Realization.sum_eq_one K y.1
        have h3 : ∑ v ∈ y.1.1.support ∩ σ, y.1.1 v = s := by
          rw [show s = simplexSum K σ y.1 from rfl, simplexSum]
          refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right ?_ (fun _ _ ↦ rfl)
          intro v hv
          rw [Finset.mem_sdiff] at hv
          exact Finsupp.notMem_support_iff.mp fun hs' ↦ hv.2 (Finset.mem_inter.mpr ⟨hs', hv.1⟩)
        have h4 : ∑ v ∈ y.1.1.support \ σ, y.1.1 v = 1 - s := by linarith
        rw [h1, h4]
        field_simp
      linarith
  have hr_combBall : ∀ y : W, (⟨rFinsupp y, hrFinsupp_mem y⟩ : K.Realization).1.support ∈
      K.combBall σ := by
    intro y
    have hs1 : (1 / 3 : ℝ) < simplexSum K σ y.1 := y.2.1
    have hsub : (⟨rFinsupp y, hrFinsupp_mem y⟩ : K.Realization).1.support ⊆ y.1.1.support := by
      intro v hv
      rw [Finsupp.mem_support_iff] at hv
      by_contra hnv
      have hy0 : y.1.1 v = 0 := Finsupp.notMem_support_iff.mp hnv
      simp [rFinsupp, hy0] at hv
    have hne : (⟨rFinsupp y, hrFinsupp_mem y⟩ : K.Realization).1.support.Nonempty :=
      K.isRelLowerSet_faces.prop_of_mem (support_mem K ⟨rFinsupp y, hrFinsupp_mem y⟩)
    exact (K.combBall σ).isRelLowerSet_faces.mem_of_le
      (mem_combBall_of_simplexSum_pos (by linarith : 0 < simplexSum K σ y.1)) hsub hne
  let eTop := (K.combBall σ).topRealizationHomeomorph (K.combBall_le σ)
  let rPoint : W → K.metricSphere σ := fun y ↦
    ⟨eTop.symm ⟨⟨rFinsupp y, hrFinsupp_mem y⟩, hr_combBall y⟩, by
      have hs1 : (1 / 3 : ℝ) < simplexSum K σ y.1 := y.2.1
      have hsumσ : ∑ v ∈ σ, (rFinsupp y) v = 1 / 2 := by
        have h1 : ∑ v ∈ σ, rFinsupp y v =
            (1 / (2 * simplexSum K σ y.1)) * ∑ v ∈ σ, y.1.1 v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v hv ↦ by rw [hrFinsupp_apply]; simp [hv]
        rw [h1, show ∑ v ∈ σ, y.1.1 v = simplexSum K σ y.1 from rfl]
        field_simp
      have hcon :
          ∑ v ∈ σ, ((eTop.symm ⟨⟨rFinsupp y, hrFinsupp_mem y⟩, hr_combBall y⟩).1.1 v) =
            ∑ v ∈ σ, rFinsupp y v :=
        Finset.sum_congr rfl fun v _ ↦ congrFun
          (PreAbstractSimplicialComplex.topRealizationHomeomorph_symm_val
            (K.combBall σ) (K.combBall_le σ) ⟨⟨rFinsupp y, hrFinsupp_mem y⟩, hr_combBall y⟩) v
      change ∑ v ∈ σ, _ = (1 / 2 : ℝ)
      exact hcon.trans hsumσ⟩
  have hr_cont : Continuous rPoint := by
    refine Continuous.subtype_mk (eTop.symm.continuous.comp ?_) _
    refine Continuous.subtype_mk ?_ _
    let f : Unit × W → K.Realization := fun p ↦ ⟨rFinsupp p.2, hrFinsupp_mem p.2⟩
    have hprod : Continuous f := by
      rw [continuous_prod_subtype_iff_faceInclusion_of_isOpen hWopen]
      intro τ
      let G : Unit × ↥(faceInclusion K τ ⁻¹' W) → StandardSimplex τ.1 := fun p ↦
        ⟨rFinsupp ⟨faceInclusion K τ p.2.1, p.2.2⟩, by
          change _ ∈ convexHull ℝ ((Finset.image (fun v ↦ Finsupp.single v (1 : ℝ)) τ.1 :
            Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))
          rw [Finset.coe_image, mem_standardSimplex_iff]
          let y : W := ⟨faceInclusion K τ p.2.1, p.2.2⟩
          refine ⟨fun v ↦ Realization.nonneg K ⟨rFinsupp y, hrFinsupp_mem y⟩ v,
            Realization.sum_eq_one K ⟨rFinsupp y, hrFinsupp_mem y⟩, fun v hv ↦ ?_⟩
          rw [Finsupp.mem_support_iff, hrFinsupp_apply] at hv
          have hsub := StandardSimplex.support_subset p.2.1
          by_contra hnv
          have hy0 : p.2.1.1 v = 0 :=
            Finsupp.notMem_support_iff.mp fun hs ↦ hnv (hsub hs)
          simp [faceInclusion_val, hy0] at hv⟩
      have hG_cont : Continuous G := by
        refine continuous_to_standardSimplex fun v ↦ ?_
        have hcy : Continuous fun p : Unit × ↥(faceInclusion K τ ⁻¹' W) ↦
            (faceInclusion K τ p.2.1 : ι →₀ ℝ) v :=
          ((continuous_apply v).comp (continuous_realization_coe K)).comp
            ((continuous_faceInclusion K τ).comp (continuous_subtype_val.comp continuous_snd))
        have hcS : Continuous fun p : Unit × ↥(faceInclusion K τ ⁻¹' W) ↦
            simplexSum K σ (faceInclusion K τ p.2.1) :=
          (continuous_simplexSum K σ).comp
            ((continuous_faceInclusion K τ).comp (continuous_subtype_val.comp continuous_snd))
        have h2s : ∀ p : Unit × ↥(faceInclusion K τ ⁻¹' W),
            2 * simplexSum K σ (faceInclusion K τ p.2.1) ≠ 0 := fun p ↦ by
          have := p.2.2.1; change (1 / 3 : ℝ) < _ at this; linarith
        have h21s : ∀ p : Unit × ↥(faceInclusion K τ ⁻¹' W),
            2 * (1 - simplexSum K σ (faceInclusion K τ p.2.1)) ≠ 0 := fun p ↦ by
          have := p.2.2.2; change _ < (1 : ℝ) at this; linarith
        by_cases hvσ : v ∈ σ
        · exact (((continuous_const (y := (1 : ℝ))).div (continuous_const.mul hcS) h2s).mul
            hcy).congr fun p ↦ by
            change (1 / (2 * simplexSum K σ (faceInclusion K τ p.2.1))) *
              (faceInclusion K τ p.2.1).1 v = _
            dsimp [G]
            rw [hrFinsupp_apply]
            simp only [hvσ, ↓reduceIte]
        · exact (((continuous_const (y := (1 : ℝ))).div
            (continuous_const.mul (continuous_const.sub hcS)) h21s).mul hcy).congr fun p ↦ by
            change (1 / (2 * (1 - simplexSum K σ (faceInclusion K τ p.2.1)))) *
              (faceInclusion K τ p.2.1).1 v = _
            dsimp [G]
            rw [hrFinsupp_apply]
            simp only [hvσ, ↓reduceIte]
      exact ((continuous_faceInclusion K τ).comp hG_cont).congr fun p ↦ by
        apply Subtype.ext; simp [G, f, faceInclusion_val]
    exact hprod.comp ((continuous_const (y := ())).prodMk continuous_id)
  let rMap : C(W, K.metricSphere σ) := ⟨rPoint, hr_cont⟩
  have hmem_invMap : ∀ x : K.metricSphere σ, (eTop x.1).1 ∈ W := fun x ↦ by
    have hsum : simplexSum K σ (eTop x.1).1 = 1 / 2 := by
      simp only [simplexSum, eTop, PreAbstractSimplicialComplex.topRealizationHomeomorph_val]
      exact x.2
    change (1 / 3 : ℝ) < _ ∧ _ < (1 : ℝ)
    constructor <;> linarith
  let invMap : C(K.metricSphere σ, W) :=
    { toFun := fun x ↦ ⟨(eTop x.1).1, hmem_invMap x⟩
      continuous_toFun :=
        (continuous_subtype_val.comp (eTop.continuous.comp continuous_subtype_val)).subtype_mk
          hmem_invMap }
  let Hfun : unitInterval × W → W := fun p ↦ by
    let t : ℝ := p.1
    let y : W := p.2
    let F : ι →₀ ℝ := (1 - t) • y.1.1 + t • (rFinsupp y)
    have hF_mem : F ∈ (standardGeometricComplex K).space := by
      refine realization_finsupp_of_face K (support_mem K y.1) F ?_ ?_ ?_
      · intro v
        simp only [F, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) (Realization.nonneg K y.1 v))
          (mul_nonneg p.1.2.1 (Realization.nonneg K ⟨rFinsupp y, hrFinsupp_mem y⟩ v))
      · intro v hv
        rw [Finsupp.mem_support_iff] at hv
        simp only [F, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hrFinsupp_apply] at hv
        by_contra hnv
        have hy0 : y.1.1 v = 0 := Finsupp.notMem_support_iff.mp hnv
        simp [hy0] at hv
      · have hy_sum : ∑ v ∈ y.1.1.support, y.1.1 v = 1 := Realization.sum_eq_one K y.1
        have hsum_r : ∑ v ∈ y.1.1.support, rFinsupp y v = 1 := by
          rw [← Realization.sum_eq_one K ⟨rFinsupp y, hrFinsupp_mem y⟩]
          refine (Finset.sum_subset (fun v hv ↦ by
            rw [Finsupp.mem_support_iff] at hv
            by_contra hnv
            have hy0 : y.1.1 v = 0 := Finsupp.notMem_support_iff.mp hnv
            simp [rFinsupp, hy0] at hv) fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv).symm
        calc ∑ v ∈ y.1.1.support, F v
            = (1 - t) * (∑ v ∈ y.1.1.support, y.1.1 v) +
                t * (∑ v ∈ y.1.1.support, rFinsupp y v) := by
                simp only [F, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
                  Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (1 - t) * 1 + t * 1 := by rw [hy_sum, hsum_r]
          _ = 1 := by ring
    have hFW : (1 / 3 : ℝ) < simplexSum K σ ⟨F, hF_mem⟩ ∧
        simplexSum K σ ⟨F, hF_mem⟩ < 1 := by
      have hs1 : (1 / 3 : ℝ) < simplexSum K σ y.1 := y.2.1
      have hs2 : simplexSum K σ y.1 < 1 := y.2.2
      have hsum_r : ∑ v ∈ σ, rFinsupp y v = 1 / 2 := by
        have h1 : ∑ v ∈ σ, rFinsupp y v =
            (1 / (2 * simplexSum K σ y.1)) * ∑ v ∈ σ, y.1.1 v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v hv ↦ by rw [hrFinsupp_apply]; simp [hv]
        rw [h1, show ∑ v ∈ σ, y.1.1 v = simplexSum K σ y.1 from rfl]
        field_simp
      have hsum_F : simplexSum K σ ⟨F, hF_mem⟩ = (1 - t) * simplexSum K σ y.1 + t * (1 / 2) := by
        simp only [simplexSum, F, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hsum_r]
      rw [hsum_F]
      have hdiff1 : (1 - t) * simplexSum K σ y.1 + t * (1 / 2) - 1 / 3 =
          (1 - t) * (simplexSum K σ y.1 - 1 / 3) + t * (1 / 6) := by ring
      have hdiff2 : 1 - ((1 - t) * simplexSum K σ y.1 + t * (1 / 2)) =
          (1 - t) * (1 - simplexSum K σ y.1) + t * (1 / 2) := by ring
      constructor
      · rcases eq_or_lt_of_le p.1.2.2 with h1t | h1t
        · rw [show t = (p.1 : ℝ) from rfl, h1t]; norm_num
        · have hpos' : 0 < (1 - t) * (simplexSum K σ y.1 - 1 / 3) + t * (1 / 6) :=
            add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1t) (by linarith))
              (mul_nonneg p.1.2.1 (by norm_num))
          linarith
      · rcases eq_or_lt_of_le p.1.2.2 with h1t | h1t
        · rw [show t = (p.1 : ℝ) from rfl, h1t]; norm_num
        · have hpos' : 0 < (1 - t) * (1 - simplexSum K σ y.1) + t * (1 / 2) :=
            add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1t) (by linarith))
              (mul_nonneg p.1.2.1 (by norm_num))
          linarith
    exact ⟨⟨F, hF_mem⟩, hFW⟩
  have hH_cont : Continuous Hfun := by
    apply (continuous_prod_subtype_iff_faceInclusion_of_isOpen hWopen).mpr
    intro τ
    let G : unitInterval × ↥(faceInclusion K τ ⁻¹' W) → StandardSimplex τ.1 := fun p ↦
      ⟨(Hfun (p.1, ⟨faceInclusion K τ p.2.1, p.2.2⟩)).1.1, by
        change _ ∈ convexHull ℝ ((Finset.image (fun v ↦ Finsupp.single v (1 : ℝ)) τ.1 :
          Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))
        rw [Finset.coe_image, mem_standardSimplex_iff]
        let y : W := ⟨faceInclusion K τ p.2.1, p.2.2⟩
        refine ⟨fun v ↦ Realization.nonneg K (Hfun (p.1, y)).1 v,
          Realization.sum_eq_one K (Hfun (p.1, y)).1, fun v hv ↦ ?_⟩
        rw [Finsupp.mem_support_iff] at hv
        change ((1 - (p.1 : ℝ)) • y.1.1 + (p.1 : ℝ) • rFinsupp y) v ≠ 0 at hv
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hrFinsupp_apply] at hv
        have hsub := StandardSimplex.support_subset p.2.1
        by_contra hnv
        have hy0 : y.1.1 v = 0 := by
          rw [← Finsupp.notMem_support_iff]
          intro hs
          exact hnv (hsub (by simpa [y, faceInclusion_val] using hs))
        simp [hy0] at hv⟩
    have hG_cont : Continuous G := by
      refine continuous_to_standardSimplex fun v ↦ ?_
      have hcy : Continuous fun p : unitInterval × ↥(faceInclusion K τ ⁻¹' W) ↦
          (faceInclusion K τ p.2.1 : ι →₀ ℝ) v :=
        ((continuous_apply v).comp (continuous_realization_coe K)).comp
          ((continuous_faceInclusion K τ).comp (continuous_subtype_val.comp continuous_snd))
      have hcS : Continuous fun p : unitInterval × ↥(faceInclusion K τ ⁻¹' W) ↦
          simplexSum K σ (faceInclusion K τ p.2.1) :=
        (continuous_simplexSum K σ).comp
          ((continuous_faceInclusion K τ).comp (continuous_subtype_val.comp continuous_snd))
      have h2s' : ∀ p : unitInterval × ↥(faceInclusion K τ ⁻¹' W),
          2 * simplexSum K σ (faceInclusion K τ p.2.1) ≠ 0 := fun p ↦ by
        have := p.2.2.1; change (1 / 3 : ℝ) < _ at this; linarith
      have h21s' : ∀ p : unitInterval × ↥(faceInclusion K τ ⁻¹' W),
          2 * (1 - simplexSum K σ (faceInclusion K τ p.2.1)) ≠ 0 := fun p ↦ by
        have := p.2.2.2; change _ < (1 : ℝ) at this; linarith
      have ht : Continuous fun p : unitInterval × ↥(faceInclusion K τ ⁻¹' W) ↦ (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hcoef : Continuous fun p : unitInterval × ↥(faceInclusion K τ ⁻¹' W) ↦
          if v ∈ σ then 1 / (2 * simplexSum K σ (faceInclusion K τ p.2.1))
          else 1 / (2 * (1 - simplexSum K σ (faceInclusion K τ p.2.1))) := by
        by_cases hvσ : v ∈ σ
        · simp only [hvσ, ↓reduceIte]
          exact (continuous_const (y := (1 : ℝ))).div (continuous_const.mul hcS) h2s'
        · simp only [hvσ, ↓reduceIte]
          exact (continuous_const (y := (1 : ℝ))).div
            (continuous_const.mul (continuous_const.sub hcS)) h21s'
      exact ((((continuous_const (y := (1 : ℝ))).sub ht).mul hcy).add
        (ht.mul (hcoef.mul hcy))).congr fun p ↦ by
        dsimp [G, Hfun]
        rw [hrFinsupp_apply]
    exact Continuous.subtype_mk
      (((continuous_faceInclusion K τ).comp hG_cont).congr fun p ↦ by
        apply Subtype.ext; simp [G, Hfun, faceInclusion_val]) _
  refine
    { toFun := rMap
      invFun := invMap
      left_inv := ⟨ContinuousMap.Homotopy.symm {
        toContinuousMap := ⟨Hfun, hH_cont⟩
        map_zero_left := fun y ↦ Subtype.ext (Subtype.ext (by
          ext v
          dsimp [Hfun]
          simp))
        map_one_left := fun y ↦ Subtype.ext (Subtype.ext (by
          ext v
          have h1 : ((eTop (rPoint y).1).1.1 : ι → ℝ) v = ((rPoint y).1.1 : ι → ℝ) v :=
            congrFun (PreAbstractSimplicialComplex.topRealizationHomeomorph_val
              (K.combBall σ) (K.combBall_le σ) (rPoint y).1) v
          have h2 : ((rPoint y).1.1 : ι → ℝ) v = rFinsupp y v :=
            congrFun (PreAbstractSimplicialComplex.topRealizationHomeomorph_symm_val
              (K.combBall σ) (K.combBall_le σ) _) v
          dsimp [Hfun]
          rw [sub_self, zero_mul, zero_add, one_mul]
          exact (h1.trans h2).symm)) }⟩
      right_inv := ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun x ↦ by
        apply metricSphere_ext; intro v
        have hS : simplexSum K σ (eTop x.1).1 = 1 / 2 := by
          simp only [simplexSum, eTop, PreAbstractSimplicialComplex.topRealizationHomeomorph_val]
          exact x.2
        have hsub_val :
            ((rPoint ⟨(eTop x.1).1, invMap.toFun x |>.2⟩).1.1 : ι → ℝ) v =
              (rFinsupp ⟨(eTop x.1).1, invMap.toFun x |>.2⟩) v :=
          congrFun (PreAbstractSimplicialComplex.topRealizationHomeomorph_symm_val
            (K.combBall σ) (K.combBall_le σ) _) v
        have he_val : ((eTop x.1).1.1 : ι → ℝ) v = (x.1.1 : ι → ℝ) v :=
          congrFun (PreAbstractSimplicialComplex.topRealizationHomeomorph_val
            (K.combBall σ) (K.combBall_le σ) x.1) v
        change ((rPoint ⟨(eTop x.1).1, _⟩).1.1 : ι → ℝ) v = (x.1.1 : ι → ℝ) v
        rw [hsub_val, hrFinsupp_apply, hS, he_val]
        split_ifs <;> norm_num)⟩ }

/-- **Mayer–Vietoris complement bound**: if `|K|` has integral cohomological dimension `≤ n` and the
metric `1/2`-sphere `K.metricSphere σ` of a nonempty face `σ ∈ K` has cohomological dimension
`≤ n - 1`, then `|K| \ |σ|` has cohomological dimension `≤ n`. -/
theorem hasCohomDimLE_compl_simplex_of_hasCohomDimLE_metricSphere {ι : Type u}
    (K : AbstractSimplicialComplex ι) {σ : Finset ι} (hσ : σ ∈ K) (hne : σ.Nonempty) {n : ℕ}
    (hK : (TopCat.of K.Realization).HasCohomDimLE n)
    (hS : (TopCat.of (K.metricSphere σ)).HasCohomDimLE (n - 1)) :
    (TopCat.of { y : K.Realization | ¬ ((y.1.support : Set ι) ⊆ σ) }).HasCohomDimLE n := by
  let U : Set K.Realization := { y | (1 / 3 : ℝ) < simplexSum K σ y }
  let V : Set K.Realization := { y | simplexSum K σ y < 1 }
  have hUopen : IsOpen U := isOpen_Ioi.preimage (continuous_simplexSum K σ)
  have hVopen : IsOpen V := isOpen_Iio.preimage (continuous_simplexSum K σ)
  have hUV : U ∪ V = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, U, V]
    rcases lt_or_ge (simplexSum K σ y) 1 with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
  have hVeq : V = { y : K.Realization | ¬ ((y.1.support : Set ι) ⊆ σ) } := by
    ext y; exact simplexSum_lt_one_iff K σ y
  have hU_contr : ContractibleSpace U := contractibleSpace_openSimplexNhd K hσ hne
  have hUdim : (TopCat.of U).HasCohomDimLE 0 :=
    @TopCat.hasCohomDimLE_of_contractibleSpace (TopCat.of U) hU_contr
  have hInter : ContinuousMap.HomotopyEquiv ↥(U ∩ V) (K.metricSphere σ) :=
    (Homeomorph.setCongr (rfl : U ∩ V =
      { y : K.Realization | (1 / 3 : ℝ) < simplexSum K σ y ∧
        simplexSum K σ y < 1 })).toHomotopyEquiv.trans
      (interHomotopyEquivMetricSphere K)
  have hUVdim : (TopCat.of ↥(U ∩ V)).HasCohomDimLE (n - 1) :=
    TopCat.HasCohomDimLE.of_homotopyEquiv hInter hS
  have hVdim : (TopCat.of V).HasCohomDimLE n :=
    hasCohomDimLE_mayerVietoris_right (Z := TopCat.of K.Realization) (U := U) (V := V)
      hUopen hVopen hUV hK hUdim hUVdim
  exact hVdim.of_homeomorph (Homeomorph.setCongr hVeq.symm)

end ComplementCohomDim

end AbstractSimplicialComplex
