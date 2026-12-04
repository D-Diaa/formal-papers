module

public import PaperLib.AlgebraicTopology.SimplicialComplex.LowerLink
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Simplicial Euler Characteristic Transform, Lower-Link Jumps, and Lipschitz Stability

Develops the combinatorial Euler characteristic transform (ECT) of finite simplicial precomplexes
equipped with vertex maps into a real inner product space `E`:

1. Directional simplex entry times `PaperLib.PreAbstractSimplicialComplex.entryTime`, induced
   sublevel precomplexes `PaperLib.PreAbstractSimplicialComplex.sublevelComplex`, and the Euler
   characteristic transform `PaperLib.PreAbstractSimplicialComplex.eulerCharTransform`, together
   with its alternating simplex-indicator expansion and relabeling invariance.
2. Piecewise-linear Morse jump formula
   (`PaperLib.PreAbstractSimplicialComplex.eulerCharTransform_jump_eq_one_sub_lowerLink`)
   expressing the directional jump across an isolated vertex height via `1 - χ(lowerLink)`.
3. Directional `L¹(ℝ)` curve distance `PaperLib.PreAbstractSimplicialComplex.eccDist` and spherical
   surface integral distance `PaperLib.PreAbstractSimplicialComplex.ectDist`, proving full Bochner
   integrability, pseudometric axioms, metric faithfulness (`ectDist = 0` iff equality of
   `eulerCharTransform` across `S(E) × ℝ`), and explicit Lipschitz perturbation stability in terms
   of vertex star multiplicities and the unit-sphere surface area.

## Main declarations

- `PaperLib.PreAbstractSimplicialComplex.entryTime`,
  `PaperLib.PreAbstractSimplicialComplex.sublevelComplex`,
  `PaperLib.PreAbstractSimplicialComplex.eulerCharTransform`,
  `PaperLib.PreAbstractSimplicialComplex.eulerCharTransform_eq_sum_ite`,
  `PaperLib.PreAbstractSimplicialComplex.cast_eulerCharTransform_eq_sum_ite`.
- `PaperLib.PreAbstractSimplicialComplex.eulerCharTransform_map_of_injOn`,
  `PaperLib.PreAbstractSimplicialComplex.eulerCharTransform_jump_eq_one_sub_lowerLink`.
- `PaperLib.PreAbstractSimplicialComplex.eccDist`,
  `PaperLib.PreAbstractSimplicialComplex.ectDist`,
  `PaperLib.PreAbstractSimplicialComplex.ectDist_self`,
  `PaperLib.PreAbstractSimplicialComplex.ectDist_comm`,
  `PaperLib.PreAbstractSimplicialComplex.ectDist_nonneg`,
  `PaperLib.PreAbstractSimplicialComplex.ectDist_triangle`,
  `PaperLib.PreAbstractSimplicialComplex.ectDist_eq_zero_iff`.
- `PaperLib.PreAbstractSimplicialComplex.vertexStarCard`,
  `PaperLib.PreAbstractSimplicialComplex.maxVertexStarCard`,
  `PaperLib.PreAbstractSimplicialComplex.sphereHalfArea`,
  `PaperLib.PreAbstractSimplicialComplex.lipschitzWith_eccDist`,
  `PaperLib.PreAbstractSimplicialComplex.eccDist_le_sum_star_mul_norm_sub`,
  `PaperLib.PreAbstractSimplicialComplex.ectDist_le_two_mul_star_mul_sphere_sum_norm_sub`.
- `PaperLib.PreAbstractSimplicialComplex.eulerCharTransform_simplex_pair_eq_min_indicator`,
  `PaperLib.PreAbstractSimplicialComplex.eulerCharTransform_edge_fin_two_eq_min_indicator`.
-/

public section

noncomputable section

open MeasureTheory Metric Set PreAbstractSimplicialComplex
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.PreAbstractSimplicialComplex

/-! ### 1. Simplex Entry Times, Sublevel Precomplexes, and the Euler Characteristic Transform -/

section Transform

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Entry time `t_ν(σ) = max_{u ∈ σ} ⟪x u, ν⟫` of a nonempty finite vertex set `σ` in direction
`ν` under the vertex coordinate map `x : ι → E`. -/
def entryTime (x : ι → E) (ν : E) (σ : Finset ι) (hσ : σ.Nonempty) : ℝ :=
  σ.sup' hσ fun u ↦ ⟪x u, ν⟫

theorem entryTime_def (x : ι → E) (ν : E) (σ : Finset ι) (hσ : σ.Nonempty) :
    entryTime x ν σ hσ = σ.sup' hσ fun u ↦ ⟪x u, ν⟫ := by rfl

@[simp, grind =]
theorem entryTime_singleton (x : ι → E) (ν : E) (v : ι) :
    entryTime x ν {v} (Finset.singleton_nonempty v) = ⟪x v, ν⟫ := by
  simp [entryTime_def]

@[grind =]
theorem entryTime_le_iff {x : ι → E} {ν : E} {σ : Finset ι} {hσ : σ.Nonempty} {t : ℝ} :
    entryTime x ν σ hσ ≤ t ↔ ∀ u ∈ σ, ⟪x u, ν⟫ ≤ t :=
  Finset.sup'_le_iff hσ fun u ↦ ⟪x u, ν⟫

/-- Every vertex inner product `⟪x u, ν⟫` (`u ∈ σ`) is bounded above by `entryTime x ν σ hσ`. -/
theorem inner_le_entryTime {x : ι → E} {ν : E} {σ : Finset ι} (hσ : σ.Nonempty) {u : ι}
    (hu : u ∈ σ) : ⟪x u, ν⟫ ≤ entryTime x ν σ hσ :=
  Finset.le_sup' (fun w ↦ ⟪x w, ν⟫) hu

/-- Entry time is monotone with respect to face inclusion `τ ⊆ σ`. -/
theorem entryTime_mono {x : ι → E} {ν : E} {τ σ : Finset ι} (hτ : τ.Nonempty) (hσ : σ.Nonempty)
    (hsub : τ ⊆ σ) : entryTime x ν τ hτ ≤ entryTime x ν σ hσ := by
  rw [entryTime_def]
  exact (Finset.sup'_le_iff hτ fun u ↦ ⟪x u, ν⟫).mpr fun u hu ↦ inner_le_entryTime hσ (hsub hu)

/-- Perturbation bound `|t_ν(σ; x) - t_ν(σ; x')| ≤ ∑_{u ∈ σ} |⟪x u - x' u, ν⟫|` for a nonempty
simplex `σ`. -/
theorem abs_entryTime_sub_entryTime_le_sum (x x' : ι → E) (ν : E) (σ : Finset ι)
    (hσ : σ.Nonempty) :
    |entryTime x ν σ hσ - entryTime x' ν σ hσ| ≤ ∑ u ∈ σ, |⟪x u - x' u, ν⟫| := by
  have hterm_nonneg : ∀ u ∈ σ, 0 ≤ |⟪x u - x' u, ν⟫| := fun _ _ ↦ abs_nonneg _
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, entryTime_le_iff]
    intro u hu
    have hdiff : ⟪x u, ν⟫ - ⟪x' u, ν⟫ ≤ |⟪x u - x' u, ν⟫| := by
      rw [← inner_sub_left]; exact le_abs_self _
    have hle_sum : |⟪x u - x' u, ν⟫| ≤ ∑ w ∈ σ, |⟪x w - x' w, ν⟫| :=
      Finset.single_le_sum hterm_nonneg hu
    linarith [inner_le_entryTime (x := x') (ν := ν) hσ hu]
  · rw [sub_le_iff_le_add, entryTime_le_iff]
    intro u hu
    have hdiff : ⟪x' u, ν⟫ - ⟪x u, ν⟫ ≤ |⟪x u - x' u, ν⟫| := by
      have hneg : ⟪x' u, ν⟫ - ⟪x u, ν⟫ = -⟪x u - x' u, ν⟫ := by
        rw [inner_sub_left]; ring
      rw [hneg]
      exact neg_le_abs _
    have hle_sum : |⟪x u - x' u, ν⟫| ≤ ∑ w ∈ σ, |⟪x w - x' w, ν⟫| :=
      Finset.single_le_sum hterm_nonneg hu
    linarith [inner_le_entryTime (x := x) (ν := ν) hσ hu]

/-- Directional perturbation bound `|t_{ν₁}(σ; x) - t_{ν₂}(σ; x)| ≤ (∑_{u ∈ σ} ‖x u‖) * ‖ν₁ - ν₂‖`.
-/
theorem abs_entryTime_sub_entryTime_dir_le (x : ι → E) (ν₁ ν₂ : E) (σ : Finset ι)
    (hσ : σ.Nonempty) :
    |entryTime x ν₁ σ hσ - entryTime x ν₂ σ hσ| ≤ (∑ u ∈ σ, ‖x u‖) * ‖ν₁ - ν₂‖ := by
  have hterm_nonneg : ∀ u ∈ σ, 0 ≤ ‖x u‖ * ‖ν₁ - ν₂‖ := fun _ _ ↦ by positivity
  rw [Finset.sum_mul, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, entryTime_le_iff]
    intro u hu
    have hcs : ⟪x u, ν₁⟫ - ⟪x u, ν₂⟫ ≤ ‖x u‖ * ‖ν₁ - ν₂‖ := by
      rw [← inner_sub_right]; exact real_inner_le_norm (x u) (ν₁ - ν₂)
    linarith [inner_le_entryTime (x := x) (ν := ν₂) hσ hu,
      Finset.single_le_sum hterm_nonneg hu]
  · rw [sub_le_iff_le_add, entryTime_le_iff]
    intro u hu
    have hcs : ⟪x u, ν₂⟫ - ⟪x u, ν₁⟫ ≤ ‖x u‖ * ‖ν₁ - ν₂‖ := by
      rw [← inner_sub_right]
      exact (real_inner_le_norm (x u) (ν₂ - ν₁)).trans_eq (by rw [norm_sub_rev])
    linarith [inner_le_entryTime (x := x) (ν := ν₁) hσ hu,
      Finset.single_le_sum hterm_nonneg hu]

/-- Directional sublevel precomplex `K_{ν, t} = K.induceOn {u | ⟪x u, ν⟫ ≤ t}` consisting of all
faces of `K` whose vertices lie in the closed half-space `{y | ⟪y, ν⟫ ≤ t}`. -/
def sublevelComplex (K : PreAbstractSimplicialComplex ι) (x : ι → E) (ν : E) (t : ℝ) :
    PreAbstractSimplicialComplex ι :=
  K.induceOn {u : ι | ⟪x u, ν⟫ ≤ t}

theorem sublevelComplex_def (K : PreAbstractSimplicialComplex ι) (x : ι → E) (ν : E) (t : ℝ) :
    sublevelComplex K x ν t = K.induceOn {u : ι | ⟪x u, ν⟫ ≤ t} := by rfl

@[grind =]
theorem mem_sublevelComplex_iff {K : PreAbstractSimplicialComplex ι} {x : ι → E} {ν : E} {t : ℝ}
    {σ : Finset ι} :
    σ ∈ sublevelComplex K x ν t ↔ σ ∈ K ∧ ∀ u ∈ σ, ⟪x u, ν⟫ ≤ t :=
  mem_induceOn_iff

/-- A face `σ ∈ K` belongs to `sublevelComplex K x ν t` if and only if its entry time `t_ν(σ)` is
at most `t`. -/
theorem mem_sublevelComplex_iff_entryTime_le {K : PreAbstractSimplicialComplex ι} {x : ι → E}
    {ν : E} {t : ℝ} {σ : Finset ι} :
    σ ∈ sublevelComplex K x ν t ↔
      ∃ hσ : σ ∈ K, entryTime x ν σ (K.isRelLowerSet_faces hσ).1 ≤ t := by
  rw [mem_sublevelComplex_iff]
  exact ⟨fun ⟨hσ, hle⟩ ↦ ⟨hσ, entryTime_le_iff.mpr hle⟩,
    fun ⟨hσ, hle⟩ ↦ ⟨hσ, entryTime_le_iff.mp hle⟩⟩

/-- Every directional sublevel precomplex `sublevelComplex K x ν t` is a subcomplex of `K`. -/
theorem sublevelComplex_le (K : PreAbstractSimplicialComplex ι) (x : ι → E) (ν : E) (t : ℝ) :
    sublevelComplex K x ν t ≤ K :=
  K.induceOn_le _

/-- Directional sublevel precomplexes are monotone in the filtration threshold `t`. -/
theorem sublevelComplex_mono {K : PreAbstractSimplicialComplex ι} {x : ι → E} {ν : E}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    sublevelComplex K x ν t₁ ≤ sublevelComplex K x ν t₂ :=
  induceOn_mono fun _ hu ↦ le_trans hu ht

@[simp, grind =]
theorem bot_sublevelComplex (x : ι → E) (ν : E) (t : ℝ) :
    sublevelComplex (⊥ : PreAbstractSimplicialComplex ι) x ν t = ⊥ :=
  bot_induceOn _

/-- Every directional sublevel precomplex of a finite-face precomplex has finitely many faces. -/
theorem finite_faces_sublevelComplex {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (x : ι → E) (ν : E) (t : ℝ) : (sublevelComplex K x ν t).faces.Finite :=
  finite_faces_restrict hK _

/-- Combinatorial Euler characteristic transform `ECT(K, x)(ν, t) = χ(K_{ν, t})` of a simplicial
precomplex `K` with vertex map `x : ι → E`. -/
def eulerCharTransform (K : PreAbstractSimplicialComplex ι) (x : ι → E) (ν : E) (t : ℝ) : ℤ :=
  (sublevelComplex K x ν t).eulerChar

theorem eulerCharTransform_def (K : PreAbstractSimplicialComplex ι) (x : ι → E) (ν : E) (t : ℝ) :
    eulerCharTransform K x ν t = (sublevelComplex K x ν t).eulerChar := by rfl

@[simp, grind =]
theorem eulerCharTransform_bot (x : ι → E) (ν : E) (t : ℝ) :
    eulerCharTransform (⊥ : PreAbstractSimplicialComplex ι) x ν t = 0 := by
  simp [eulerCharTransform_def]

private lemma neg_one_pow_card_add_one_eq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℤ) ^ (n + 1) = (-1 : ℤ) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + k + 1 = k + 2 := by omega
  have h2 : 1 + k - 1 = k := by omega
  rw [h1, h2, pow_add]
  norm_num

/-- Alternating simplex-indicator expansion
`ECT(K, x)(ν, t) = ∑_{σ ∈ K} (-1)^{dim σ} 1_{t_ν(σ) ≤ t}` for any simplicial precomplex `K` with
finitely many faces. -/
theorem eulerCharTransform_eq_sum_ite {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (x : ι → E) (ν : E) (t : ℝ) :
    eulerCharTransform K x ν t =
      ∑ σ ∈ hK.toFinset.attach,
        if entryTime x ν σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t then
          (-1 : ℤ) ^ (σ.1.card - 1)
        else 0 := by
  classical
  have hfin : (sublevelComplex K x ν t).faces.Finite := finite_faces_sublevelComplex hK x ν t
  rw [eulerCharTransform_def, eulerChar_eq_sum_toFinset hfin]
  have hsub_eq : hfin.toFinset =
      hK.toFinset.filter (fun σ ↦ ∀ u ∈ σ, ⟪x u, ν⟫ ≤ t) := by
    ext σ
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
    exact mem_sublevelComplex_iff
  rw [hsub_eq, Finset.sum_filter, ← Finset.sum_attach (s := hK.toFinset)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hne : σ.1.Nonempty := (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1
  by_cases h : entryTime x ν σ.1 hne ≤ t
  · rw [ite_eq_left (entryTime_le_iff.mp h), ite_eq_left h,
      neg_one_pow_card_add_one_eq_sub_one (Finset.card_pos.mpr hne)]
  · rw [ite_eq_right (mt entryTime_le_iff.mpr h), ite_eq_right h]

/-- Real-valued alternating simplex-indicator expansion of `eulerCharTransform K x ν t`. -/
theorem cast_eulerCharTransform_eq_sum_ite {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (x : ι → E) (ν : E) (t : ℝ) :
    (eulerCharTransform K x ν t : ℝ) =
      ∑ σ ∈ hK.toFinset.attach,
        (-1 : ℝ) ^ (σ.1.card - 1) *
          if entryTime x ν σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t then 1
          else 0 := by
  rw [eulerCharTransform_eq_sum_ite hK x ν t, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs <;> simp

/-- Simplicial relabeling invariance: mapping `K` along a vertex map `f : ι → κ` injective on
`K.vertices` preserves the Euler characteristic transform when coordinates are pulled back along
`f`. -/
theorem eulerCharTransform_map_of_injOn {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) {f : ι → κ}
    (hf : Set.InjOn f K.vertices) (y : κ → E) (ν : E) (t : ℝ) :
    eulerCharTransform (K.map f) y ν t = eulerCharTransform K (y ∘ f) ν t := by
  classical
  have hmap_fin : (K.map f).faces.Finite := by
    rw [faces_map]
    exact hK.image fun σ : Finset ι ↦ σ.image f
  rw [eulerCharTransform_eq_sum_ite hmap_fin y ν t,
    eulerCharTransform_eq_sum_ite hK (y ∘ f) ν t]
  symm
  refine Finset.sum_bij
    (fun (σ : {σ // σ ∈ hK.toFinset}) _ ↦
      ⟨σ.1.image f, hmap_fin.mem_toFinset.mpr (mem_map_iff.mpr ⟨σ.1, hK.mem_toFinset.mp σ.2, rfl⟩)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun σ₁ _ σ₂ _ heq ↦ ?_)
    (fun τ _ ↦ ?_)
    (fun σ _ ↦ ?_)
  · have hval : σ₁.1.image f = σ₂.1.image f := Subtype.mk.inj heq
    apply Subtype.ext
    ext u
    constructor
    · intro hu
      have hfu : f u ∈ σ₂.1.image f := hval ▸ Finset.mem_image_of_mem f hu
      obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp hfu
      have huK : u ∈ K.vertices := singleton_mem_of_mem (hK.mem_toFinset.mp σ₁.2) hu
      have hwK : w ∈ K.vertices := singleton_mem_of_mem (hK.mem_toFinset.mp σ₂.2) hw
      exact hf hwK huK hfw ▸ hw
    · intro hu
      have hfu : f u ∈ σ₁.1.image f := hval.symm ▸ Finset.mem_image_of_mem f hu
      obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp hfu
      have huK : u ∈ K.vertices := singleton_mem_of_mem (hK.mem_toFinset.mp σ₂.2) hu
      have hwK : w ∈ K.vertices := singleton_mem_of_mem (hK.mem_toFinset.mp σ₁.2) hw
      exact hf hwK huK hfw ▸ hw
  · obtain ⟨σ, hσK, himg⟩ := mem_map_iff.mp (hmap_fin.mem_toFinset.mp τ.2)
    exact ⟨⟨σ, hK.mem_toFinset.mpr hσK⟩, Finset.mem_attach _ _, Subtype.ext himg⟩
  · have hσK : σ.1 ∈ K := hK.mem_toFinset.mp σ.2
    have hinj : Set.InjOn f (σ.1 : Set ι) :=
      hf.mono fun u hu ↦ singleton_mem_of_mem hσK hu
    have hcard : (σ.1.image f).card = σ.1.card := Finset.card_image_of_injOn hinj
    have hiff : entryTime (y ∘ f) ν σ.1 (K.isRelLowerSet_faces hσK).1 ≤ t ↔
        entryTime y ν (σ.1.image f)
          ((K.map f).isRelLowerSet_faces
            (mem_map_iff.mpr ⟨σ.1, hσK, rfl⟩)).1 ≤ t := by
      simp [entryTime_le_iff]
    rw [hcard]
    by_cases h : entryTime (y ∘ f) ν σ.1 (K.isRelLowerSet_faces hσK).1 ≤ t
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

end Transform

/-! ### 2. Lower-Link Directional Jump Formula -/

section LowerLinkJump

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Directional lower-link jump formula**: if `(t₀, t₁]` crosses the directional height
`⟪x v, ν⟫` of a single active vertex `v` (`t₀ < ⟪x v, ν⟫ ≤ t₁`) and contains no other active
vertex height `⟪x u, ν⟫` (`u ≠ v`), then `ECT(K, x)(ν, t₁) - ECT(K, x)(ν, t₀)` equals
`1 - χ(lowerLink K (fun u ↦ ⟪x u, ν⟫) {v})`. -/
theorem eulerCharTransform_jump_eq_one_sub_lowerLink {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {x : ι → E} {ν : E} {v : ι} {t₀ t₁ : ℝ}
    (hv : ({v} : Finset ι) ∈ K) (ht₀ : t₀ < ⟪x v, ν⟫) (ht₁ : ⟪x v, ν⟫ ≤ t₁)
    (hiso : ∀ u ∈ K.vertices, u ≠ v → ⟪x u, ν⟫ ∉ Set.Ioc t₀ t₁) :
    eulerCharTransform K x ν t₁ - eulerCharTransform K x ν t₀ =
      1 - (K.lowerLink (fun u ↦ ⟪x u, ν⟫) {v}).eulerChar := by
  set S : Set ι := {u : ι | ⟪x u, ν⟫ < ⟪x v, ν⟫}
  have hvS : v ∉ S := by simp [S]
  have hsub₀ : sublevelComplex K x ν t₀ = K.induceOn S := by
    rw [sublevelComplex_def, ← restrict_inter_vertices K {u | ⟪x u, ν⟫ ≤ t₀},
      ← restrict_inter_vertices K S]
    congr 1
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S]
    refine ⟨fun ⟨huK, hle⟩ ↦ ⟨huK, lt_of_le_of_lt hle ht₀⟩, fun ⟨huK, hlt⟩ ↦ ⟨huK, ?_⟩⟩
    have huv : u ≠ v := fun h ↦ (h ▸ hlt).false
    by_contra hnot
    push Not at hnot
    exact hiso u huK huv ⟨hnot, le_trans hlt.le ht₁⟩
  have hsub₁ : sublevelComplex K x ν t₁ = K.induceOn (insert v S) := by
    rw [sublevelComplex_def, ← restrict_inter_vertices K {u | ⟪x u, ν⟫ ≤ t₁},
      ← restrict_inter_vertices K (insert v S)]
    congr 1
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, S]
    constructor
    · rintro ⟨huK, hle⟩
      refine ⟨huK, ?_⟩
      by_cases huv : u = v
      · exact Or.inl huv
      · refine Or.inr ?_
        have hle₀ : ⟪x u, ν⟫ ≤ t₀ := by
          by_contra hgt
          push Not at hgt
          exact hiso u huK huv ⟨hgt, hle⟩
        exact lt_of_le_of_lt hle₀ ht₀
    · rintro ⟨huK, rfl | hlt⟩
      · exact ⟨huK, ht₁⟩
      · exact ⟨huK, le_trans hlt.le ht₁⟩
  rw [eulerCharTransform_def, eulerCharTransform_def, hsub₁, hsub₀,
    eulerChar_restrict_insert hK hv hvS, lowerLink_singleton]
  ring

end LowerLinkJump

/-! ### 3. Directional `L¹(ℝ)` Curve Distance, Spherical `d_ECT` Metric, and Lipschitz Stability -/

section FinsetIntegralHelpers

private lemma integrable_finset_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hfun : (fun a ↦ ∑ i ∈ insert j s, f i a) =
        fun a ↦ f j a + ∑ i ∈ s, f i a := by
      ext a
      exact Finset.sum_insert hj
    rw [hfun]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, (∑ i ∈ s, f i a) ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hfun : (fun a ↦ ∑ i ∈ insert j s, f i a) =
        fun a ↦ f j a + ∑ i ∈ s, f i a := by
      ext a
      exact Finset.sum_insert hj
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, integral_add (hf j (Finset.mem_insert_self j s)) (integrable_finset_sum_real s hs),
      Finset.sum_insert hj, ih hs]

private lemma abs_ite_sub_ite_eq_indicator (a b t : ℝ) :
    |(if a ≤ t then (1 : ℝ) else 0) - (if b ≤ t then (1 : ℝ) else 0)| =
      (Set.Ico (min a b) (max a b)).indicator (fun _ ↦ (1 : ℝ)) t := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab, max_eq_right hab]
    by_cases hat : a ≤ t
    · by_cases hbt : b ≤ t
      · simp [hat, hbt]
      · have hmem : t ∈ Set.Ico a b := ⟨hat, lt_of_not_ge hbt⟩
        simp [hat, hbt, Set.indicator_of_mem hmem]
    · have hbt : ¬ b ≤ t := fun h ↦ hat (le_trans hab h)
      simp [hat, hbt]
  · have hba : b ≤ a := le_of_not_ge hab
    rw [min_eq_right hba, max_eq_left hba]
    by_cases hbt : b ≤ t
    · by_cases hat : a ≤ t
      · simp [hat, hbt]
      · have hmem : t ∈ Set.Ico b a := ⟨hbt, lt_of_not_ge hat⟩
        simp [hat, hbt, Set.indicator_of_mem hmem]
    · have hat : ¬ a ≤ t := fun h ↦ hbt (le_trans hba h)
      simp [hat, hbt]

private lemma integrable_abs_ite_sub_ite (a b : ℝ) :
    Integrable (fun t : ℝ ↦ |(if a ≤ t then (1 : ℝ) else 0) - (if b ≤ t then (1 : ℝ) else 0)|)
      volume := by
  have heq : (fun t : ℝ ↦ |(if a ≤ t then (1 : ℝ) else 0) - (if b ≤ t then (1 : ℝ) else 0)|) =
      (Set.Ico (min a b) (max a b)).indicator (fun _ ↦ (1 : ℝ)) :=
    funext (abs_ite_sub_ite_eq_indicator a b)
  rw [heq, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (hs := by simp)

private lemma integral_abs_ite_sub_ite (a b : ℝ) :
    (∫ t : ℝ, |(if a ≤ t then (1 : ℝ) else 0) - (if b ≤ t then (1 : ℝ) else 0)|) = |a - b| := by
  have heq : (fun t : ℝ ↦ |(if a ≤ t then (1 : ℝ) else 0) - (if b ≤ t then (1 : ℝ) else 0)|) =
      (Set.Ico (min a b) (max a b)).indicator (fun _ ↦ (1 : ℝ)) :=
    funext (abs_ite_sub_ite_eq_indicator a b)
  rw [heq, integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
    smul_eq_mul, mul_one, max_eq_left (sub_nonneg.mpr (min_le_max (a := a) (b := b))),
    max_sub_min_eq_abs, abs_sub_comm]

end FinsetIntegralHelpers

section VertexStar

variable {ι : Type*}

/-- Number of faces of `K` incident to vertex `v` (`|{σ ∈ K | v ∈ σ}|`). -/
def vertexStarCard (K : PreAbstractSimplicialComplex ι) (v : ι) : ℕ :=
  Set.ncard {σ : Finset ι | σ ∈ K ∧ v ∈ σ}

theorem vertexStarCard_def (K : PreAbstractSimplicialComplex ι) (v : ι) :
    vertexStarCard K v = Set.ncard {σ : Finset ι | σ ∈ K ∧ v ∈ σ} := by rfl

theorem vertexStarCard_eq_card_filter [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (v : ι) :
    vertexStarCard K v = (hK.toFinset.filter fun σ ↦ v ∈ σ).card := by
  have heq : {σ : Finset ι | σ ∈ K ∧ v ∈ σ} =
      ((hK.toFinset.filter fun σ ↦ v ∈ σ) : Set (Finset ι)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    rfl
  rw [vertexStarCard_def, heq, Set.ncard_coe_finset]

/-- Maximum vertex star cardinality `C_K = sup_{v ∈ V(K)} |{σ ∈ K | v ∈ σ}|` of a finite simplicial
precomplex `K` (taking value `0` if `K` has infinitely many faces or no active vertices). -/
def maxVertexStarCard (K : PreAbstractSimplicialComplex ι) : ℕ := by
  classical
  exact if hK : K.faces.Finite then
    (K.isFinite_of_finite_faces hK).toFinset.sup (vertexStarCard K)
  else 0

theorem maxVertexStarCard_eq_of_finite {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) :
    maxVertexStarCard K = (K.isFinite_of_finite_faces hK).toFinset.sup (vertexStarCard K) := by
  classical
  change (if h : K.faces.Finite then
    (K.isFinite_of_finite_faces h).toFinset.sup (vertexStarCard K) else 0) = _
  rw [dite_eq_left hK]

theorem vertexStarCard_le_maxVertexStarCard {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {v : ι} (hv : v ∈ K.vertices) :
    vertexStarCard K v ≤ maxVertexStarCard K := by
  rw [maxVertexStarCard_eq_of_finite hK]
  exact Finset.le_sup ((K.isFinite_of_finite_faces hK).mem_toFinset.mpr hv)

private lemma sum_faces_sum_vertices_eq {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (g : ι → ℝ) :
    (∑ σ ∈ hK.toFinset.attach, ∑ u ∈ σ.1, g u) =
      ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset, (vertexStarCard K v : ℝ) * g v := by
  classical
  set V := (K.isFinite_of_finite_faces hK).toFinset
  rw [Finset.sum_attach (s := hK.toFinset) (f := fun σ ↦ ∑ u ∈ σ, g u)]
  have hsub : ∀ σ ∈ hK.toFinset,
      (∑ u ∈ σ, g u) = ∑ v ∈ V, if v ∈ σ then g v else 0 := by
    intro σ hσ
    have hσV : σ ⊆ V := fun u hu ↦
      (K.isFinite_of_finite_faces hK).mem_toFinset.mpr
        (singleton_mem_of_mem (hK.mem_toFinset.mp hσ) hu)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hσV]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, vertexStarCard_eq_card_filter hK v]

end VertexStar

section Stability

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma eulerCharTransform_sub_eq_sum {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (x₁ x₂ : ι → E) (ν₁ ν₂ : E) (t : ℝ) :
    (eulerCharTransform K x₁ ν₁ t : ℝ) - (eulerCharTransform K x₂ ν₂ t : ℝ) =
      ∑ σ ∈ hK.toFinset.attach,
        (-1 : ℝ) ^ (σ.1.card - 1) *
          ((if entryTime x₁ ν₁ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t then 1
            else 0) -
           (if entryTime x₂ ν₂ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t then 1
            else 0)) := by
  rw [cast_eulerCharTransform_eq_sum_ite hK x₁ ν₁ t,
    cast_eulerCharTransform_eq_sum_ite hK x₂ ν₂ t, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

private lemma abs_eulerCharTransform_sub_le_sum {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (x₁ x₂ : ι → E) (ν₁ ν₂ : E) (t : ℝ) :
    |(eulerCharTransform K x₁ ν₁ t : ℝ) - (eulerCharTransform K x₂ ν₂ t : ℝ)| ≤
      ∑ σ ∈ hK.toFinset.attach,
        |(if entryTime x₁ ν₁ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t then
            (1 : ℝ) else 0) -
         (if entryTime x₂ ν₂ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t then
            (1 : ℝ) else 0)| := by
  rw [eulerCharTransform_sub_eq_sum hK x₁ x₂ ν₁ ν₂ t]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- For a finite simplicial precomplex `K`, the directional Euler characteristic curve difference
`t ↦ |ECT(K, x₁)(ν₁, t) - ECT(K, x₂)(ν₂, t)|` is Lebesgue integrable on `ℝ`. -/
theorem integrable_abs_eulerCharTransform_sub {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (x₁ x₂ : ι → E) (ν₁ ν₂ : E) :
    Integrable
      (fun t : ℝ ↦ |(eulerCharTransform K x₁ ν₁ t : ℝ) - (eulerCharTransform K x₂ ν₂ t : ℝ)|)
      volume := by
  have hdiff_int : Integrable
      (fun t : ℝ ↦ (eulerCharTransform K x₁ ν₁ t : ℝ) - (eulerCharTransform K x₂ ν₂ t : ℝ))
      volume := by
    have heq : (fun t : ℝ ↦
        (eulerCharTransform K x₁ ν₁ t : ℝ) - (eulerCharTransform K x₂ ν₂ t : ℝ)) =
        fun t ↦ ∑ σ ∈ hK.toFinset.attach,
          (-1 : ℝ) ^ (σ.1.card - 1) *
            ((if entryTime x₁ ν₁ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t then 1
              else 0) -
             (if entryTime x₂ ν₂ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t then 1
              else 0)) :=
      funext (eulerCharTransform_sub_eq_sum hK x₁ x₂ ν₁ ν₂)
    rw [heq]
    refine integrable_finset_sum_real _ fun σ _ ↦ ?_
    set a := entryTime x₁ ν₁ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1
    set b := entryTime x₂ ν₂ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1
    have hstep : (fun t : ℝ ↦ (if a ≤ t then (1 : ℝ) else 0) - (if b ≤ t then (1 : ℝ) else 0)) =
        (Set.Ico a (max a b)).indicator (fun _ ↦ (1 : ℝ)) -
          (Set.Ico b (max a b)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      simp only [Pi.sub_apply]
      by_cases hab : a ≤ b
      · simp only [max_eq_right hab, Set.Ico_self, Set.indicator_empty, sub_zero]
        by_cases hat : a ≤ t
        · by_cases hbt : b ≤ t
          · simp [hat, hbt]
          · have hmem : t ∈ Set.Ico a b := ⟨hat, lt_of_not_ge hbt⟩
            simp [hat, hbt, Set.indicator_of_mem hmem]
        · have hbt : ¬ b ≤ t := fun h ↦ hat (le_trans hab h)
          simp [hat, hbt]
      · have hba : b ≤ a := le_of_not_ge hab
        simp only [max_eq_left hba, Set.Ico_self, Set.indicator_empty, zero_sub]
        by_cases hbt : b ≤ t
        · by_cases hat : a ≤ t
          · simp [hat, hbt]
          · have hmem : t ∈ Set.Ico b a := ⟨hbt, lt_of_not_ge hat⟩
            simp [hat, hbt, Set.indicator_of_mem hmem]
        · have hat : ¬ a ≤ t := fun h ↦ hbt (le_trans hba h)
          simp [hat, hbt]
    refine Integrable.const_mul ?_ _
    rw [hstep]
    exact ((integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (hs := by simp))).sub
      ((integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := by simp)))
  exact hdiff_int.norm

private lemma integral_abs_eulerCharTransform_sub_le_sum {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (x₁ x₂ : ι → E) (ν₁ ν₂ : E) :
    (∫ t : ℝ, |(eulerCharTransform K x₁ ν₁ t : ℝ) - (eulerCharTransform K x₂ ν₂ t : ℝ)|) ≤
      ∑ σ ∈ hK.toFinset.attach,
        |entryTime x₁ ν₁ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 -
         entryTime x₂ ν₂ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1| := by
  have hmaj : Integrable (fun t : ℝ ↦
      ∑ σ ∈ hK.toFinset.attach,
        |(if entryTime x₁ ν₁ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t then
            (1 : ℝ) else 0) -
         (if entryTime x₂ ν₂ σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t then
            (1 : ℝ) else 0)|) volume :=
    integrable_finset_sum_real _ fun σ _ ↦ integrable_abs_ite_sub_ite _ _
  refine (integral_mono (integrable_abs_eulerCharTransform_sub hK x₁ x₂ ν₁ ν₂) hmaj
    (abs_eulerCharTransform_sub_le_sum hK x₁ x₂ ν₁ ν₂)).trans_eq ?_
  rw [integral_finset_sum_real _ fun σ _ ↦ integrable_abs_ite_sub_ite _ _]
  refine Finset.sum_congr rfl fun σ _ ↦ integral_abs_ite_sub_ite _ _

/-- Directional `L¹(ℝ)` Euler characteristic curve distance
`eccDist(K, x, x')(ν) = ∫_{t ∈ ℝ} |ECT(K, x)(ν, t) - ECT(K, x')(ν, t)| dt`. -/
def eccDist (K : PreAbstractSimplicialComplex ι) (x x' : ι → E) (ν : E) : ℝ :=
  ∫ t : ℝ, |(eulerCharTransform K x ν t : ℝ) - (eulerCharTransform K x' ν t : ℝ)|

theorem eccDist_def (K : PreAbstractSimplicialComplex ι) (x x' : ι → E) (ν : E) :
    eccDist K x x' ν =
      ∫ t : ℝ, |(eulerCharTransform K x ν t : ℝ) - (eulerCharTransform K x' ν t : ℝ)| := by rfl

@[simp, grind =]
theorem eccDist_self (K : PreAbstractSimplicialComplex ι) (x : ι → E) (ν : E) :
    eccDist K x x ν = 0 := by
  simp [eccDist_def]

/-- Symmetry of the directional `L¹(ℝ)` curve distance. -/
theorem eccDist_comm (K : PreAbstractSimplicialComplex ι) (x x' : ι → E) (ν : E) :
    eccDist K x x' ν = eccDist K x' x ν := by
  simp only [eccDist_def, abs_sub_comm]

/-- Nonnegativity of the directional `L¹(ℝ)` curve distance. -/
theorem eccDist_nonneg (K : PreAbstractSimplicialComplex ι) (x x' : ι → E) (ν : E) :
    0 ≤ eccDist K x x' ν := by
  rw [eccDist_def]
  exact integral_nonneg fun _ ↦ abs_nonneg _

/-- Triangle inequality for the directional `L¹(ℝ)` curve distance. -/
theorem eccDist_triangle {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (x₁ x₂ x₃ : ι → E) (ν : E) :
    eccDist K x₁ x₃ ν ≤ eccDist K x₁ x₂ ν + eccDist K x₂ x₃ ν := by
  rw [eccDist_def, eccDist_def, eccDist_def,
    ← integral_add (integrable_abs_eulerCharTransform_sub hK x₁ x₂ ν ν)
      (integrable_abs_eulerCharTransform_sub hK x₂ x₃ ν ν)]
  refine integral_mono (integrable_abs_eulerCharTransform_sub hK x₁ x₃ ν ν)
    ((integrable_abs_eulerCharTransform_sub hK x₁ x₂ ν ν).add
      (integrable_abs_eulerCharTransform_sub hK x₂ x₃ ν ν)) fun t ↦ ?_
  exact abs_sub_le _ _ _

/-- Directional stability bound: for every direction `ν ∈ E` with `‖ν‖ ≤ 1`,
`eccDist(K, x, x')(ν) ≤ C_K * ∑_{v ∈ V(K)} ‖x v - x' v‖`. -/
theorem eccDist_le_sum_star_mul_norm_sub {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (x x' : ι → E) {ν : E} (hν : ‖ν‖ ≤ 1) :
    eccDist K x x' ν ≤
      (maxVertexStarCard K : ℝ) *
        ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset, ‖x v - x' v‖ := by
  calc
    eccDist K x x' ν
      ≤ ∑ σ ∈ hK.toFinset.attach,
          |entryTime x ν σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 -
           entryTime x' ν σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1| :=
        integral_abs_eulerCharTransform_sub_le_sum hK x x' ν ν
    _ ≤ ∑ σ ∈ hK.toFinset.attach, ∑ u ∈ σ.1, |⟪x u - x' u, ν⟫| :=
        Finset.sum_le_sum fun σ _ ↦ abs_entryTime_sub_entryTime_le_sum x x' ν σ.1 _
    _ = ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset,
          (vertexStarCard K v : ℝ) * |⟪x v - x' v, ν⟫| :=
        sum_faces_sum_vertices_eq hK fun v ↦ |⟪x v - x' v, ν⟫|
    _ ≤ ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset,
          (maxVertexStarCard K : ℝ) * ‖x v - x' v‖ := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hvK : v ∈ K.vertices := (K.isFinite_of_finite_faces hK).mem_toFinset.mp hv
        have hstar : (vertexStarCard K v : ℝ) ≤ maxVertexStarCard K :=
          Nat.cast_le.mpr (vertexStarCard_le_maxVertexStarCard hK hvK)
        have hcs : |⟪x v - x' v, ν⟫| ≤ ‖x v - x' v‖ := by
          calc
            |⟪x v - x' v, ν⟫| ≤ ‖x v - x' v‖ * ‖ν‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖x v - x' v‖ * 1 := mul_le_mul_of_nonneg_left hν (norm_nonneg _)
            _ = ‖x v - x' v‖ := mul_one _
        exact mul_le_mul hstar hcs (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (maxVertexStarCard K : ℝ) *
          ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset, ‖x v - x' v‖ := by
        rw [← Finset.mul_sum]

/-- Global Lipschitz continuity of the directional `L¹(ℝ)` curve distance
`ν ↦ eccDist(K, x, x')(ν)` on `E` when `K` has finitely many faces. -/
theorem lipschitzWith_eccDist {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (x x' : ι → E) :
    ∃ L : ℝ≥0, LipschitzWith L (eccDist K x x') := by
  set C : ℝ := ∑ σ ∈ hK.toFinset.attach, (∑ u ∈ σ.1, ‖x u‖ + ∑ u ∈ σ.1, ‖x' u‖)
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let C_nn : ℝ≥0 := ⟨C, hC_nonneg⟩
  refine ⟨C_nn, LipschitzWith.of_dist_le_mul (K := C_nn) fun ν₁ ν₂ ↦ ?_⟩
  change dist (eccDist K x x' ν₁) (eccDist K x x' ν₂) ≤ C * dist ν₁ ν₂
  rw [Real.dist_eq, dist_eq_norm]
  have hpw : ∀ t : ℝ,
      |(|(eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x' ν₁ t : ℝ)| -
        |(eulerCharTransform K x ν₂ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ)|)| ≤
        |(eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x ν₂ t : ℝ)| +
        |(eulerCharTransform K x' ν₁ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ)| := fun t ↦ by
    have h1 := abs_abs_sub_abs_le_abs_sub
      ((eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x' ν₁ t : ℝ))
      ((eulerCharTransform K x ν₂ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ))
    have h2 : |((eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x' ν₁ t : ℝ)) -
        ((eulerCharTransform K x ν₂ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ))| ≤
        |(eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x ν₂ t : ℝ)| +
        |(eulerCharTransform K x' ν₁ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ)| := by
      have heq : ((eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x' ν₁ t : ℝ)) -
          ((eulerCharTransform K x ν₂ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ)) =
          ((eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x ν₂ t : ℝ)) -
          ((eulerCharTransform K x' ν₁ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ)) := by ring
      rw [heq]
      exact abs_sub _ _
    exact h1.trans h2
  have hint₁ := integrable_abs_eulerCharTransform_sub hK x x' ν₁ ν₁
  have hint₂ := integrable_abs_eulerCharTransform_sub hK x x' ν₂ ν₂
  have hint_x := integrable_abs_eulerCharTransform_sub hK x x ν₁ ν₂
  have hint_x' := integrable_abs_eulerCharTransform_sub hK x' x' ν₁ ν₂
  calc
    |eccDist K x x' ν₁ - eccDist K x x' ν₂|
      = |∫ t : ℝ, (|(eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x' ν₁ t : ℝ)| -
          |(eulerCharTransform K x ν₂ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ)|)| := by
        rw [eccDist_def, eccDist_def, ← integral_sub hint₁ hint₂]
    _ ≤ ∫ t : ℝ, |(|(eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x' ν₁ t : ℝ)| -
          |(eulerCharTransform K x ν₂ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ)|)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t : ℝ, (|(eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x ν₂ t : ℝ)| +
          |(eulerCharTransform K x' ν₁ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ)|) :=
        integral_mono (hint₁.sub hint₂).norm (hint_x.add hint_x') hpw
    _ = (∫ t : ℝ, |(eulerCharTransform K x ν₁ t : ℝ) - (eulerCharTransform K x ν₂ t : ℝ)|) +
          (∫ t : ℝ, |(eulerCharTransform K x' ν₁ t : ℝ) - (eulerCharTransform K x' ν₂ t : ℝ)|) :=
        integral_add hint_x hint_x'
    _ ≤ (∑ σ ∈ hK.toFinset.attach, (∑ u ∈ σ.1, ‖x u‖) * ‖ν₁ - ν₂‖) +
          (∑ σ ∈ hK.toFinset.attach, (∑ u ∈ σ.1, ‖x' u‖) * ‖ν₁ - ν₂‖) := by
        refine add_le_add
          ((integral_abs_eulerCharTransform_sub_le_sum hK x x ν₁ ν₂).trans
            (Finset.sum_le_sum fun σ _ ↦ abs_entryTime_sub_entryTime_dir_le x ν₁ ν₂ σ.1 _))
          ((integral_abs_eulerCharTransform_sub_le_sum hK x' x' ν₁ ν₂).trans
            (Finset.sum_le_sum fun σ _ ↦ abs_entryTime_sub_entryTime_dir_le x' ν₁ ν₂ σ.1 _))
    _ = C * ‖ν₁ - ν₂‖ := by
        have hsum :
            (∑ σ ∈ hK.toFinset.attach, ∑ u ∈ σ.1, ‖x u‖) +
              (∑ σ ∈ hK.toFinset.attach, ∑ u ∈ σ.1, ‖x' u‖) = C :=
          (Finset.sum_add_distrib).symm
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, hsum]

/-- Continuity of the directional `L¹(ℝ)` curve distance `ν ↦ eccDist(K, x, x')(ν)` on `E` when `K`
has finitely many faces. -/
theorem continuous_eccDist {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (x x' : ι → E) : Continuous (eccDist K x x') :=
  let ⟨_, hLip⟩ := lipschitzWith_eccDist hK x x'
  hLip.continuous

private lemma eccDist_eq_zero_iff {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (x x' : ι → E) (ν : E) :
    eccDist K x x' ν = 0 ↔ ∀ t : ℝ, eulerCharTransform K x ν t = eulerCharTransform K x' ν t := by
  classical
  constructor
  · intro hzero t₀
    by_contra hne
    have hstep_const : ∀ y : ι → E, ∃ δ > 0, ∀ t ∈ Set.Ico t₀ (t₀ + δ),
        eulerCharTransform K y ν t = eulerCharTransform K y ν t₀ := by
      intro y
      set S := hK.toFinset.attach.filter fun σ ↦
        t₀ < entryTime y ν σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1
      by_cases hS : S.Nonempty
      · set t_min := S.inf' hS fun σ ↦
          entryTime y ν σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1
        have hgt : t₀ < t_min :=
          (Finset.lt_inf'_iff hS).mpr fun σ hσ ↦ (Finset.mem_filter.mp hσ).2
        refine ⟨t_min - t₀, sub_pos.mpr hgt, fun t ht ↦ ?_⟩
        rw [eulerCharTransform_eq_sum_ite hK y ν t, eulerCharTransform_eq_sum_ite hK y ν t₀]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hiff : entryTime y ν σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t ↔
            entryTime y ν σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t₀ := by
          refine ⟨fun hle ↦ ?_, fun hle ↦ le_trans hle ht.1⟩
          by_contra hnot
          push Not at hnot
          have hmemS : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hnot⟩
          have hge : t_min ≤ entryTime y ν σ.1 _ := Finset.inf'_le _ hmemS
          linarith [ht.2]
        by_cases h : entryTime y ν σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
        rw [eulerCharTransform_eq_sum_ite hK y ν t, eulerCharTransform_eq_sum_ite hK y ν t₀]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hle₀ : entryTime y ν σ.1 (K.isRelLowerSet_faces (hK.mem_toFinset.mp σ.2)).1 ≤ t₀ := by
          by_contra hnot
          push Not at hnot
          exact hS ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hnot⟩⟩
        rw [ite_eq_left (le_trans hle₀ ht.1), ite_eq_left hle₀]
    obtain ⟨δ₁, hδ₁, hconst₁⟩ := hstep_const x
    obtain ⟨δ₂, hδ₂, hconst₂⟩ := hstep_const x'
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hge_one : (1 : ℝ) ≤
        |(eulerCharTransform K x ν t₀ : ℝ) - (eulerCharTransform K x' ν t₀ : ℝ)| := by
      have hdiff_ne : eulerCharTransform K x ν t₀ - eulerCharTransform K x' ν t₀ ≠ 0 :=
        sub_ne_zero.mpr hne
      have habs_ge : (1 : ℤ) ≤ |eulerCharTransform K x ν t₀ - eulerCharTransform K x' ν t₀| :=
        Int.one_le_abs hdiff_ne
      exact_mod_cast habs_ge
    have hminor : ∀ t : ℝ,
        (Set.Ico t₀ (t₀ + δ)).indicator (fun _ ↦ (1 : ℝ)) t ≤
          |(eulerCharTransform K x ν t : ℝ) - (eulerCharTransform K x' ν t : ℝ)| := by
      intro t
      by_cases ht : t ∈ Set.Ico t₀ (t₀ + δ)
      · rw [Set.indicator_of_mem ht,
          hconst₁ t ⟨ht.1, lt_of_lt_of_le ht.2 (add_le_add_right (min_le_left _ _) _)⟩,
          hconst₂ t ⟨ht.1, lt_of_lt_of_le ht.2 (add_le_add_right (min_le_right _ _) _)⟩]
        exact hge_one
      · rw [Set.indicator_of_notMem ht]
        exact abs_nonneg _
    have hint_ind : Integrable ((Set.Ico t₀ (t₀ + δ)).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := by simp))
    have hpos : δ ≤ eccDist K x x' ν := by
      calc
        δ = ∫ t : ℝ, (Set.Ico t₀ (t₀ + δ)).indicator (fun _ ↦ (1 : ℝ)) t := by
          rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
            smul_eq_mul, mul_one, add_sub_cancel_left, max_eq_left hδ.le]
        _ ≤ eccDist K x x' ν :=
          integral_mono hint_ind (integrable_abs_eulerCharTransform_sub hK x x' ν ν) hminor
    linarith
  · intro heq
    simp [eccDist_def, heq]

section SphereIntegral

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Spherical `L¹` Euler characteristic transform distance
`d_ECT(K, x, x') = ∫_{ν ∈ S(E)} eccDist(K, x, x')(ν) dσ(ν)` with respect to Mathlib's surface
measure `(volume : Measure E).toSphere` on the unit sphere `S(E)`. -/
def ectDist (K : PreAbstractSimplicialComplex ι) (x x' : ι → E) : ℝ :=
  ∫ ν : sphere (0 : E) 1, eccDist K x x' (ν : E) ∂(volume : Measure E).toSphere

theorem ectDist_def (K : PreAbstractSimplicialComplex ι) (x x' : ι → E) :
    ectDist K x x' =
      ∫ ν : sphere (0 : E) 1, eccDist K x x' (ν : E) ∂(volume : Measure E).toSphere := by rfl

variable (E) in
/-- Half the surface area of the unit sphere `S(E) ⊆ E`, matching the ambient dimension constant
`C_d = |S^{d - 1}| / 2` in `2 C_K C_d`. -/
def sphereHalfArea : ℝ :=
  ((volume : Measure E).toSphere Set.univ).toReal / 2

theorem sphereHalfArea_def :
    sphereHalfArea E = ((volume : Measure E).toSphere Set.univ).toReal / 2 := by rfl

theorem sphereHalfArea_nonneg : 0 ≤ sphereHalfArea E := by
  rw [sphereHalfArea_def]
  positivity

/-- For a finite simplicial precomplex `K`, `ν ↦ eccDist(K, x, x')(ν)` is integrable on the unit
sphere `S(E)` with respect to `(volume : Measure E).toSphere`. -/
theorem integrable_eccDist {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (x x' : ι → E) :
    Integrable (fun ν : sphere (0 : E) 1 ↦ eccDist K x x' (ν : E))
      ((volume : Measure E).toSphere) := by
  rcases subsingleton_or_nontrivial E with _hE | _hE
  · have hzero : (volume : Measure E).toSphere = 0 := Subsingleton.elim _ _
    rw [hzero]
    exact integrable_zero_measure
  · exact ((continuous_eccDist hK x x').comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

@[simp, grind =]
theorem ectDist_self (K : PreAbstractSimplicialComplex ι) (x : ι → E) :
    ectDist K x x = 0 := by
  simp [ectDist_def]

/-- Symmetry of the spherical `d_ECT` distance. -/
theorem ectDist_comm (K : PreAbstractSimplicialComplex ι) (x x' : ι → E) :
    ectDist K x x' = ectDist K x' x := by
  simp only [ectDist_def, eccDist_comm]

/-- Nonnegativity of the spherical `d_ECT` distance. -/
theorem ectDist_nonneg (K : PreAbstractSimplicialComplex ι) (x x' : ι → E) :
    0 ≤ ectDist K x x' :=
  integral_nonneg fun ν ↦ eccDist_nonneg K x x' (ν : E)

/-- Triangle inequality for the spherical `d_ECT` distance on finite simplicial precomplexes. -/
theorem ectDist_triangle {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (x₁ x₂ x₃ : ι → E) :
    ectDist K x₁ x₃ ≤ ectDist K x₁ x₂ + ectDist K x₂ x₃ := by
  rw [ectDist_def, ectDist_def, ectDist_def,
    ← integral_add (integrable_eccDist hK x₁ x₂) (integrable_eccDist hK x₂ x₃)]
  exact integral_mono (integrable_eccDist hK x₁ x₃)
    ((integrable_eccDist hK x₁ x₂).add (integrable_eccDist hK x₂ x₃))
    fun ν ↦ eccDist_triangle hK x₁ x₂ x₃ (ν : E)

/-- **Metric faithfulness of `d_ECT`**: for a finite simplicial precomplex `K`,
`d_ECT(K, x, x') = 0` if and only if `ECT(K, x)` and `ECT(K, x')` agree at every unit direction
`ν ∈ S(E)` and every threshold `t ∈ ℝ`. -/
theorem ectDist_eq_zero_iff {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (x x' : ι → E) :
    ectDist K x x' = 0 ↔
      ∀ ν : sphere (0 : E) 1, ∀ t : ℝ,
        eulerCharTransform K x (ν : E) t = eulerCharTransform K x' (ν : E) t := by
  rcases subsingleton_or_nontrivial E with _hE | _hE
  · have hempty : IsEmpty (sphere (0 : E) 1) := by
      refine ⟨fun ⟨v, hv⟩ ↦ ?_⟩
      have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0] at hv
    have hzero : (volume : Measure E).toSphere = 0 := Subsingleton.elim _ _
    simp [ectDist_def, hzero]
  · have hcont : Continuous (fun ν : sphere (0 : E) 1 ↦ eccDist K x x' (ν : E)) :=
      (continuous_eccDist hK x x').comp continuous_subtype_val
    have hnonneg : 0 ≤ fun ν : sphere (0 : E) 1 ↦ eccDist K x x' (ν : E) :=
      fun ν ↦ eccDist_nonneg K x x' (ν : E)
    rw [ectDist_def,
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
        (integrable_eccDist hK x x')).trans
        (hcont.ae_eq_iff_eq (μ := (volume : Measure E).toSphere) continuous_const)]
    simp only [funext_iff, Pi.zero_apply, eccDist_eq_zero_iff hK x x']

/-- **Lipschitz embedding stability of the Euler characteristic transform**: for any finite
simplicial precomplex `K` and any two vertex maps `x, x' : ι → E`,
`d_ECT(K, x, x') ≤ 2 * C_K * C_E * ∑_{v ∈ V(K)} ‖x v - x' v‖`, where
`C_K = maxVertexStarCard K` and `C_E = sphereHalfArea E`. -/
theorem ectDist_le_two_mul_star_mul_sphere_sum_norm_sub {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (x x' : ι → E) :
    ectDist K x x' ≤
      2 * (maxVertexStarCard K : ℝ) * sphereHalfArea E *
        ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset, ‖x v - x' v‖ := by
  set B : ℝ :=
    (maxVertexStarCard K : ℝ) *
      ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset, ‖x v - x' v‖
  rcases subsingleton_or_nontrivial E with _hE | _hE
  · have hzero : (volume : Measure E).toSphere = 0 := Subsingleton.elim _ _
    simp [ectDist_def, sphereHalfArea_def, hzero]
  · calc
      ectDist K x x'
        ≤ ∫ _ : sphere (0 : E) 1, B ∂(volume : Measure E).toSphere := by
          refine integral_mono (integrable_eccDist hK x x') (integrable_const B) fun ν ↦ ?_
          have hnorm : ‖(ν : E)‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp ν.2).le
          exact eccDist_le_sum_star_mul_norm_sub hK x x' hnorm
      _ = ((volume : Measure E).toSphere Set.univ).toReal * B := by
          rw [integral_const, Measure.real, smul_eq_mul]
      _ = 2 * (maxVertexStarCard K : ℝ) * sphereHalfArea E *
            ∑ v ∈ (K.isFinite_of_finite_faces hK).toFinset, ‖x v - x' v‖ := by
          simp only [sphereHalfArea_def, B]
          ring

end SphereIntegral

end Stability

/-! ### 4. Concrete Benchmarks on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- On a 1-simplex `simplex {u, v}` in any real inner product space `E`, the Euler characteristic
transform at `(ν, t)` equals `1` when `min(⟪x u, ν⟫, ⟪x v, ν⟫) ≤ t` and `0` otherwise. -/
theorem eulerCharTransform_simplex_pair_eq_min_indicator {ι : Type*} [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : ι) (x : ι → E) (ν : E) (t : ℝ) :
    eulerCharTransform (simplex ({u, v} : Finset ι)) x ν t =
      if min ⟪x u, ν⟫ ⟪x v, ν⟫ ≤ t then 1 else 0 := by
  rw [eulerCharTransform_def]
  by_cases hu : ⟪x u, ν⟫ ≤ t
  · by_cases hv : ⟪x v, ν⟫ ≤ t
    · have hsub : sublevelComplex (simplex ({u, v} : Finset ι)) x ν t = simplex {u, v} := by
        refine SetLike.ext fun σ ↦ ?_
        simp only [mem_sublevelComplex_iff, mem_simplex, and_iff_left_iff_imp]
        rintro ⟨_, hσ⟩ w hw
        rcases Finset.mem_insert.mp (hσ hw) with rfl | hw'
        · exact hu
        · exact Finset.mem_singleton.mp hw' ▸ hv
      rw [hsub, ite_eq_left (min_le_of_left_le hu),
        eulerChar_simplex (Finset.insert_nonempty u {v})]
    · have hsub : sublevelComplex (simplex ({u, v} : Finset ι)) x ν t = point u := by
        refine SetLike.ext fun σ ↦ ?_
        simp only [mem_sublevelComplex_iff, mem_simplex, mem_point]
        refine ⟨fun ⟨⟨hne, hσ⟩, hle⟩ ↦ ?_, ?_⟩
        · ext w
          simp only [Finset.mem_singleton]
          refine ⟨fun hw ↦ ?_, fun hwu ↦ ?_⟩
          · rcases Finset.mem_insert.mp (hσ hw) with rfl | hwv
            · rfl
            · exact (hv (Finset.mem_singleton.mp hwv ▸ hle w hw)).elim
          · obtain ⟨z, hz⟩ := hne
            rcases Finset.mem_insert.mp (hσ hz) with rfl | hzv
            · exact hwu ▸ hz
            · exact (hv (Finset.mem_singleton.mp hzv ▸ hle z hz)).elim
        · rintro rfl
          exact ⟨⟨Finset.singleton_nonempty u, Finset.singleton_subset_iff.mpr (by simp)⟩,
            fun w hw ↦ Finset.mem_singleton.mp hw ▸ hu⟩
      rw [hsub, ite_eq_left (min_le_of_left_le hu), eulerChar_point]
  · by_cases hv : ⟪x v, ν⟫ ≤ t
    · have hsub : sublevelComplex (simplex ({u, v} : Finset ι)) x ν t = point v := by
        refine SetLike.ext fun σ ↦ ?_
        simp only [mem_sublevelComplex_iff, mem_simplex, mem_point]
        refine ⟨fun ⟨⟨hne, hσ⟩, hle⟩ ↦ ?_, ?_⟩
        · ext w
          simp only [Finset.mem_singleton]
          refine ⟨fun hw ↦ ?_, fun hwv ↦ ?_⟩
          · rcases Finset.mem_insert.mp (hσ hw) with rfl | hwv
            · exact (hu (hle w hw)).elim
            · exact Finset.mem_singleton.mp hwv
          · obtain ⟨z, hz⟩ := hne
            rcases Finset.mem_insert.mp (hσ hz) with rfl | hzv
            · exact (hu (hle z hz)).elim
            · exact hwv ▸ Finset.mem_singleton.mp hzv ▸ hz
        · rintro rfl
          exact ⟨⟨Finset.singleton_nonempty v, Finset.singleton_subset_iff.mpr (by simp)⟩,
            fun w hw ↦ Finset.mem_singleton.mp hw ▸ hv⟩
      rw [hsub, ite_eq_left (min_le_of_right_le hv), eulerChar_point]
    · have hsub : sublevelComplex (simplex ({u, v} : Finset ι)) x ν t = ⊥ := by
        refine SetLike.ext fun σ ↦ ?_
        simp only [mem_sublevelComplex_iff, mem_simplex]
        refine ⟨fun ⟨⟨⟨z, hz⟩, hσ⟩, hle⟩ ↦ ?_, False.elim⟩
        rcases Finset.mem_insert.mp (hσ hz) with rfl | hzv
        · exact (hu (hle z hz)).elim
        · exact (hv (Finset.mem_singleton.mp hzv ▸ hle z hz)).elim
      have hmin : ¬ min ⟪x u, ν⟫ ⟪x v, ν⟫ ≤ t := by
        rw [min_le_iff]; tauto
      rw [hsub, ite_eq_right hmin, eulerChar_bot]

/-- Planar 1-simplex specialization of `eulerCharTransform_simplex_pair_eq_min_indicator`. -/
theorem eulerCharTransform_edge_fin_two_eq_min_indicator
    (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (ν : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    eulerCharTransform (simplex ({0, 1} : Finset (Fin 2))) x ν t =
      if min ⟪x 0, ν⟫ ⟪x 1, ν⟫ ≤ t then 1 else 0 :=
  eulerCharTransform_simplex_pair_eq_min_indicator 0 1 x ν t

/-- Non-vacuity witness in `ℝ²`: two distinct planar placements of `point 0` have strictly positive
finite `d_ECT` distance bounded above by the Lipschitz stability bound. -/
private theorem ectDist_point_fin_two_pos_witness :
    let K : PreAbstractSimplicialComplex (Fin 1) := point 0
    let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let x' : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    0 < ectDist K x x' ∧
      ectDist K x x' ≤
        2 * (maxVertexStarCard K : ℝ) * sphereHalfArea (EuclideanSpace ℝ (Fin 2)) := by
  intro K x x'
  have hK : K.faces.Finite := Set.toFinite _
  constructor
  · refine lt_of_le_of_ne (ectDist_nonneg K x x') ?_
    intro hzero
    have heq := (ectDist_eq_zero_iff hK x x').mp hzero.symm
    let ν₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have h0 := heq ν₀ 0
    have hx : eulerCharTransform K x (ν₀ : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
      have hsub : sublevelComplex K x (ν₀ : EuclideanSpace ℝ (Fin 2)) 0 = point 0 := by
        refine SetLike.ext fun σ ↦ ?_
        simp [K, x, mem_sublevelComplex_iff, mem_point]
      rw [eulerCharTransform_def, hsub, eulerChar_point]
    have hx' : eulerCharTransform K x' (ν₀ : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
      have hinner : ⟪x' 0, (ν₀ : EuclideanSpace ℝ (Fin 2))⟫ = 1 := by
        simp [x', ν₀]
      have hsub : sublevelComplex K x' (ν₀ : EuclideanSpace ℝ (Fin 2)) 0 = ⊥ := by
        refine SetLike.ext fun σ ↦ ?_
        simp only [K, mem_sublevelComplex_iff, mem_point]
        refine ⟨?_, False.elim⟩
        rintro ⟨rfl, hle⟩
        have h1 := hle 0 (Finset.mem_singleton_self 0)
        linarith
      rw [eulerCharTransform_def, hsub, eulerChar_bot]
    omega
  · have hstab := ectDist_le_two_mul_star_mul_sphere_sum_norm_sub hK x x'
    have hverts : (K.isFinite_of_finite_faces hK).toFinset = {0} := by
      ext v
      fin_cases v
      exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦
        (K.isFinite_of_finite_faces hK).mem_toFinset.mpr
          (mem_vertices_of_mem (K := K) (mem_point.mpr rfl) (Finset.mem_singleton_self 0))⟩
    rw [hverts, Finset.sum_singleton] at hstab
    have hnorm : ‖x 0 - x' 0‖ = 1 := by
      simp [x, x']
    rw [hnorm, mul_one] at hstab
    exact hstab

end Witnesses

end PaperLib.PreAbstractSimplicialComplex
