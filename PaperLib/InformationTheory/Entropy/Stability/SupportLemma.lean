module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Integral Convex-Hull Membership, Fenchel–Eggleston–Bunt Theorem, and the Support Lemma

This module establishes the finite-dimensional Carathéodory / Fenchel–Eggleston–Bunt representation
theory for expectations on connected families of distributions:

1. **Integral convex-hull membership** (`integral_mem_convexHull_of_mem`): for any probability
   measure `μ` on `Ω`, any finite-dimensional real normed space `E`, and any `μ`-integrable map
   `Φ : Ω → E` taking values almost surely in an arbitrary (not necessarily closed or bounded)
   subset `S : Set E`, the Bochner integral `∫ ω, Φ ω ∂μ` belongs to `convexHull ℝ S`.
2. **Fenchel–Eggleston–Bunt connected Carathéodory theorem**
   (`exists_finset_card_le_finrank_mem_convexHull_of_isConnected`): if `0 < Module.finrank ℝ E`,
   `A : Set E` is connected, and `x ∈ convexHull ℝ A`, then `x` lies in the convex hull of a
   finite subset `s ⊆ A` of cardinality at most `Module.finrank ℝ E` (saving one point over the
   general `dim + 1` Carathéodory bound).
3. **Support Lemma** (`exists_fin_support_eq_integral_of_isConnected`): for finite-dimensional `E`
   of dimension `D > 0`, a connected image `Φ '' F ⊆ E`, and a probability measure `μ` on `Ω` with
   `κ ω ∈ F` almost surely and integrable `ω ↦ Φ (κ ω)`, there exist probability weights
   `p : Fin D → ℝ` (`0 ≤ p i`, `∑ i, p i = 1`) and points `x : Fin D → F` such that
   `∑ i, p i • Φ (x i) = ∫ ω, Φ (κ ω) ∂μ`.

## Main results

- `PaperLib.InformationTheory.integral_mem_convexHull_of_mem`.
- `PaperLib.InformationTheory.exists_finset_card_le_finrank_mem_convexHull_of_isConnected`.
- `PaperLib.InformationTheory.exists_fin_support_eq_integral_of_isConnected`,
  `PaperLib.InformationTheory.exists_fin_support_eq_integral_of_isConnected_range`.
- `PaperLib.InformationTheory.exists_connected_caratheodory_two`,
  `PaperLib.InformationTheory.exists_disconnected_not_card_le_finrank_mem_convexHull`.

## References

- H. G. Eggleston, *Convexity*, Cambridge Tracts in Mathematics and Mathematical Physics,
  Cambridge University Press, 1958 (DOI `10.1017/cbo9780511566172`), §2.4.
- R. Ahlswede and J. Körner, *Source coding with side information and a converse for degraded
  broadcast channels*, IEEE Transactions on Information Theory 21 (1975), 629–637
  (DOI `10.1109/tit.1975.1055469`).
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011 (ISBN `978-0-521-19681-9`), Lemma 15.4.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press, 2011
  (ISBN `978-1-107-00873-1`, DOI `10.1017/cbo9781139030687`), Appendix C.
-/

public section

open Filter MeasureTheory Module Set
open scoped Topology

noncomputable section

namespace PaperLib.InformationTheory

/-! ### 1. Integral convex-hull membership in finite dimension -/

section IntegralConvexHull

universe u v

private lemma integral_mem_convexHull_of_proper_affineSpan
    {Ω : Type u} {E : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ih : ∀ (E' : Type v), [NormedAddCommGroup E'] → [NormedSpace ℝ E'] →
      [FiniteDimensional ℝ E'] → Module.finrank ℝ E' < Module.finrank ℝ E →
        ∀ {Φ' : Ω → E'} {S' : Set E'}, Integrable Φ' μ → (∀ᵐ ω ∂μ, Φ' ω ∈ S') →
          ∫ ω, Φ' ω ∂μ ∈ convexHull ℝ S')
    {Φ : Ω → E} {S : Set E} (hΦ : Integrable Φ μ) (hmem : ∀ᵐ ω ∂μ, Φ ω ∈ S)
    (hspan : affineSpan ℝ S ≠ ⊤) :
    ∫ ω, Φ ω ∂μ ∈ convexHull ℝ S := by
  obtain ⟨ω₀, hω₀⟩ := hmem.exists
  set y₀ : E := Φ ω₀
  have hy₀ : y₀ ∈ S := hω₀
  let A : AffineSubspace ℝ E := affineSpan ℝ S
  let V : Submodule ℝ E := A.direction
  have hV_top : V ≠ ⊤ := by
    intro hVt
    apply hspan
    have hy₀A : y₀ ∈ A := subset_affineSpan ℝ S hy₀
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨y₀, hy₀A⟩).mp hVt
  have hV_lt : Module.finrank ℝ V < Module.finrank ℝ E := Submodule.finrank_lt hV_top
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  let proj : E →L[ℝ] V := (V.projectionOnto W hVW).toContinuousLinearMap
  have hproj_val (v : E) (hv : v ∈ V) : (proj v : E) = v := by
    simp [proj, V.projectionOnto_apply_of_mem_left hVW hv]
  have hmem_V : ∀ᵐ ω ∂μ, Φ ω - y₀ ∈ V := by
    filter_upwards [hmem] with ω hω
    simpa [V, A, direction_affineSpan] using vsub_mem_vectorSpan ℝ hω hy₀
  let Ψ : Ω → V := fun ω ↦ proj (Φ ω - y₀)
  have hΨ_int : Integrable Ψ μ := proj.integrable_comp (hΦ.sub (integrable_const y₀))
  let S_V : Set V := {v : V | (v : E) + y₀ ∈ S}
  have hΨ_mem : ∀ᵐ ω ∂μ, Ψ ω ∈ S_V := by
    filter_upwards [hmem, hmem_V] with ω hω hωV
    change (proj (Φ ω - y₀) : E) + y₀ ∈ S
    rw [hproj_val _ hωV, sub_add_cancel]
    exact hω
  have hint_V : ∫ ω, Ψ ω ∂μ ∈ convexHull ℝ S_V := ih (↥V) hV_lt hΨ_int hΨ_mem
  have hV_closed : IsClosed (V : Set E) := V.isClosed_of_finiteDimensional
  have hint_sub_eq : ∫ ω, (Φ ω - y₀) ∂μ = ∫ ω, Φ ω ∂μ - y₀ := by
    rw [integral_sub hΦ (integrable_const y₀), integral_const, probReal_univ, one_smul]
  have hint_sub : ∫ ω, Φ ω ∂μ - y₀ ∈ V := by
    rw [← hint_sub_eq]
    exact V.convex.integral_mem hV_closed hmem_V (hΦ.sub (integrable_const y₀))
  have h_eq_V : ((∫ ω, Ψ ω ∂μ : V) : E) = ∫ ω, Φ ω ∂μ - y₀ := by
    have hcomp : ∫ ω, Ψ ω ∂μ = proj (∫ ω, (Φ ω - y₀) ∂μ) :=
      proj.integral_comp_comm (hΦ.sub (integrable_const y₀))
    rw [hcomp, hint_sub_eq, hproj_val _ hint_sub]
  let f_aff : V →ᵃ[ℝ] E :=
    { toFun := fun v ↦ (v : E) + y₀
      linear := V.subtype
      map_vadd' := fun v w ↦ by simp [add_assoc] }
  have hf_img : f_aff '' S_V ⊆ S := by
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  have hmem_aff : f_aff (∫ ω, Ψ ω ∂μ) ∈ convexHull ℝ S := by
    have h1 : f_aff (∫ ω, Ψ ω ∂μ) ∈ f_aff '' convexHull ℝ S_V := ⟨_, hint_V, rfl⟩
    rw [f_aff.image_convexHull] at h1
    exact convexHull_mono hf_img h1
  have hval : f_aff (∫ ω, Ψ ω ∂μ) = ((∫ ω, Ψ ω ∂μ : V) : E) + y₀ := rfl
  rw [hval, h_eq_V, sub_add_cancel] at hmem_aff
  exact hmem_aff

private lemma integral_mem_convexHull_aux :
    ∀ (n : ℕ) {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E ≤ n →
        ∀ {Φ : Ω → E} {S : Set E}, Integrable Φ μ → (∀ᵐ ω ∂μ, Φ ω ∈ S) →
          ∫ ω, Φ ω ∂μ ∈ convexHull ℝ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Ω _ μ _ E _ _ _ hle Φ S hΦ hmem
    have ih_strict : ∀ (E' : Type v), [NormedAddCommGroup E'] → [NormedSpace ℝ E'] →
        [FiniteDimensional ℝ E'] → Module.finrank ℝ E' < Module.finrank ℝ E →
          ∀ {Φ' : Ω → E'} {S' : Set E'}, Integrable Φ' μ → (∀ᵐ ω ∂μ, Φ' ω ∈ S') →
            ∫ ω, Φ' ω ∂μ ∈ convexHull ℝ S' := by
      intro E' _ _ _ hlt Φ' S' hΦ' hmem'
      exact ih (Module.finrank ℝ E') (lt_of_lt_of_le hlt hle) le_rfl hΦ' hmem'
    by_cases hspan : affineSpan ℝ S = ⊤
    · set x : E := ∫ ω, Φ ω ∂μ
      set C : Set E := convexHull ℝ S
      have hC_conv : Convex ℝ C := convex_convexHull ℝ S
      have hC_int : (interior C).Nonempty := by
        rw [hC_conv.interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull]
        exact hspan
      by_cases hx_int : x ∈ interior C
      · exact interior_subset hx_int
      · obtain ⟨f, hf_ne, hf_le⟩ :=
          geometric_hahn_banach_of_nonempty_interior_point hC_conv hx_int hC_int
        have hf_ae : ∀ᵐ ω ∂μ, 0 ≤ f x - f (Φ ω) := by
          filter_upwards [hmem] with ω hω
          exact sub_nonneg.mpr (hf_le (Φ ω) (subset_convexHull ℝ S hω))
        have hf_int : Integrable (fun ω ↦ f x - f (Φ ω)) μ :=
          (integrable_const (f x)).sub (f.integrable_comp hΦ)
        have hf_zero : ∫ ω, (f x - f (Φ ω)) ∂μ = 0 := by
          rw [integral_sub (integrable_const (f x)) (f.integrable_comp hΦ), integral_const,
            probReal_univ, one_smul, ← f.integral_comp_comm hΦ, sub_self]
        have hf_eq : ∀ᵐ ω ∂μ, f (Φ ω) = f x := by
          filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hf_ae hf_int).mp hf_zero] with ω hω
          exact (sub_eq_zero.mp hω).symm
        let S' : Set E := S ∩ {a : E | f a = f x}
        have hmem' : ∀ᵐ ω ∂μ, Φ ω ∈ S' := hmem.and hf_eq
        have hspan' : affineSpan ℝ S' ≠ ⊤ := by
          intro htop
          obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hf_ne
          rw [zero_apply] at hv
          have hsub_aff : S' ⊆ ({a : E | f a = f x} : Set E) := Set.inter_subset_right
          let H : AffineSubspace ℝ E :=
            { carrier := {a : E | f a = f x}
              smul_vsub_vadd_mem' := fun c a b p ha hb hp ↦ by
                simp only [Set.mem_ofPred_eq, vadd_eq_add, vsub_eq_sub, map_add, map_smul,
                  map_sub, smul_eq_mul] at ha hb hp ⊢
                rw [ha, hb, hp]; ring }
          have hH_top : H = ⊤ := top_unique (htop ▸ affineSpan_le.mpr hsub_aff)
          have hxv : x + v ∈ (H : Set E) := by rw [hH_top]; trivial
          change f (x + v) = f x at hxv
          rw [map_add] at hxv
          exact hv (by linarith)
        exact convexHull_mono Set.inter_subset_left
          (integral_mem_convexHull_of_proper_affineSpan ih_strict hΦ hmem' hspan')
    · exact integral_mem_convexHull_of_proper_affineSpan ih_strict hΦ hmem hspan

/-- **Integral convex-hull membership**: if `μ` is a probability measure on `Ω`, `E` is a
finite-dimensional real normed space, and `Φ : Ω → E` is `μ`-integrable with `∀ᵐ ω ∂μ, Φ ω ∈ S`
for an arbitrary (not necessarily closed or bounded) set `S : Set E`, then
`∫ ω, Φ ω ∂μ ∈ convexHull ℝ S`. -/
theorem integral_mem_convexHull_of_mem {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : Ω → E} {S : Set E} (hΦ : Integrable Φ μ) (hmem : ∀ᵐ ω ∂μ, Φ ω ∈ S) :
    ∫ ω, Φ ω ∂μ ∈ convexHull ℝ S :=
  integral_mem_convexHull_aux (Module.finrank ℝ E) le_rfl hΦ hmem

end IntegralConvexHull

/-! ### 2. Fenchel–Eggleston–Bunt connected Carathéodory theorem -/

section ConnectedCaratheodory

/-- **Fenchel–Eggleston–Bunt connected Carathéodory theorem**: if `0 < Module.finrank ℝ E` in a
finite-dimensional real normed space `E`, `A : Set E` is connected, and `x ∈ convexHull ℝ A`,
then there exists a finite subset `s : Finset E` with `(s : Set E) ⊆ A`,
`s.card ≤ Module.finrank ℝ E`, and `x ∈ convexHull ℝ (s : Set E)`. -/
theorem exists_finset_card_le_finrank_mem_convexHull_of_isConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 0 < Module.finrank ℝ E) {A : Set E} (hA : IsConnected A)
    {x : E} (hx : x ∈ convexHull ℝ A) :
    ∃ s : Finset E, (s : Set E) ⊆ A ∧ s.card ≤ Module.finrank ℝ E ∧
      x ∈ convexHull ℝ (s : Set E) := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, htA, ht_ind, hxt⟩ := hx
  rw [t.convexHull_eq, Set.mem_ofPred_eq] at hxt
  obtain ⟨w, hw_nn, hw_sum, hwx⟩ := hxt
  let t₀ : Finset E := t.filter fun v ↦ w v ≠ 0
  have ht₀_sub : t₀ ⊆ t := Finset.filter_subset _ t
  have ht₀A : (t₀ : Set E) ⊆ A := (Finset.coe_subset.mpr ht₀_sub).trans htA
  have hw₀_pos : ∀ v ∈ t₀, 0 < w v := fun v hv ↦
    (hw_nn v (ht₀_sub hv)).lt_of_ne' (Finset.mem_filter.mp hv).2
  have hw₀_sum : ∑ v ∈ t₀, w v = 1 := by
    rw [← hw_sum]
    exact Finset.sum_filter_ne_zero t
  have hwx₀ : ∑ v ∈ t₀, w v • v = x := by
    rw [t.centerMass_eq_of_sum_1 id hw_sum] at hwx
    simp only [id_eq] at hwx
    rw [← hwx]
    exact Finset.sum_filter_of_ne (f := fun v ↦ w v • v) (p := fun v ↦ w v ≠ 0)
      fun v _ hne h0 ↦ hne (by simp [h0])
  have hxt₀ : x ∈ convexHull ℝ (t₀ : Set E) := by
    rw [← hwx₀]
    exact (convex_convexHull ℝ (t₀ : Set E)).sum_mem (fun v hv ↦ (hw₀_pos v hv).le) hw₀_sum
      fun v hv ↦ subset_convexHull ℝ (t₀ : Set E) hv
  by_cases hcard : t₀.card ≤ Module.finrank ℝ E
  · exact ⟨t₀, ht₀A, hcard, hxt₀⟩
  · have ht₀_ind : AffineIndependent ℝ ((↑) : t₀ → E) :=
      ht_ind.comp_embedding
        ⟨fun (v : t₀) ↦ (⟨v.1, ht₀_sub v.2⟩ : t),
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : t → E) h)⟩
    have hcard_le : t₀.card ≤ Module.finrank ℝ E + 1 := by
      simpa only [Fintype.card_coe] using
        (ht₀_ind.card_le_finrank_succ).trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    have hcard_eq : t₀.card = Module.finrank ℝ E + 1 := by omega
    have hspan_top : affineSpan ℝ (Set.range ((↑) : t₀ → E)) = ⊤ :=
      ht₀_ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simpa [Fintype.card_coe] using hcard_eq)
    let b : AffineBasis t₀ ℝ E := ⟨(↑), ht₀_ind, hspan_top⟩
    let S : t₀ → Set E := fun v ↦
      {a : E | ∀ u : t₀, u ≠ v → b.coord u a / w u < b.coord v a / w v}
    have hS_open : ∀ v : t₀, IsOpen (S v) := fun v ↦ by
      have heq : S v = ⋂ u : {u : t₀ // u ≠ v},
          {a : E | b.coord u.1 a / w u.1 < b.coord v a / w v} := by
        ext a; simp [S]
      rw [heq]
      refine isOpen_iInter_of_finite fun u ↦ isOpen_lt
        ((continuous_barycentric_coord b u.1).div_const _)
        ((continuous_barycentric_coord b v).div_const _)
    have hv_mem_S : ∀ v : t₀, (v : E) ∈ S v := fun v u huv ↦ by
      change b.coord u (b v) / w u < b.coord v (b v) / w v
      rw [b.coord_apply_eq, b.coord_apply_ne huv, zero_div]
      exact div_pos one_pos (hw₀_pos v.1 v.2)
    have hnot_cov : ¬ A ⊆ ⋃ v : t₀, S v := by
      intro hcov
      obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < t₀.card)
      let v₁' : t₀ := ⟨v₁, hv₁⟩
      have hv₂_ex : ∃ v₂ : t₀, v₂ ≠ v₁' := by
        by_contra! h
        have hsub : t₀.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
          have hx' := congrArg Subtype.val (h ⟨x, hx⟩)
          have hy' := congrArg Subtype.val (h ⟨y, hy⟩)
          exact hx'.trans hy'.symm
        omega
      obtain ⟨v₂, hv₂_ne⟩ := hv₂_ex
      let U : Set E := S v₁'
      let V : Set E := ⋃ v ∈ (Finset.univ.erase v₁' : Finset t₀), S v
      have hU_open : IsOpen U := hS_open v₁'
      have hV_open : IsOpen V := isOpen_biUnion fun v _ ↦ hS_open v
      have hcov' : A ⊆ U ∪ V := by
        intro a ha
        obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hcov ha)
        by_cases hvv : v = v₁'
        · left; simpa [U, hvv] using hv
        · right; exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hvv, Finset.mem_univ _⟩) hv
      have hneU : (A ∩ U).Nonempty := ⟨v₁', ht₀A v₁'.2, hv_mem_S v₁'⟩
      have hneV : (A ∩ V).Nonempty := ⟨v₂, ht₀A v₂.2,
        Set.mem_biUnion (Finset.mem_erase.mpr ⟨hv₂_ne, Finset.mem_univ _⟩) (hv_mem_S v₂)⟩
      have hdisj : A ∩ (U ∩ V) = ∅ := by
        ext a
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ haU haV
        rw [Set.mem_iUnion₂] at haV
        obtain ⟨v, hv, haSv⟩ := haV
        have hne : v ≠ v₁' := (Finset.mem_erase.mp hv).1
        have h1 : b.coord v a / w v < b.coord v₁' a / w v₁' := haU v hne
        have h2 : b.coord v₁' a / w v₁' < b.coord v a / w v := haSv v₁' hne.symm
        linarith
      have hne_inter := hA.isPreconnected U V hU_open hV_open hcov' hneU hneV
      rw [hdisj] at hne_inter
      exact Set.not_nonempty_empty hne_inter
    rw [Set.not_subset] at hnot_cov
    obtain ⟨a, haA, ha_not⟩ := hnot_cov
    simp only [Set.mem_iUnion, not_exists] at ha_not
    have huniv_ne : (Finset.univ : Finset t₀).Nonempty :=
      ⟨⟨_, (Finset.card_pos.mp (by omega : 0 < t₀.card)).choose_spec⟩, Finset.mem_univ _⟩
    obtain ⟨u₀, _, hu₀_max⟩ :=
      Finset.univ.exists_max_image (fun u : t₀ ↦ b.coord u a / w u) huniv_ne
    set M : ℝ := b.coord u₀ a / w u₀
    have hw₀_sum_coe : ∑ u : t₀, w u.1 = 1 := (Finset.sum_coe_sort t₀ w).trans hw₀_sum
    have hM_ge1 : 1 ≤ M := by
      by_contra hlt
      push Not at hlt
      have hcoord_lt : ∀ u : t₀, b.coord u a < w u := fun u ↦ by
        have hle := (hu₀_max u (Finset.mem_univ u)).trans_lt hlt
        exact (div_lt_one (hw₀_pos u.1 u.2)).mp hle
      have hsum_lt := Finset.sum_lt_sum_of_nonempty huniv_ne fun u _ ↦ hcoord_lt u
      have hb_sum : ∑ u : t₀, b.coord u a = 1 := b.sum_coord_apply_eq_one a
      linarith
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
    have ha_not_u₀ := ha_not u₀
    simp only [S, Set.mem_ofPred_eq, not_forall, not_lt] at ha_not_u₀
    obtain ⟨u₁, hu₁_ne, hu₁_ge⟩ := ha_not_u₀
    have hu₁_eq : b.coord u₁ a / w u₁ = M :=
      le_antisymm (hu₀_max u₁ (Finset.mem_univ u₁)) hu₁_ge
    let t₁ : Finset E := (t₀.erase u₀.1).erase u₁.1
    let s : Finset E := insert a t₁
    have hsA : (s : Set E) ⊆ A := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact haA
      · exact ht₀A (Finset.erase_subset _ _ (Finset.erase_subset _ _ hz'))
    have hs_card : s.card ≤ Module.finrank ℝ E := by
      have h1 : (t₀.erase u₀.1).card = t₀.card - 1 := Finset.card_erase_of_mem u₀.2
      have hu₁_mem : u₁.1 ∈ t₀.erase u₀.1 :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hu₁_ne, u₁.2⟩
      have h2 : t₁.card = (t₀.erase u₀.1).card - 1 := Finset.card_erase_of_mem hu₁_mem
      have hs_le : s.card ≤ t₁.card + 1 := Finset.card_insert_le a t₁
      omega
    have hmem_s : x ∈ convexHull ℝ (s : Set E) := by
      let U_sub := {u : t₀ // u ≠ u₀ ∧ u ≠ u₁}
      let p_w : Option U_sub → ℝ := fun o ↦ o.elim M⁻¹ fun u ↦ w u.1.1 - b.coord u.1 a / M
      let p_z : Option U_sub → E := fun o ↦ o.elim a fun u ↦ u.1.1
      have hp_nn : ∀ o ∈ (Finset.univ : Finset (Option U_sub)), 0 ≤ p_w o := by
        rintro (rfl | ⟨u, hu⟩) _
        · exact inv_nonneg.mpr hM_pos.le
        · dsimp only [p_w, Option.elim_some]
          have hle : b.coord u a / w u ≤ M := hu₀_max u (Finset.mem_univ u)
          have h1 : b.coord u a ≤ M * w u := (div_le_iff₀ (hw₀_pos u.1 u.2)).mp hle
          rw [sub_nonneg, div_le_iff₀ hM_pos]
          linarith
      have hzero_u₀ : w u₀.1 - b.coord u₀ a / M = 0 := by
        dsimp only [M]
        have hc : b.coord u₀ a / (b.coord u₀ a / w u₀.1) = w u₀.1 := by
          have hne : b.coord u₀ a ≠ 0 := by
            intro hz
            have : M = 0 := by simp [M, hz]
            linarith
          field_simp [hne, (hw₀_pos u₀.1 u₀.2).ne']
        rw [hc, sub_self]
      have hzero_u₁ : w u₁.1 - b.coord u₁ a / M = 0 := by
        have hc : b.coord u₁ a / M = w u₁.1 := by
          rw [← hu₁_eq]
          have hne : b.coord u₁ a ≠ 0 := by
            intro hz
            have : M = 0 := by rw [← hu₁_eq, hz, zero_div]
            linarith
          field_simp [hne, (hw₀_pos u₁.1 u₁.2).ne']
        rw [hc, sub_self]
      have hsum_sub (f : t₀ → ℝ) (hf₀ : f u₀ = 0) (hf₁ : f u₁ = 0) :
          ∑ u : U_sub, f u.1 = ∑ u : t₀, f u := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun u : t₀ ↦ u ≠ u₀ ∧ u ≠ u₁)
          (by simp) f]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hu
        by_cases h0 : u = u₀
        · exact h0 ▸ hf₀
        · exact (hu h0) ▸ hf₁
      have hsum_sub_E (f : t₀ → E) (hf₀ : f u₀ = 0) (hf₁ : f u₁ = 0) :
          ∑ u : U_sub, f u.1 = ∑ u : t₀, f u := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun u : t₀ ↦ u ≠ u₀ ∧ u ≠ u₁)
          (by simp) f]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hu
        by_cases h0 : u = u₀
        · exact h0 ▸ hf₀
        · exact (hu h0) ▸ hf₁
      have hp_sum : ∑ o ∈ (Finset.univ : Finset (Option U_sub)), p_w o = 1 := by
        rw [Fintype.sum_option]
        dsimp only [p_w, Option.elim_none, Option.elim_some]
        rw [hsum_sub (fun u : t₀ ↦ w u.1 - b.coord u a / M) hzero_u₀ hzero_u₁,
          Finset.sum_sub_distrib, ← Finset.sum_div, b.sum_coord_apply_eq_one a, hw₀_sum_coe]
        ring
      have hp_mem : ∀ o ∈ (Finset.univ : Finset (Option U_sub)),
          p_z o ∈ convexHull ℝ (s : Set E) := by
        rintro (rfl | ⟨u, hu⟩) _
        · exact subset_convexHull ℝ (s : Set E) (Finset.mem_insert_self a t₁)
        · apply subset_convexHull ℝ (s : Set E)
          apply Finset.mem_insert_of_mem
          exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hu.2,
            Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hu.1, u.2⟩⟩
      have hp_eq : ∑ o ∈ (Finset.univ : Finset (Option U_sub)), p_w o • p_z o = x := by
        rw [Fintype.sum_option]
        dsimp only [p_w, p_z, Option.elim_none, Option.elim_some]
        rw [hsum_sub_E (fun u : t₀ ↦ (w u.1 - b.coord u a / M) • (u : E))
          (by rw [hzero_u₀, zero_smul]) (by rw [hzero_u₁, zero_smul])]
        have ha_comb : a = ∑ u : t₀, b.coord u a • (u : E) := by
          have hl := (b.linear_combination_coord_eq_self a).symm
          change a = ∑ u : t₀, b.coord u a • (u : E) at hl
          exact hl
        calc M⁻¹ • a + ∑ u : t₀, (w u.1 - b.coord u a / M) • (u : E)
            = M⁻¹ • (∑ u : t₀, b.coord u a • (u : E)) +
                ∑ u : t₀, (w u.1 • (u : E) - (b.coord u a / M) • (u : E)) := by
              nth_rw 1 [ha_comb]
              congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [sub_smul]
          _ = ∑ u : t₀, (M⁻¹ * b.coord u a) • (u : E) +
                (∑ u : t₀, w u.1 • (u : E) - ∑ u : t₀, (b.coord u a / M) • (u : E)) := by
              rw [Finset.smul_sum, Finset.sum_sub_distrib]
              congr 1
              refine Finset.sum_congr rfl fun u _ ↦ by rw [smul_smul]
          _ = ∑ u : t₀, w u.1 • (u : E) := by
              have hcancel : ∑ u : t₀, (M⁻¹ * b.coord u a) • (u : E) =
                  ∑ u : t₀, (b.coord u a / M) • (u : E) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [div_eq_inv_mul]
              rw [hcancel]
              abel
          _ = x := (Finset.sum_coe_sort t₀ (fun v ↦ w v • v)).trans hwx₀
      rw [← hp_eq]
      exact (convex_convexHull ℝ (s : Set E)).sum_mem hp_nn hp_sum hp_mem
    exact ⟨s, hsA, hs_card, hmem_s⟩

end ConnectedCaratheodory

/-! ### 3. Support Lemma -/

section SupportLemma

/-- **Support Lemma** (set-domain form): let `E` be a finite-dimensional real normed space of
dimension `D` with `0 < D`, `F : Set α`, and `Φ : α → E` have connected image `Φ '' F ⊆ E`. If
`μ` is a probability measure on `Ω` and `κ : Ω → α` satisfies `∀ᵐ ω ∂μ, κ ω ∈ F` with
`ω ↦ Φ (κ ω)` integrable, then there exist `p : Fin D → ℝ` (`0 ≤ p i`, `∑ i, p i = 1`) and
`x : Fin D → F` such that `∑ i, p i • Φ (x i) = ∫ ω, Φ (κ ω) ∂μ`. -/
theorem exists_fin_support_eq_integral_of_isConnected
    {Ω E α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : ℕ} (hD : Module.finrank ℝ E = D) (hDpos : 0 < D)
    {F : Set α} {Φ : α → E} (hconn : IsConnected (Φ '' F))
    {κ : Ω → α} (hκ : ∀ᵐ ω ∂μ, κ ω ∈ F) (hint : Integrable (fun ω ↦ Φ (κ ω)) μ) :
    ∃ (p : Fin D → ℝ) (x : Fin D → F),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ ∑ i, p i • Φ (x i) = ∫ ω, Φ (κ ω) ∂μ := by
  classical
  have hdim : 0 < Module.finrank ℝ E := hD.symm ▸ hDpos
  have hmem : ∀ᵐ ω ∂μ, Φ (κ ω) ∈ Φ '' F := hκ.mono fun ω hω ↦ Set.mem_image_of_mem Φ hω
  have hx_hull : ∫ ω, Φ (κ ω) ∂μ ∈ convexHull ℝ (Φ '' F) :=
    integral_mem_convexHull_of_mem hint hmem
  obtain ⟨s, hs_sub, hs_card, hx_s⟩ :=
    exists_finset_card_le_finrank_mem_convexHull_of_isConnected hdim hconn hx_hull
  rw [s.convexHull_eq, Set.mem_ofPred_eq] at hx_s
  obtain ⟨w, hw_nn, hw_sum, hwx⟩ := hx_s
  rw [s.centerMass_eq_of_sum_1 id hw_sum] at hwx
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hw_sum
    exact zero_ne_one hw_sum
  have hF_ne : F.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hs_ne
    obtain ⟨a₀, ha₀, _⟩ := hs_sub hy₀
    exact ⟨a₀, ha₀⟩
  let a₀ : F := ⟨hF_ne.some, hF_ne.some_mem⟩
  let e : s ≃ Fin s.card := Finset.equivFin s
  have hk_le : s.card ≤ D := hD ▸ hs_card
  let emb : Fin s.card ↪ Fin D := ⟨Fin.castLE hk_le, Fin.castLE_injective hk_le⟩
  let g : s → F := fun y ↦ ⟨(hs_sub y.2).choose, (hs_sub y.2).choose_spec.1⟩
  have hg_spec : ∀ y : s, Φ (g y) = y.1 := fun y ↦ (hs_sub y.2).choose_spec.2
  let ι_emb : s ↪ Fin D := e.toEmbedding.trans emb
  let p : Fin D → ℝ := Function.extend ι_emb (fun y : s ↦ w y.1) 0
  let x : Fin D → F := Function.extend ι_emb g (fun _ ↦ a₀)
  refine ⟨p, x, ?_, ?_, ?_⟩
  · intro i
    dsimp only [p]
    by_cases hi : ∃ y : s, ι_emb y = i
    · obtain ⟨y, rfl⟩ := hi
      rw [ι_emb.injective.extend_apply]
      exact hw_nn y.1 y.2
    · rw [Function.extend_apply' _ _ _ hi]
      exact le_rfl
  · rw [← hw_sum, ← Finset.sum_coe_sort s w]
    exact (Fintype.sum_of_injective ι_emb ι_emb.injective (fun y : s ↦ w y.1) p
      (fun i hi ↦ Function.extend_apply' _ (0 : Fin D → ℝ) i hi)
      fun y ↦ (ι_emb.injective.extend_apply (fun y : s ↦ w y.1) 0 y).symm).symm
  · simp only [id_eq] at hwx
    rw [← hwx, ← Finset.sum_coe_sort s (fun y ↦ w y • y)]
    have hsum_eq := Fintype.sum_of_injective ι_emb ι_emb.injective
      (fun y : s ↦ w y.1 • y.1) (fun i ↦ p i • Φ (x i))
      (fun i hi ↦ by
        simp only [p, Function.extend_apply' _ (0 : Fin D → ℝ) i hi, Pi.zero_apply, zero_smul])
      fun y ↦ by simp only [p, x, ι_emb.injective.extend_apply, hg_spec]
    exact hsum_eq.symm

/-- **Support Lemma** (type-domain form): for finite-dimensional `E` of dimension `D > 0`,
connected image `Set.range Φ ⊆ E`, probability measure `μ`, and integrable `ω ↦ Φ (κ ω)`, there
exist `p : Fin D → ℝ` (`0 ≤ p i`, `∑ i, p i = 1`) and `x : Fin D → F` with
`∑ i, p i • Φ (x i) = ∫ ω, Φ (κ ω) ∂μ`. -/
theorem exists_fin_support_eq_integral_of_isConnected_range
    {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : ℕ} (hD : Module.finrank ℝ E = D) (hDpos : 0 < D)
    {Φ : F → E} (hconn : IsConnected (Set.range Φ))
    {κ : Ω → F} (hint : Integrable (fun ω ↦ Φ (κ ω)) μ) :
    ∃ (p : Fin D → ℝ) (x : Fin D → F),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ ∑ i, p i • Φ (x i) = ∫ ω, Φ (κ ω) ∂μ := by
  have hconn' : IsConnected (Φ '' Set.univ) := by simpa using hconn
  obtain ⟨p, x, hp_nn, hp_sum, hx_eq⟩ := exists_fin_support_eq_integral_of_isConnected
    hD hDpos hconn' (ae_of_all _ fun _ ↦ Set.mem_univ _) hint
  exact ⟨p, fun i ↦ (x i).1, hp_nn, hp_sum, hx_eq⟩

end SupportLemma

/-! ### 4. Examples and sharpness of the connectedness hypothesis -/

section Sharpness

/-- Existential example on `EuclideanSpace ℝ (Fin 2)`: there exist a connected subset `A`,
a point `x ∈ convexHull ℝ A`, and a finite subset `s ⊆ A` of cardinality at most `2` with
`x ∈ convexHull ℝ (s : Set _)` (instantiated by the parabola arc `{(t, t ^ 2) | t ∈ [0, 1]}`
and the point `(1 / 2, 1 / 2)` via
`exists_finset_card_le_finrank_mem_convexHull_of_isConnected`). -/
theorem exists_connected_caratheodory_two :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)),
      IsConnected A ∧ x ∈ convexHull ℝ A ∧
        ∃ s : Finset (EuclideanSpace ℝ (Fin 2)),
          (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A ∧ s.card ≤ 2 ∧
            x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 2]
  have hγ_cont : Continuous γ := by
    refine Continuous.comp (PiLp.continuous_toLp 2 _) ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa using continuous_id'
    · exact continuous_pow 2
  let A : Set (EuclideanSpace ℝ (Fin 2)) := γ '' Set.Icc (0 : ℝ) 1
  have hA_conn : IsConnected A := (isConnected_Icc zero_le_one).image γ hγ_cont.continuousOn
  let x : EuclideanSpace ℝ (Fin 2) := (2⁻¹ : ℝ) • γ 0 + (2⁻¹ : ℝ) • γ 1
  have hx_hull : x ∈ convexHull ℝ A :=
    (convex_convexHull ℝ A)
      (subset_convexHull ℝ A (Set.mem_image_of_mem γ ⟨le_rfl, zero_le_one⟩))
      (subset_convexHull ℝ A (Set.mem_image_of_mem γ ⟨zero_le_one, le_rfl⟩))
      (by norm_num) (by norm_num) (by norm_num)
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  obtain ⟨s, hsA, hscard, hxs⟩ :=
    exists_finset_card_le_finrank_mem_convexHull_of_isConnected hdim hA_conn hx_hull
  refine ⟨A, x, hA_conn, hx_hull, s, hsA, ?_, hxs⟩
  simpa using hscard

/-- Sharpness of the connectedness hypothesis on `EuclideanSpace ℝ (Fin 2)`: there exist a
disconnected subset `A` and a point `x ∈ convexHull ℝ A` that does not lie in the convex hull
of any finite subset `s ⊆ A` of cardinality at most `2` (proved using the triangle vertices
`{(0, 0), (1, 0), (0, 1)}` and their barycenter `(1 / 3, 1 / 3)`). -/
theorem exists_disconnected_not_card_le_finrank_mem_convexHull :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)),
      ¬ IsConnected A ∧ x ∈ convexHull ℝ A ∧
        ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
          (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A → s.card ≤ 2 →
            x ∉ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
  let x : EuclideanSpace ℝ (Fin 2) := (3⁻¹ : ℝ) • p₀ + (3⁻¹ : ℝ) • p₁ + (3⁻¹ : ℝ) • p₂
  have hx_eq : x = Finset.univ.sum (fun i : Fin 3 ↦ (3⁻¹ : ℝ) • ![p₀, p₁, p₂] i) := by
    simp [Fin.sum_univ_three, x, add_assoc]
  have hx_hull : x ∈ convexHull ℝ A := by
    rw [hx_eq]
    refine (convex_convexHull ℝ A).sum_mem (fun _ _ ↦ by norm_num) (by norm_num) fun i _ ↦ ?_
    fin_cases i <;> exact subset_convexHull ℝ A (by simp [A])
  have hnot_conn : ¬ IsConnected A := by
    intro hconn
    have hpre := hconn.isPreconnected
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 < 2⁻¹}
    let V : Set (EuclideanSpace ℝ (Fin 2)) := {y | 2⁻¹ < y 0}
    have hU : IsOpen U :=
      isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp continuous_id) continuous_const
    have hV : IsOpen V :=
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_id)
    have hsub : A ⊆ U ∪ V := by
      intro y hy
      rcases hy with rfl | rfl | rfl
      · left; simp [U, p₀]
      · right; simp [V, p₁]; norm_num
      · left; simp [U, p₂]
    have hneU : (A ∩ U).Nonempty := ⟨p₀, by simp [A], by simp [U, p₀]⟩
    have hneV : (A ∩ V).Nonempty := ⟨p₁, by simp [A], by simp [V, p₁]; norm_num⟩
    have hdisj : A ∩ (U ∩ V) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hyU hyV
      simp only [U, V, Set.mem_ofPred_eq] at hyU hyV
      linarith
    have hne_inter := hpre U V hU hV hsub hneU hneV
    rw [hdisj] at hne_inter
    exact Set.not_nonempty_empty hne_inter
  refine ⟨A, x, hnot_conn, hx_hull, fun s hsA hscard hxs ↦ ?_⟩
  have hcoord : x 0 = 3⁻¹ ∧ x 1 = 3⁻¹ := by
    simp [x, p₀, p₁, p₂]
  have hnot_in_pair : ∀ (a b : EuclideanSpace ℝ (Fin 2)), a ∈ A → b ∈ A →
      x ∉ convexHull ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a b ha hb hmem
    rw [mem_convexHull_iff_exists_fintype] at hmem
    obtain ⟨ι, _, w, z, _, hw_sum, hz_sub, hx_comb⟩ := hmem
    have hsum0 : (∑ i : ι, w i • z i) 0 = ∑ i : ι, w i * (z i 0) := by
      simp [Finset.sum_apply, smul_eq_mul]
    have hsum1 : (∑ i : ι, w i • z i) 1 = ∑ i : ι, w i * (z i 1) := by
      simp [Finset.sum_apply, smul_eq_mul]
    have h0_imp : (∀ y ∈ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))), y 0 = 0) → False := fun h0 ↦ by
      have hzero : ∀ i : ι, z i 0 = 0 := fun i ↦ h0 (z i) (hz_sub i)
      simp_rw [hzero, mul_zero, Finset.sum_const_zero] at hsum0
      rw [hx_comb] at hsum0
      linarith [hcoord.1]
    have h1_imp : (∀ y ∈ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))), y 1 = 0) → False := fun h1 ↦ by
      have hzero : ∀ i : ι, z i 1 = 0 := fun i ↦ h1 (z i) (hz_sub i)
      simp_rw [hzero, mul_zero, Finset.sum_const_zero] at hsum1
      rw [hx_comb] at hsum1
      linarith [hcoord.2]
    have hsum_imp : (∀ y ∈ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))), y 0 + y 1 = 1) → False :=
      fun h01 ↦ by
        have htot : ∑ i : ι, w i * (z i 0 + z i 1) = 1 := by
          simp_rw [fun i ↦ h01 (z i) (hz_sub i), mul_one, hw_sum]
        have htot2 : ∑ i : ι, w i * (z i 0 + z i 1) =
            (∑ i : ι, w i • z i) 0 + (∑ i : ι, w i • z i) 1 := by
          rw [hsum0, hsum1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hx_comb] at htot2
        linarith [hcoord.1, hcoord.2]
    have ha' : a = p₀ ∨ a = p₁ ∨ a = p₂ := by simpa [A] using ha
    have hb' : b = p₀ ∨ b = p₁ ∨ b = p₂ := by simpa [A] using hb
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact h0_imp fun y hy ↦ by rcases hy with rfl | rfl <;> simp [p₀]
    · exact h1_imp fun y hy ↦ by rcases hy with rfl | rfl <;> simp [p₀, p₁]
    · exact h0_imp fun y hy ↦ by rcases hy with rfl | rfl <;> simp [p₀, p₂]
    · exact h1_imp fun y hy ↦ by rcases hy with rfl | rfl <;> simp [p₀, p₁]
    · exact h1_imp fun y hy ↦ by rcases hy with rfl | rfl <;> simp [p₁]
    · exact hsum_imp fun y hy ↦ by rcases hy with rfl | rfl <;> simp [p₁, p₂]
    · exact h0_imp fun y hy ↦ by rcases hy with rfl | rfl <;> simp [p₀, p₂]
    · exact hsum_imp fun y hy ↦ by rcases hy with rfl | rfl <;> simp [p₁, p₂]
    · exact h0_imp fun y hy ↦ by rcases hy with rfl | rfl <;> simp [p₂]
  have hs_sub_pair : ∃ a b, a ∈ A ∧ b ∈ A ∧ (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {a, b} := by
    rcases Nat.lt_or_eq_of_le hscard with hlt | heq
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
      · have hs_empty : s = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
        rw [hs_empty, Finset.coe_empty, convexHull_empty] at hxs
        exact absurd hxs (Set.notMem_empty _)
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨a, a, hsA (Finset.mem_coe.mpr (Finset.mem_singleton_self a)),
          hsA (Finset.mem_coe.mpr (Finset.mem_singleton_self a)), fun z hz ↦ by simp_all⟩
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp heq
      exact ⟨a, b, hsA (by simp), hsA (by simp), fun z hz ↦ by simpa using hz⟩
  obtain ⟨a, b, ha, hb, hsub⟩ := hs_sub_pair
  exact hnot_in_pair a b ha hb (convexHull_mono hsub hxs)

end Sharpness

end PaperLib.InformationTheory
