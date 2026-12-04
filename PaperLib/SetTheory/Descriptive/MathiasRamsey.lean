module

public import PaperLib.Order.Filter.RapidUltrafilter
public import PaperLib.SetTheory.Descriptive.EllentuckTopology
public import PaperLib.SetTheory.Descriptive.SuslinBaire

import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum
import TauCeti.SetTheory.Descriptive.PerfectSet
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# The Marczewski–Sikorski Theorem, Mathias's Analytic Ramsey Theorem, and Selective Ultrafilters

This module develops three foundational results in descriptive set theory and infinite-dimensional
Ramsey theory under standard Lean axioms:
1. **Marczewski–Sikorski separable range theorem** (`Measurable.isSeparable_range`): for any
   standard Borel space `X` (in particular, any Polish space with its Borel `σ`-algebra), any
   pseudometric space `Y` with measurable open sets (in particular, any metric space with its Borel
   `σ`-algebra), and any measurable map `g : X → Y`, the range `Set.range g` is separable.
2. **Selective diagonalization, the Louveau–Mathias topology, and Mathias's analytic Ramsey
   theorem**: completely `U`-Ramsey sets (`Descriptive.IsCompletelyURamsey`), `U`-Ramsey-null sets
   (`Descriptive.IsURamseyNull`), the selective diagonalization lemma
   (`Descriptive.exists_infSubNat_mem_ultrafilter_of_isSelective`), the `U`-Ellentuck topology
   (`Descriptive.InfSubNat.uEllentuckTopology`), its Baire-category characterization of
   `IsURamseyNull` and `IsCompletelyURamsey`, closure under the Suslin operation
   (`Descriptive.isCompletelyURamsey_suslinKernel`), and Mathias's theorem that every analytic
   subset of `[ℕ]^∞` is completely `U`-Ramsey for any selective ultrafilter `U`
   (`MeasureTheory.AnalyticSet.isCompletelyURamsey_of_isSelective`,
   `MeasureTheory.AnalyticSet.exists_infSubCube_mem_ultrafilter_of_isSelective`).
3. **Four-way characterization of selective ultrafilters** (`Ultrafilter.isSelective_tfae`): for any
   free ultrafilter `U` on `ℕ`, equivalence of `U.IsSelective`, the partition selector property on
   `U`-small partitions into nonempty pieces, the `2`-coloring Ramsey property on pairs, and the
   analytic Ramsey cube property on `Descriptive.InfSubNat`, together with sharpness witnesses.

## Main declarations

- `Measurable.isSeparable_range`: Marczewski–Sikorski separable range theorem.
- `Descriptive.IsCompletelyURamsey`, `Descriptive.isCompletelyURamsey_def`,
  `Descriptive.isCompletelyURamsey_iff`, `Descriptive.IsCompletelyURamsey.compl`,
  `Descriptive.IsCompletelyURamsey.iUnion`: completely `U`-Ramsey subsets of `InfSubNat`.
- `Descriptive.IsURamseyNull`, `Descriptive.isURamseyNull_def`, `Descriptive.isURamseyNull_iff`,
  `Descriptive.IsURamseyNull.isCompletelyURamsey`, `Descriptive.IsURamseyNull.iUnion`:
  `U`-Ramsey-null subsets of `InfSubNat` and countable union closure.
- `Descriptive.exists_infSubNat_mem_ultrafilter_of_isSelective`: selective diagonalization lemma.
- `Descriptive.InfSubNat.uEllentuckBasis`, `Descriptive.InfSubNat.uEllentuckTopology`,
  `Descriptive.InfSubNat.isTopologicalBasis_uEllentuckBasis`,
  `Descriptive.InfSubNat.isOpen_uEllentuckTopology_ellentuckSet`,
  `Descriptive.InfSubNat.uEllentuckTopology_le_instTopologicalSpace`,
  `Descriptive.InfSubNat.baireSpace_uEllentuckTopology`: the Louveau–Mathias `U`-Ellentuck topology.
- `Descriptive.isCompletelyURamsey_of_isOpen_uEllentuckTopology`,
  `Descriptive.isCompletelyURamsey_of_isOpen`, `IsOpen.isCompletelyURamsey`,
  `Descriptive.isCompletelyURamsey_of_isClosed`,
  `Descriptive.isURamseyNull_iff_isNowhereDense_uEllentuckTopology`,
  `Descriptive.isURamseyNull_iff_isMeagre_uEllentuckTopology`,
  `Descriptive.isCompletelyURamsey_iff_baireMeasurableSet_uEllentuckTopology`,
  `Descriptive.isCompletelyURamsey_suslinKernel`: Baire property and Suslin-kernel preservation.
- `MeasureTheory.AnalyticSet.isCompletelyURamsey_of_isSelective`,
  `MeasureTheory.AnalyticSet.exists_infSubCube_mem_ultrafilter_of_isSelective`: Mathias's analytic
  Ramsey theorem.
- `Ultrafilter.isSelective_tfae`, `Ultrafilter.isSelective_iff_partition_selector`,
  `Ultrafilter.isSelective_iff_ramsey_pairs`, `Ultrafilter.isSelective_iff_analytic_ramsey`,
  `Ultrafilter.isSelective_iff_disjoint_cover_subsingleton`,
  `Ultrafilter.exists_isFree_not_analytic_ramsey`, `Descriptive.exists_not_isCompletelyURamsey`:
  four-way characterization of selective ultrafilters and sharpness witnesses.
-/

public section

section MarczewskiSikorski

open Set Cardinal MeasureTheory TopologicalSpace

private lemma mk_cantor_eq_continuum : #(ℕ → Bool) = 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.two_power_aleph0]

private lemma exists_injective_measurableSet_cantor_to_cantor :
    ∃ φ : {M : Set (ℕ → Bool) // MeasurableSet M} → (ℕ → Bool), Function.Injective φ := by
  classical
  have hex : ∀ (M : {M : Set (ℕ → Bool) // MeasurableSet M}), M.1.Nonempty →
      ∃ f : (ℕ → ℕ) → (ℕ → Bool), Continuous f ∧ Set.range f = M.1 := by
    rintro ⟨M, hM⟩ ⟨y₀, hy₀⟩
    dsimp only at hy₀ ⊢
    obtain ⟨γ, _, _, g, hg, hrg⟩ := analyticSet_iff_exists_polishSpace_range.mp hM.analyticSet
    rw [← hrg] at hy₀
    rcases hy₀ with ⟨z₀, _⟩
    have : Nonempty γ := ⟨z₀⟩
    obtain ⟨e, he_cont, he_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective γ
    exact ⟨g ∘ e, hg.comp he_cont, (he_surj.range_comp g).trans hrg⟩
  let d : ℕ → (ℕ → ℕ) := denseSeq (ℕ → ℕ)
  have hd : DenseRange d := denseRange_denseSeq (ℕ → ℕ)
  let φ : {M : Set (ℕ → Bool) // MeasurableSet M} → (ℕ → Bool) := fun M m ↦
    if h : M.1.Nonempty then
      match m with
      | 0 => true
      | r + 1 =>
        let p := Nat.pairEquiv.symm r
        (hex M h).choose (d p.1) p.2
    else false
  refine ⟨φ, fun M₁ M₂ hEq ↦ ?_⟩
  by_cases h₁ : M₁.1.Nonempty <;> by_cases h₂ : M₂.1.Nonempty
  · have hf₁ := (hex M₁ h₁).choose_spec
    have hf₂ := (hex M₂ h₂).choose_spec
    have hcomp : (hex M₁ h₁).choose ∘ d = (hex M₂ h₂).choose ∘ d := by
      funext k n
      have hm := congrFun hEq (Nat.pairEquiv (k, n) + 1)
      simpa [φ, h₁, h₂] using hm
    have hf_eq : (hex M₁ h₁).choose = (hex M₂ h₂).choose :=
      hd.equalizer hf₁.1 hf₂.1 hcomp
    exact Subtype.ext (hf₁.2.symm.trans (hf_eq ▸ hf₂.2))
  · have h0 := congrFun hEq 0
    simp [φ, h₁, h₂] at h0
  · have h0 := congrFun hEq 0
    simp [φ, h₁, h₂] at h0
  · exact Subtype.ext ((not_nonempty_iff_eq_empty.mp h₁).trans
      (not_nonempty_iff_eq_empty.mp h₂).symm)

private lemma exists_uncountable_separated_subset_of_not_isSeparable {Y : Type*}
    [PseudoMetricSpace Y] {R : Set Y} (hnot : ¬ IsSeparable R) :
    ∃ (δ : ℝ) (S : Set Y), 0 < δ ∧ S ⊆ R ∧ ¬ S.Countable ∧
      S.Pairwise (fun a b ↦ δ ≤ dist a b) := by
  classical
  have hex_max : ∀ n : ℕ, ∃ S : Set Y,
      Maximal (fun T ↦ T ⊆ R ∧ T.Pairwise (fun a b ↦ 1 / (n + 1 : ℝ) ≤ dist a b)) S := by
    intro n
    let 𝒮 : Set (Set Y) := {T | T ⊆ R ∧ T.Pairwise (fun a b ↦ 1 / (n + 1 : ℝ) ≤ dist a b)}
    refine zorn_subset 𝒮 fun c hc hchain ↦ ⟨⋃₀ c, ⟨sUnion_subset fun T hT ↦ (hc hT).1, ?_⟩,
      fun T hT ↦ subset_sUnion_of_mem hT⟩
    intro a ⟨T₁, hT₁c, ha₁⟩ b ⟨T₂, hT₂c, hb₂⟩ hab
    rcases hchain.total hT₁c hT₂c with hle | hle
    · exact (hc hT₂c).2 (hle ha₁) hb₂ hab
    · exact (hc hT₁c).2 ha₁ (hle hb₂) hab
  choose S hS using hex_max
  by_contra! hall
  refine hnot ⟨⋃ n : ℕ, S n, countable_iUnion fun n ↦ ?_, fun y hyR ↦ ?_⟩
  · have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact by_contra fun hunc ↦ hall (1 / (n + 1 : ℝ)) (S n) hpos (hS n).prop.1 hunc (hS n).prop.2
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    by_cases hyS : y ∈ S n
    · exact ⟨y, mem_iUnion.mpr ⟨n, hyS⟩, by simpa using hε⟩
    · by_contra! hfar
      have hins : insert y (S n) ⊆ R ∧
          (insert y (S n)).Pairwise (fun a b ↦ 1 / (n + 1 : ℝ) ≤ dist a b) := by
        refine ⟨insert_subset hyR (hS n).prop.1, ?_⟩
        rintro a (rfl | ha) b (rfl | hb) hab
        · exact False.elim (hab rfl)
        · exact hn.le.trans (hfar b (mem_iUnion.mpr ⟨n, hb⟩))
        · exact (hn.le.trans (hfar a (mem_iUnion.mpr ⟨n, ha⟩))).trans_eq (dist_comm b a)
        · exact (hS n).prop.2 ha hb hab
      exact hyS ((hS n).eq_of_subset hins (subset_insert y (S n)) ▸ mem_insert y (S n))

private lemma measurable_decide_mem {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    Measurable (fun x : X ↦ decide (x ∈ A)) := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · convert hA.compl
    ext x
    simp
  · convert hA
    ext x
    simp

namespace Measurable

/-- **Marczewski–Sikorski separable range theorem**: for any standard Borel space `X` (in
particular, any Polish space `X` equipped with its Borel `σ`-algebra), any pseudometric space `Y`
whose open sets are measurable (in particular, any metric space `Y` with its Borel `σ`-algebra),
and any measurable map `g : X → Y`, the range `Set.range g` is separable. -/
theorem isSeparable_range {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {g : X → Y} (hg : Measurable g) :
    IsSeparable (Set.range g) := by
  classical
  by_contra hnot
  obtain ⟨δ, S, hδ, hSR, hS_unc, hS_sep⟩ :=
    exists_uncountable_separated_subset_of_not_isSeparable hnot
  have haleph1_S : ℵ₁ ≤ #S :=
    Cardinal.aleph_one_le_iff.mpr (not_le.mp (mt Cardinal.le_aleph0_iff_set_countable.mp hS_unc))
  let I : Type := (ℵ₁ : Cardinal.{0}).out
  have hmkI : #I = ℵ₁ := Cardinal.mk_out ℵ₁
  have hliftI : Cardinal.lift.{_, 0} #I ≤ Cardinal.lift.{0, _} #S := by
    simpa [hmkI] using haleph1_S
  obtain ⟨ι⟩ := Cardinal.lift_mk_le'.mp hliftI
  have hI_le_cantor : Cardinal.lift.{0, 0} #I ≤ Cardinal.lift.{0, 0} #(ℕ → Bool) := by
    simpa only [Cardinal.lift_id, hmkI, mk_cantor_eq_continuum] using
      Cardinal.aleph_one_le_continuum
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hI_le_cantor
  let y : I → Y := fun ξ ↦ (ι ξ).1
  have hy_range : ∀ ξ : I, ∃ x : X, g x = y ξ := fun ξ ↦ hSR (ι ξ).2
  choose x₀ hx₀ using hy_range
  have hy_disj : ∀ {ξ η : I}, ξ ≠ η →
      Disjoint (Metric.ball (y ξ) (δ / 2)) (Metric.ball (y η) (δ / 2)) := by
    intro ξ η hne
    refine disjoint_left.mpr fun z hzξ hzη ↦ ?_
    have hsep : δ ≤ Dist.dist (y ξ) (y η) :=
      hS_sep (ι ξ).2 (ι η).2 (fun hEq ↦ hne (ι.injective (Subtype.ext hEq)))
    have hlt : Dist.dist (y ξ) (y η) < δ := by
      calc Dist.dist (y ξ) (y η)
        _ ≤ Dist.dist z (y ξ) + Dist.dist z (y η) := dist_triangle_left (y ξ) (y η) z
        _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hzξ) (Metric.mem_ball.mp hzη)
        _ = δ := add_halves δ
    exact hlt.not_ge hsep
  let U : ℕ → Set Y := fun n ↦ ⋃ ξ ∈ {ξ : I | e ξ n = true}, Metric.ball (y ξ) (δ / 2)
  have hU_meas : ∀ n : ℕ, MeasurableSet (g ⁻¹' U n) :=
    fun n ↦ hg (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet
  let F : X → (ℕ → Bool) := fun x n ↦ decide (x ∈ g ⁻¹' U n)
  have hF_meas : Measurable F :=
    measurable_pi_iff.mpr fun n ↦ measurable_decide_mem (hU_meas n)
  have hF_eq : ∀ (ξ : I) {x : X}, g x ∈ Metric.ball (y ξ) (δ / 2) → F x = e ξ := by
    intro ξ x hx
    funext n
    refine Bool.eq_iff_iff.mpr ?_
    simp only [F, decide_eq_true_eq, mem_preimage, U, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨η, hηn, hxη⟩ ↦ ?_, fun hξn ↦ ⟨ξ, hξn, hx⟩⟩
    have hEq : ξ = η := by_contra fun hne ↦ disjoint_left.mp (hy_disj hne) hx hxη
    exact hEq ▸ hηn
  have hAn_image : ∀ T : Set I, AnalyticSet (e '' T) := by
    intro T
    let D : Set X := g ⁻¹' (⋃ ξ ∈ T, Metric.ball (y ξ) (δ / 2))
    have hD_meas : MeasurableSet D :=
      hg (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet
    have hFD : F '' D = e '' T := by
      ext z
      simp only [mem_image, D, mem_preimage, mem_iUnion]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨ξ, hξT, hxξ⟩, rfl⟩
        exact ⟨ξ, hξT, (hF_eq ξ hxξ).symm⟩
      · rintro ⟨ξ, hξT, rfl⟩
        have hx₀_ball : g (x₀ ξ) ∈ Metric.ball (y ξ) (δ / 2) := by
          rw [hx₀ ξ, Metric.mem_ball, dist_self]
          linarith
        exact ⟨x₀ ξ, ⟨ξ, hξT, hx₀_ball⟩, hF_eq ξ hx₀_ball⟩
    rw [← hFD]
    exact hD_meas.analyticSet_image hF_meas
  have hmk_univ : #(e '' (univ : Set I)) = ℵ₁ := by
    rw [image_univ, ← Cardinal.mk_congr (Equiv.ofInjective e e.injective), hmkI]
  have hunc_univ : ¬ (e '' (univ : Set I)).Countable := by
    intro hcnt
    have hle := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    rw [hmk_univ] at hle
    exact not_lt_of_ge hle (Cardinal.aleph_one_le_iff.mp le_rfl)
  have haleph1_eq_cont : (ℵ₁ : Cardinal.{0}) = 𝔠 := by
    rw [← hmk_univ]
    exact (hAn_image univ).mk_eq_continuum_of_not_countable hunc_univ
  have hsep_borel : ∀ T : Set I,
      ∃ M : {M : Set (ℕ → Bool) // MeasurableSet M}, e ⁻¹' M.1 = T := by
    intro T
    have hdisj : Disjoint (e '' T) (e '' Tᶜ) :=
      disjoint_image_of_injective e.injective disjoint_compl_right
    obtain ⟨M, hsub, hdisjM, hM_meas⟩ :=
      (hAn_image T).measurablySeparable (hAn_image Tᶜ) hdisj
    refine ⟨⟨M, hM_meas⟩, ?_⟩
    ext ξ
    simp only [mem_preimage]
    exact ⟨fun hξM ↦ by_contra fun hξT ↦ disjoint_left.mp hdisjM ⟨ξ, hξT, rfl⟩ hξM,
      fun hξT ↦ hsub ⟨ξ, hξT, rfl⟩⟩
  choose sepBorel hsepBorel using hsep_borel
  have hsep_inj : Function.Injective sepBorel := fun T₁ T₂ hEq ↦ by
    rw [← hsepBorel T₁, ← hsepBorel T₂, hEq]
  obtain ⟨φ, hφ_inj⟩ := exists_injective_measurableSet_cantor_to_cantor
  have hpow_le : (2 : Cardinal.{0}) ^ (ℵ₁ : Cardinal.{0}) ≤ 𝔠 := by
    rw [← hmkI, ← Cardinal.mk_set, ← mk_cantor_eq_continuum]
    exact Cardinal.mk_le_of_injective (hφ_inj.comp hsep_inj)
  rw [haleph1_eq_cont] at hpow_le
  exact not_lt_of_ge hpow_le (Cardinal.cantor 𝔠)

end Measurable

end MarczewskiSikorski

section MathiasAnalyticRamsey

namespace Descriptive

open Set Filter TopologicalSpace

private lemma compl_mem_of_isFree {U : Ultrafilter ℕ} (hFree : U.IsFree) {S : Set ℕ}
    (hS : S.Finite) : Sᶜ ∈ U :=
  (Ultrafilter.isFree_iff U).mp hFree
    (Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hS))

private lemma infinite_of_mem_of_isFree {U : Ultrafilter ℕ} (hFree : U.IsFree) {X : Set ℕ}
    (hX : X ∈ U) : X.Infinite :=
  fun hfin ↦ U.empty_notMem
    (Set.inter_compl_self X ▸ Filter.inter_mem hX (compl_mem_of_isFree hFree hfin))

private def infSubNatOfMem {U : Ultrafilter ℕ} (hFree : U.IsFree) {X : Set ℕ}
    (hX : X ∈ U) : InfSubNat :=
  ⟨X, infinite_of_mem_of_isFree hFree hX⟩

private lemma dropFinset_mem_ultrafilter {U : Ultrafilter ℕ} (hFree : U.IsFree) {A : InfSubNat}
    (hAU : (A : Set ℕ) ∈ U) (s : Finset ℕ) : (A.dropFinset s : Set ℕ) ∈ U := by
  let F : Set ℕ := ⋃ a ∈ (s : Set ℕ), Set.Iic a
  have hF_fin : F.Finite := s.finite_toSet.biUnion fun a _ ↦ Set.finite_Iic a
  refine Filter.mem_of_superset (Filter.inter_mem hAU (compl_mem_of_isFree hFree hF_fin)) ?_
  rintro n ⟨hnA, hnF⟩
  refine InfSubNat.mem_dropFinset_iff.mpr ⟨hnA, fun a ha ↦ ?_⟩
  by_contra! hle
  exact hnF (Set.mem_biUnion ha hle)

/-- A subset `E ⊆ InfSubNat` is **completely `U`-Ramsey** for an ultrafilter `U : Ultrafilter ℕ` if
for every `s : Finset ℕ` and `A : InfSubNat` with `(A : Set ℕ) ∈ U` and `s < A`, there exists
`B : InfSubNat` with `(B : Set ℕ) ∈ U`, `(B : Set ℕ) ⊆ (A : Set ℕ)`, and either
`ellentuckSet s B ⊆ E` or `Disjoint (ellentuckSet s B) E`. -/
def IsCompletelyURamsey (U : Ultrafilter ℕ) (E : Set InfSubNat) : Prop :=
  ∀ (s : Finset ℕ) (A : InfSubNat), (A : Set ℕ) ∈ U → FinsetLtInfSub s A →
    ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧ (B : Set ℕ) ⊆ (A : Set ℕ) ∧
      (ellentuckSet s B ⊆ E ∨ Disjoint (ellentuckSet s B) E)

lemma isCompletelyURamsey_def (U : Ultrafilter ℕ) (E : Set InfSubNat) :
    IsCompletelyURamsey U E =
      (∀ (s : Finset ℕ) (A : InfSubNat), (A : Set ℕ) ∈ U → FinsetLtInfSub s A →
        ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧ (B : Set ℕ) ⊆ (A : Set ℕ) ∧
          (ellentuckSet s B ⊆ E ∨ Disjoint (ellentuckSet s B) E)) := by
  rfl

lemma isCompletelyURamsey_iff {U : Ultrafilter ℕ} {E : Set InfSubNat} :
    IsCompletelyURamsey U E ↔
      ∀ (s : Finset ℕ) (A : InfSubNat), (A : Set ℕ) ∈ U → FinsetLtInfSub s A →
        ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧ (B : Set ℕ) ⊆ (A : Set ℕ) ∧
          (ellentuckSet s B ⊆ E ∨ Disjoint (ellentuckSet s B) E) :=
  Iff.rfl

lemma isCompletelyURamsey_univ (U : Ultrafilter ℕ) : IsCompletelyURamsey U Set.univ :=
  fun _ A hAU _ ↦ ⟨A, hAU, Set.Subset.rfl, Or.inl (Set.subset_univ _)⟩

lemma isCompletelyURamsey_empty (U : Ultrafilter ℕ) : IsCompletelyURamsey U ∅ :=
  fun _ A hAU _ ↦ ⟨A, hAU, Set.Subset.rfl, Or.inr disjoint_bot_right⟩

/-- `IsCompletelyURamsey U` is closed under complementation. -/
theorem IsCompletelyURamsey.compl {U : Ultrafilter ℕ} {E : Set InfSubNat}
    (hE : IsCompletelyURamsey U E) : IsCompletelyURamsey U Eᶜ := by
  intro s A hAU hsA
  obtain ⟨B, hBU, hBA, hB⟩ := hE s A hAU hsA
  refine ⟨B, hBU, hBA, ?_⟩
  rcases hB with hsub | hdisj
  · exact Or.inr (disjoint_compl_right_iff_subset.mpr hsub)
  · exact Or.inl (Set.subset_compl_iff_disjoint_right.mpr hdisj)

@[grind =]
lemma isCompletelyURamsey_compl_iff {U : Ultrafilter ℕ} {E : Set InfSubNat} :
    IsCompletelyURamsey U Eᶜ ↔ IsCompletelyURamsey U E :=
  ⟨fun h ↦ compl_compl E ▸ h.compl, IsCompletelyURamsey.compl⟩

/-- A subset `N ⊆ InfSubNat` is **`U`-Ramsey-null** for an ultrafilter `U : Ultrafilter ℕ` if for
every `s : Finset ℕ` and `A : InfSubNat` with `(A : Set ℕ) ∈ U` and `s < A`, there exists
`B : InfSubNat` with `(B : Set ℕ) ∈ U`, `(B : Set ℕ) ⊆ (A : Set ℕ)`, and
`Disjoint (ellentuckSet s B) N`. -/
def IsURamseyNull (U : Ultrafilter ℕ) (N : Set InfSubNat) : Prop :=
  ∀ (s : Finset ℕ) (A : InfSubNat), (A : Set ℕ) ∈ U → FinsetLtInfSub s A →
    ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧ (B : Set ℕ) ⊆ (A : Set ℕ) ∧
      Disjoint (ellentuckSet s B) N

lemma isURamseyNull_def (U : Ultrafilter ℕ) (N : Set InfSubNat) :
    IsURamseyNull U N =
      (∀ (s : Finset ℕ) (A : InfSubNat), (A : Set ℕ) ∈ U → FinsetLtInfSub s A →
        ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧ (B : Set ℕ) ⊆ (A : Set ℕ) ∧
          Disjoint (ellentuckSet s B) N) := by
  rfl

lemma isURamseyNull_iff {U : Ultrafilter ℕ} {N : Set InfSubNat} :
    IsURamseyNull U N ↔
      ∀ (s : Finset ℕ) (A : InfSubNat), (A : Set ℕ) ∈ U → FinsetLtInfSub s A →
        ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧ (B : Set ℕ) ⊆ (A : Set ℕ) ∧
          Disjoint (ellentuckSet s B) N :=
  Iff.rfl

lemma isURamseyNull_empty (U : Ultrafilter ℕ) : IsURamseyNull U ∅ :=
  fun _ A hAU _ ↦ ⟨A, hAU, Set.Subset.rfl, disjoint_bot_right⟩

lemma IsURamseyNull.mono {U : Ultrafilter ℕ} {M N : Set InfSubNat}
    (hN : IsURamseyNull U N) (hMN : M ⊆ N) : IsURamseyNull U M := by
  intro s A hAU hsA
  obtain ⟨B, hBU, hBA, hdisj⟩ := hN s A hAU hsA
  exact ⟨B, hBU, hBA, hdisj.mono_right hMN⟩

/-- Every `U`-Ramsey-null subset of `InfSubNat` is completely `U`-Ramsey. -/
theorem IsURamseyNull.isCompletelyURamsey {U : Ultrafilter ℕ} {N : Set InfSubNat}
    (hN : IsURamseyNull U N) : IsCompletelyURamsey U N := by
  intro s A hAU hsA
  obtain ⟨B, hBU, hBA, hdisj⟩ := hN s A hAU hsA
  exact ⟨B, hBU, hBA, Or.inr hdisj⟩

/-- **Selective diagonalization lemma**: if `U : Ultrafilter ℕ` is selective and
`A : Finset ℕ → InfSubNat` satisfies `(A t : Set ℕ) ∈ U` for every `t : Finset ℕ`, then there exists
`B : InfSubNat` with `(B : Set ℕ) ∈ U` such that for every finite subset `t ⊆ (B : Set ℕ)` and every
`m ∈ B` strictly above `t`, one has `m ∈ A t`. -/
theorem exists_infSubNat_mem_ultrafilter_of_isSelective {U : Ultrafilter ℕ}
    (hU : U.IsSelective) (A : Finset ℕ → InfSubNat)
    (hAU : ∀ t : Finset ℕ, (A t : Set ℕ) ∈ U) :
    ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧
      ∀ t : Finset ℕ, (t : Set ℕ) ⊆ (B : Set ℕ) → ∀ m ∈ B, (∀ a ∈ t, a < m) → m ∈ A t := by
  classical
  let F : ℕ → Set ℕ := fun n ↦ ⋂ t ∈ (Finset.range (n + 1)).powerset, (A t : Set ℕ)
  have hFU : ∀ n : ℕ, F n ∈ U :=
    fun n ↦ (Filter.biInter_finset_mem _).mpr fun t _ ↦ hAU t
  obtain ⟨X₀, hX₀U, hX₀_fin⟩ :=
    (Ultrafilter.isPPoint_iff_pseudointersection.mp hU.isPPoint).2 F hFU
  let X₁ : Set ℕ := X₀ ∩ F 0
  have hX₁U : X₁ ∈ U := Filter.inter_mem hX₀U (hFU 0)
  have hfin : ∀ n : ℕ, (X₁ \ F n).Finite :=
    fun n ↦ (hX₀_fin n).subset fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  let g : ℕ → ℕ := fun n ↦ ((hfin n).toFinset.sup id) + 1
  have hg_mem : ∀ {n m : ℕ}, m ∈ X₁ → g n ≤ m → m ∈ F n := by
    intro n m hmX₁ hle
    by_contra hmF
    have hm_to : m ∈ (hfin n).toFinset := (hfin n).mem_toFinset.mpr ⟨hmX₁, hmF⟩
    have hlt : m < g n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm_to)
    exact hlt.not_ge hle
  let k : ℕ → ℕ := fun r ↦ Nat.rec 0 (fun _ acc ↦ max (acc + 1) (g acc)) r
  have hk_zero : k 0 = 0 := rfl
  have hk_succ : ∀ r : ℕ, k (r + 1) = max (k r + 1) (g (k r)) := fun _ ↦ rfl
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun r ↦ by
    rw [hk_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self (k r)) (le_max_left _ _)
  have hg_le_k : ∀ r : ℕ, g (k r) ≤ k (r + 1) := fun r ↦ by
    rw [hk_succ]
    exact le_max_right _ _
  let I : ℕ → Set ℕ := fun r ↦ Set.Ico (k r) (k (r + 1))
  have hI_disj_lt : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → Disjoint (I r₁) (I r₂) := by
    intro r₁ r₂ hlt
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hle : k (r₁ + 1) ≤ k r₂ := hk_strict.monotone (Nat.succ_le_of_lt hlt)
    exact (hx₁.2.trans_le hle).not_ge hx₂.1
  have hpartI : Filter.IsFiniteNatPartition I := by
    refine Filter.isFiniteNatPartition_iff.mpr
      ⟨fun _ ↦ Set.finite_Ico _ _, fun r₁ r₂ hne ↦ ?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
    · exact (lt_or_gt_of_ne hne).elim hI_disj_lt fun h ↦ (hI_disj_lt h).symm
    · have hex : ∃ r : ℕ, x < k (r + 1) :=
        ⟨x, (Nat.lt_succ_self x).trans_le (hk_strict.id_le (x + 1))⟩
      refine Set.mem_iUnion.mpr ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      cases hr : Nat.find hex with
      | zero => simp [hk_zero]
      | succ d => exact le_of_not_gt (Nat.find_min hex (hr ▸ Nat.lt_succ_self d))
  obtain ⟨Y, hYU, hsel⟩ :=
    (Ultrafilter.isQPoint_iff_forall_finite_partition_selector.mp hU.isQPoint).2 I hpartI
  let E₀ : Set ℕ := ⋃ j : ℕ, I (2 * j)
  let E₁ : Set ℕ := ⋃ j : ℕ, I (2 * j + 1)
  have hE_union : E₀ ∪ E₁ = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hxU : x ∈ ⋃ r : ℕ, I r := (Filter.isFiniteNatPartition_iff.mp hpartI).2.2.symm ▸ mem_univ x
    obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxU
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · refine Or.inl (Set.mem_iUnion.mpr ⟨r / 2, ?_⟩)
      rwa [show 2 * (r / 2) = r by omega]
    · refine Or.inr (Set.mem_iUnion.mpr ⟨r / 2, ?_⟩)
      rwa [show 2 * (r / 2) + 1 = r by omega]
  have hex_p : ∃ p < 2, (⋃ j : ℕ, I (2 * j + p)) ∈ U := by
    have hunionU : E₀ ∪ E₁ ∈ U := hE_union.symm ▸ Filter.univ_mem
    rcases Ultrafilter.union_mem_iff.mp hunionU with h0 | h1
    · exact ⟨0, by omega, by simpa [E₀] using h0⟩
    · exact ⟨1, by omega, h1⟩
  obtain ⟨p, hp_lt, hEpU⟩ := hex_p
  let S : Set ℕ := X₁ ∩ (Y ∩ ⋃ j : ℕ, I (2 * j + p))
  have hSU : S ∈ U := Filter.inter_mem hX₁U (Filter.inter_mem hYU hEpU)
  let B : InfSubNat := infSubNatOfMem hU.isFree hSU
  refine ⟨B, hSU, fun t htB m hmB hmt ↦ ?_⟩
  have hmS : m ∈ S := hmB
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · have hmF0 : m ∈ F 0 := hmS.1.2
    have hempty : (∅ : Finset ℕ) ∈ (Finset.range 1).powerset := Finset.empty_mem_powerset _
    exact Set.mem_iInter₂.mp hmF0 ∅ hempty
  · let a₀ : ℕ := t.max' ht_ne
    have ha₀_t : a₀ ∈ t := t.max'_mem ht_ne
    have ha₀_S : a₀ ∈ S := htB ha₀_t
    have ha₀_lt_m : a₀ < m := hmt a₀ ha₀_t
    obtain ⟨j₁, ha₀I⟩ := Set.mem_iUnion.mp ha₀_S.2.2
    obtain ⟨j₂, hmI⟩ := Set.mem_iUnion.mp hmS.2.2
    let r₁ : ℕ := 2 * j₁ + p
    let r₂ : ℕ := 2 * j₂ + p
    have hj₁_lt_j₂ : j₁ < j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact hlt
      · have hfin_r₁ : (Y ∩ I r₁).Finite := (Set.finite_Ico _ _).subset Set.inter_subset_right
        have hEq_am : a₀ = m := (Set.ncard_le_one_iff hfin_r₁).mp (hsel r₁)
          ⟨ha₀_S.2.1, ha₀I⟩ ⟨hmS.2.1, hmI⟩
        exact False.elim (ha₀_lt_m.ne hEq_am)
      · have hr_le : r₂ + 1 ≤ r₁ := by omega
        have hm_lt_a₀ : m < a₀ :=
          (hmI.2.trans_le (hk_strict.monotone hr_le)).trans_le ha₀I.1
        exact False.elim (ha₀_lt_m.not_gt hm_lt_a₀)
    have hr_gap : r₁ + 2 ≤ r₂ := by omega
    have hg_le_m : g (k (r₁ + 1)) ≤ m :=
      ((hg_le_k (r₁ + 1)).trans (hk_strict.monotone hr_gap)).trans hmI.1
    have hmF : m ∈ F (k (r₁ + 1)) := hg_mem hmS.1 hg_le_m
    have ht_pow : t ∈ (Finset.range (k (r₁ + 1) + 1)).powerset := by
      refine Finset.mem_powerset.mpr fun a hat ↦ Finset.mem_range.mpr ?_
      have ha_le : a ≤ a₀ := t.le_max' a hat
      have ha₀_lt : a₀ < k (r₁ + 1) := ha₀I.2
      omega
    exact Set.mem_iInter₂.mp hmF t ht_pow

private lemma exists_infSubNat_mem_forall_subset_dropFinset {U : Ultrafilter ℕ}
    (hU : U.IsSelective) {P : Finset ℕ → InfSubNat → Prop}
    (hP_mono : ∀ t {Y Z : InfSubNat}, (Z : Set ℕ) ⊆ (Y : Set ℕ) → P t Y → P t Z)
    (hP_dense : ∀ t (Y : InfSubNat), (Y : Set ℕ) ∈ U → FinsetLtInfSub t Y →
      ∃ Z : InfSubNat, (Z : Set ℕ) ∈ U ∧ (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ P t Z)
    (s₀ : Finset ℕ) {A₀ : InfSubNat} (hA₀U : (A₀ : Set ℕ) ∈ U) :
    ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧ (B : Set ℕ) ⊆ (A₀ : Set ℕ) ∧
      ∀ t : Finset ℕ, s₀ ⊆ t → (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (B : Set ℕ) →
        P t (B.dropFinset t) := by
  have hexW : ∀ t : Finset ℕ,
      ∃ W : InfSubNat, (W : Set ℕ) ∈ U ∧ (W : Set ℕ) ⊆ (A₀.dropFinset t : Set ℕ) ∧ P t W :=
    fun t ↦ hP_dense t (A₀.dropFinset t)
      (dropFinset_mem_ultrafilter hU.isFree hA₀U t) (A₀.finsetLtInfSub_dropFinset t)
  choose W hWU _ hPW using hexW
  obtain ⟨B₀, hB₀U, hB₀_diag⟩ :=
    exists_infSubNat_mem_ultrafilter_of_isSelective hU (fun v ↦ W (s₀ ∪ v)) (fun v ↦ hWU (s₀ ∪ v))
  let B : InfSubNat := infSubNatOfMem hU.isFree (Filter.inter_mem hB₀U hA₀U)
  refine ⟨B, Filter.inter_mem hB₀U hA₀U, Set.inter_subset_right, fun t hst htB ↦ ?_⟩
  let v : Finset ℕ := t \ s₀
  have hv_sub : (v : Set ℕ) ⊆ (B₀ : Set ℕ) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxt, hxs₀⟩
    exact ((htB hxt).resolve_left hxs₀).1
  have hst_eq : s₀ ∪ v = t := Finset.union_sdiff_of_subset hst
  have hdrop_sub : (B.dropFinset t : Set ℕ) ⊆ (W t : Set ℕ) := by
    intro m hm
    rcases InfSubNat.mem_dropFinset_iff.mp hm with ⟨hmB, hmt⟩
    have hmW := hB₀_diag v hv_sub m hmB.1 fun a hav ↦ hmt a (Finset.sdiff_subset hav)
    rwa [hst_eq] at hmW
  exact hP_mono t hdrop_sub (hPW t)

private lemma exists_infSubNat_mem_forall_lt_disjoint_of_isURamseyNull {U : Ultrafilter ℕ}
    {N : ℕ → Set InfSubNat} (hN : ∀ k : ℕ, IsURamseyNull U (N k)) (t : Finset ℕ) (n : ℕ) :
    ∀ A : InfSubNat, (A : Set ℕ) ∈ U → FinsetLtInfSub t A →
      ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧ (B : Set ℕ) ⊆ (A : Set ℕ) ∧
        ∀ k < n, Disjoint (ellentuckSet t B) (N k) := by
  induction n with
  | zero =>
    exact fun A hAU _ ↦ ⟨A, hAU, Set.Subset.rfl, fun _ hk ↦ False.elim (Nat.not_lt_zero _ hk)⟩
  | succ n ih =>
    intro A hAU htA
    obtain ⟨B₁, hB₁U, hB₁A, hB₁⟩ := ih A hAU htA
    obtain ⟨B₂, hB₂U, hB₂B₁, hB₂⟩ := hN n t B₁ hB₁U (htA.mono_right hB₁A)
    refine ⟨B₂, hB₂U, hB₂B₁.trans hB₁A, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (hB₁ k hlt).mono_left (ellentuckSet_mono_right t hB₂B₁)
    · exact hB₂

/-- For any selective ultrafilter `U : Ultrafilter ℕ`, `IsURamseyNull U` is closed under countable
unions. -/
theorem IsURamseyNull.iUnion {U : Ultrafilter ℕ} (hU : U.IsSelective)
    {N : ℕ → Set InfSubNat} (hN : ∀ n : ℕ, IsURamseyNull U (N n)) :
    IsURamseyNull U (⋃ n : ℕ, N n) := by
  intro s₀ A₀ hA₀U _
  let P : Finset ℕ → InfSubNat → Prop := fun t W ↦
    ∀ k ≤ t.card, Disjoint (ellentuckSet t W) (N k)
  have hP_mono : ∀ t {Y Z : InfSubNat}, (Z : Set ℕ) ⊆ (Y : Set ℕ) → P t Y → P t Z :=
    fun t _ _ hZY hPY k hk ↦ (hPY k hk).mono_left (ellentuckSet_mono_right t hZY)
  have hP_dense : ∀ t (Y : InfSubNat), (Y : Set ℕ) ∈ U → FinsetLtInfSub t Y →
      ∃ Z : InfSubNat, (Z : Set ℕ) ∈ U ∧ (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ P t Z := by
    intro t Y hYU htY
    obtain ⟨Z, hZU, hZY, hZ⟩ :=
      exists_infSubNat_mem_forall_lt_disjoint_of_isURamseyNull hN t (t.card + 1) Y hYU htY
    exact ⟨Z, hZU, hZY, fun k hk ↦ hZ k (Nat.lt_succ_of_le hk)⟩
  obtain ⟨B, hBU, hBA₀, hPB⟩ :=
    exists_infSubNat_mem_forall_subset_dropFinset hU hP_mono hP_dense s₀ hA₀U
  refine ⟨B, hBU, hBA₀, Set.disjoint_left.mpr fun X hX hXUnion ↦ ?_⟩
  obtain ⟨k, hXk⟩ := Set.mem_iUnion.mp hXUnion
  let m : ℕ := max s₀.card k
  let t : Finset ℕ := X.initialFinset m
  have hst : s₀ ⊆ t := subset_initialFinset_of_mem_ellentuckSet hX (le_max_left _ _)
  have htB : (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (B : Set ℕ) :=
    coe_initialFinset_subset_union_of_mem_ellentuckSet hX m
  have hXt : X ∈ ellentuckSet t (B.dropFinset t) :=
    mem_ellentuckSet_initialFinset_dropFinset hX (le_max_left _ _)
  have hk_le : k ≤ t.card := (X.card_initialFinset m).symm ▸ le_max_right s₀.card k
  exact Set.disjoint_left.mp (hPB t hst htB k hk_le) hXt hXk

namespace InfSubNat

/-- The **`U`-Ellentuck basis** `{[s, A] | (A : Set ℕ) ∈ U ∧ s < A}` on `InfSubNat` associated to an
ultrafilter `U : Ultrafilter ℕ`. -/
def uEllentuckBasis (U : Ultrafilter ℕ) : Set (Set InfSubNat) :=
  {V : Set InfSubNat |
    ∃ (s : Finset ℕ) (A : InfSubNat), (A : Set ℕ) ∈ U ∧ FinsetLtInfSub s A ∧ V = ellentuckSet s A}

lemma uEllentuckBasis_def (U : Ultrafilter ℕ) :
    uEllentuckBasis U =
      {V : Set InfSubNat | ∃ (s : Finset ℕ) (A : InfSubNat),
        (A : Set ℕ) ∈ U ∧ FinsetLtInfSub s A ∧ V = ellentuckSet s A} := by
  rfl

lemma mem_uEllentuckBasis_iff {U : Ultrafilter ℕ} {V : Set InfSubNat} :
    V ∈ uEllentuckBasis U ↔
      ∃ (s : Finset ℕ) (A : InfSubNat),
        (A : Set ℕ) ∈ U ∧ FinsetLtInfSub s A ∧ V = ellentuckSet s A :=
  Iff.rfl

/-- The **`U`-Ellentuck topology** (Louveau–Mathias topology) on `InfSubNat`, generated by
`InfSubNat.uEllentuckBasis U`. -/
@[instance_reducible]
def uEllentuckTopology (U : Ultrafilter ℕ) : TopologicalSpace InfSubNat :=
  TopologicalSpace.generateFrom (uEllentuckBasis U)

lemma uEllentuckTopology_def (U : Ultrafilter ℕ) :
    uEllentuckTopology U = TopologicalSpace.generateFrom (uEllentuckBasis U) := by
  rfl

/-- For any free ultrafilter `U : Ultrafilter ℕ`, `InfSubNat.uEllentuckBasis U` is a topological
basis of `InfSubNat.uEllentuckTopology U`. -/
theorem isTopologicalBasis_uEllentuckBasis {U : Ultrafilter ℕ} (hFree : U.IsFree) :
    @IsTopologicalBasis InfSubNat (uEllentuckTopology U) (uEllentuckBasis U) := by
  refine @IsTopologicalBasis.mk InfSubNat (uEllentuckTopology U) (uEllentuckBasis U) ?_ ?_ rfl
  · rintro _ ⟨s₁, A₁, hA₁U, _, rfl⟩ _ ⟨s₂, A₂, hA₂U, _, rfl⟩ X ⟨hX₁, hX₂⟩
    let m : ℕ := max s₁.card s₂.card
    let t : Finset ℕ := X.initialFinset m
    have h₁U : (A₁.dropFinset t : Set ℕ) ∈ U := dropFinset_mem_ultrafilter hFree hA₁U t
    have h₂U : (A₂.dropFinset t : Set ℕ) ∈ U := dropFinset_mem_ultrafilter hFree hA₂U t
    let B : InfSubNat := infSubNatOfMem hFree (Filter.inter_mem h₁U h₂U)
    have htB : FinsetLtInfSub t B :=
      (A₁.finsetLtInfSub_dropFinset t).mono_right Set.inter_subset_left
    have hXt₁ : X ∈ ellentuckSet t (A₁.dropFinset t) :=
      mem_ellentuckSet_initialFinset_dropFinset hX₁ (le_max_left _ _)
    have hXt₂ : X ∈ ellentuckSet t (A₂.dropFinset t) :=
      mem_ellentuckSet_initialFinset_dropFinset hX₂ (le_max_right _ _)
    have hXB : X ∈ ellentuckSet t B := ⟨hXt₁.1, fun n hn ↦ ⟨hXt₁.2 hn, hXt₂.2 hn⟩⟩
    refine ⟨ellentuckSet t B, ⟨t, B, Filter.inter_mem h₁U h₂U, htB, rfl⟩, hXB,
      Set.subset_inter ?_ ?_⟩
    · exact (ellentuckSet_mono_right t Set.inter_subset_left).trans
        (ellentuckSet_initialFinset_dropFinset_subset hX₁ (le_max_left _ _))
    · exact (ellentuckSet_mono_right t Set.inter_subset_right).trans
        (ellentuckSet_initialFinset_dropFinset_subset hX₂ (le_max_right _ _))
  · refine Set.eq_univ_of_forall fun _ ↦ Set.mem_sUnion.mpr ⟨Set.univ, ?_, trivial⟩
    refine ⟨∅, InfSubNat.univ, Filter.univ_mem, finsetLtInfSub_empty _, ?_⟩
    rw [ellentuckSet_univ, infSubCylinder_empty]

/-- For any free ultrafilter `U : Ultrafilter ℕ`, every `ellentuckSet s A` with `(A : Set ℕ) ∈ U` is
open in `InfSubNat.uEllentuckTopology U`. -/
theorem isOpen_uEllentuckTopology_ellentuckSet {U : Ultrafilter ℕ} (hFree : U.IsFree)
    (s : Finset ℕ) {A : InfSubNat} (hAU : (A : Set ℕ) ∈ U) :
    @IsOpen InfSubNat (uEllentuckTopology U) (ellentuckSet s A) := by
  rw [ellentuckSet_eq_ellentuckSet_dropFinset s A]
  exact TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨s, A.dropFinset s, dropFinset_mem_ultrafilter hFree hAU s, A.finsetLtInfSub_dropFinset s, rfl⟩

/-- For any free ultrafilter `U : Ultrafilter ℕ`, `InfSubNat.uEllentuckTopology U` refines the
Polish topology on `InfSubNat`. -/
theorem uEllentuckTopology_le_instTopologicalSpace {U : Ultrafilter ℕ} (hFree : U.IsFree) :
    uEllentuckTopology U ≤ instTopologicalSpace := by
  rw [isTopologicalBasis_range_infSubCylinder.eq_generateFrom]
  refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
  rintro _ ⟨s, rfl⟩
  rw [← ellentuckSet_univ s]
  exact isOpen_uEllentuckTopology_ellentuckSet hFree s Filter.univ_mem

end InfSubNat

private def uRejects (U : Ultrafilter ℕ) (E : Set InfSubNat) (s : Finset ℕ)
    (A : InfSubNat) : Prop :=
  ∀ B : InfSubNat, (B : Set ℕ) ∈ U → (B : Set ℕ) ⊆ (A : Set ℕ) → ¬ ellentuckSet s B ⊆ E

private lemma uRejects_mono_right {U : Ultrafilter ℕ} {E : Set InfSubNat} {s : Finset ℕ}
    {A B : InfSubNat} (h : uRejects U E s A) (hBA : (B : Set ℕ) ⊆ (A : Set ℕ)) :
    uRejects U E s B :=
  fun C hCU hCB ↦ h C hCU (hCB.trans hBA)

private lemma exists_subset_uDecides (U : Ultrafilter ℕ) (E : Set InfSubNat) (s : Finset ℕ)
    {A : InfSubNat} (hAU : (A : Set ℕ) ∈ U) :
    ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧ (B : Set ℕ) ⊆ (A : Set ℕ) ∧
      (ellentuckSet s B ⊆ E ∨ uRejects U E s B) := by
  by_cases h : ∃ B : InfSubNat, (B : Set ℕ) ∈ U ∧ (B : Set ℕ) ⊆ (A : Set ℕ) ∧ ellentuckSet s B ⊆ E
  · obtain ⟨B, hBU, hBA, hAcc⟩ := h
    exact ⟨B, hBU, hBA, Or.inl hAcc⟩
  · push Not at h
    exact ⟨A, hAU, Set.Subset.rfl, Or.inr h⟩

private lemma accepts_of_forall_mem_accepts_insert_local {E : Set InfSubNat} {s : Finset ℕ}
    {Y : InfSubNat} (hsY : FinsetLtInfSub s Y)
    (h : ∀ b ∈ Y, ellentuckSet (insert b s) (Y.dropFinset (insert b s)) ⊆ E) :
    ellentuckSet s Y ⊆ E := by
  intro X hX
  rcases mem_ellentuckSet_iff.mp hX with ⟨hX₁, hX₂⟩
  have hs_eq : (s : Set ℕ) = {n : ℕ | n ∈ X ∧ n < X.enum s.card} :=
    isNatInitialSegment_coe_iff_eq_setOf_lt_enum_card.mp hX₁
  have hnot_s : X.enum s.card ∉ (s : Set ℕ) := fun hm ↦ (hs_eq ▸ hm).2.false
  have hbY : X.enum s.card ∈ Y := hX₂ ⟨X.enum_mem s.card, hnot_s⟩
  have hinit : insert (X.enum s.card) s = X.initialFinset (s.card + 1) := by
    ext n
    simp only [Finset.mem_insert, InfSubNat.mem_initialFinset]
    rw [← Finset.mem_coe, hs_eq, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨hnX, hlt⟩)
      · exact ⟨X.enum_mem s.card, X.enum_lt_enum.mpr (Nat.lt_succ_self s.card)⟩
      · exact ⟨hnX, hlt.trans (X.enum_lt_enum.mpr (Nat.lt_succ_self s.card))⟩
    · rintro ⟨hnX, hlt⟩
      rcases (X.le_enum_of_lt_enum_succ hlt hnX).eq_or_lt with hEq | hlt'
      · exact Or.inl hEq
      · exact Or.inr ⟨hnX, hlt'⟩
  have hX_ins : X ∈ ellentuckSet (insert (X.enum s.card) s) (Y.dropUpTo (X.enum s.card)) := by
    rw [hinit, mem_ellentuckSet_iff]
    refine ⟨X.isNatInitialSegment_initialFinset (s.card + 1), fun n ⟨hnX, hnt⟩ ↦ ?_⟩
    rw [← hinit, Finset.coe_insert, Set.mem_insert_iff, not_or] at hnt
    refine InfSubNat.mem_dropUpTo_iff.mpr ⟨hX₂ ⟨hnX, hnt.2⟩, ?_⟩
    by_contra! hle
    rcases hle.eq_or_lt with hEq | hlt
    · exact hnt.1 hEq
    · exact hnt.2 (hs_eq.symm ▸ ⟨hnX, hlt⟩)
  rw [← Y.dropFinset_insert_eq_dropUpTo_of_finsetLtInfSub hsY hbY] at hX_ins
  exact h (X.enum s.card) hbY hX_ins

private lemma exists_forall_dropFinset_uRejects {U : Ultrafilter ℕ} (hU : U.IsSelective)
    {E : Set InfSubNat} {s₀ : Finset ℕ} {A₀ : InfSubNat} (hA₀U : (A₀ : Set ℕ) ∈ U)
    (hs₀ : FinsetLtInfSub s₀ A₀) (hRej : uRejects U E s₀ A₀) :
    ∃ Z : InfSubNat, (Z : Set ℕ) ∈ U ∧ (Z : Set ℕ) ⊆ (A₀ : Set ℕ) ∧
      ∀ t : Finset ℕ, s₀ ⊆ t → (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) →
        uRejects U E t (Z.dropFinset t) := by
  obtain ⟨Z₁, hZ₁U, hZ₁A₀, hDec₁⟩ :=
    exists_infSubNat_mem_forall_subset_dropFinset hU
      (P := fun t W ↦ ellentuckSet t W ⊆ E ∨ uRejects U E t W)
      (fun t _ _ hZY hD ↦ hD.imp ((ellentuckSet_mono_right t hZY).trans ·)
        (fun hR ↦ uRejects_mono_right hR hZY))
      (fun t Y hYU _ ↦ exists_subset_uDecides U E t hYU) s₀ hA₀U
  let Q : Finset ℕ → InfSubNat → Prop := fun t W ↦
    (∀ b ∈ W, ellentuckSet (insert b t) (Z₁.dropFinset (insert b t)) ⊆ E) ∨
      (∀ b ∈ W, ¬ ellentuckSet (insert b t) (Z₁.dropFinset (insert b t)) ⊆ E)
  have hQ_mono : ∀ t {Y Z : InfSubNat}, (Z : Set ℕ) ⊆ (Y : Set ℕ) → Q t Y → Q t Z :=
    fun _ _ _ hZY hQ ↦ hQ.imp (fun h₁ b hb ↦ h₁ b (hZY hb)) (fun h₂ b hb ↦ h₂ b (hZY hb))
  have hQ_dense : ∀ t (Y : InfSubNat), (Y : Set ℕ) ∈ U → FinsetLtInfSub t Y →
      ∃ Z : InfSubNat, (Z : Set ℕ) ∈ U ∧ (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧ Q t Z := by
    intro t Y hYU _
    let S₁ : Set ℕ :=
      {b ∈ (Y : Set ℕ) | ellentuckSet (insert b t) (Z₁.dropFinset (insert b t)) ⊆ E}
    let S₂ : Set ℕ :=
      {b ∈ (Y : Set ℕ) | ¬ ellentuckSet (insert b t) (Z₁.dropFinset (insert b t)) ⊆ E}
    have hUnion : S₁ ∪ S₂ = (Y : Set ℕ) := by
      ext b
      simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, SetLike.mem_coe]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hb ↦ (em _).elim (fun h ↦ Or.inl ⟨hb, h⟩) (fun h ↦ Or.inr ⟨hb, h⟩)⟩
    rcases Ultrafilter.union_mem_iff.mp (hUnion.symm ▸ hYU) with hS₁U | hS₂U
    · exact ⟨infSubNatOfMem hU.isFree hS₁U, hS₁U, fun _ hb ↦ hb.1, Or.inl fun _ hb ↦ hb.2⟩
    · exact ⟨infSubNatOfMem hU.isFree hS₂U, hS₂U, fun _ hb ↦ hb.1, Or.inr fun _ hb ↦ hb.2⟩
  obtain ⟨Z, hZU, hZZ₁, hQZ⟩ :=
    exists_infSubNat_mem_forall_subset_dropFinset hU hQ_mono hQ_dense s₀ hZ₁U
  refine ⟨Z, hZU, hZZ₁.trans hZ₁A₀, ?_⟩
  have hstep : ∀ t : Finset ℕ, s₀ ⊆ t → (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) →
      uRejects U E t (Z.dropFinset t) →
      ∀ b ∈ Z.dropFinset t, uRejects U E (insert b t) (Z.dropFinset (insert b t)) := by
    intro t hst htZ hRej_t b hb
    have h_not_all_acc : ¬ ∀ c ∈ Z.dropFinset t,
        ellentuckSet (insert c t) (Z₁.dropFinset (insert c t)) ⊆ E := by
      intro hall
      apply hRej_t (Z.dropFinset t) (dropFinset_mem_ultrafilter hU.isFree hZU t) Set.Subset.rfl
      apply accepts_of_forall_mem_accepts_insert_local (Z.finsetLtInfSub_dropFinset t)
      intro c hc
      rw [InfSubNat.dropFinset_dropFinset, Finset.union_insert,
        Finset.union_eq_left.mpr (Finset.Subset.refl t)]
      exact (ellentuckSet_mono_right (insert c t)
        (InfSubNat.dropFinset_mono_left hZZ₁ (insert c t))).trans (hall c hc)
    have h_none_acc : ∀ c ∈ Z.dropFinset t,
        ¬ ellentuckSet (insert c t) (Z₁.dropFinset (insert c t)) ⊆ E :=
      (hQZ t hst htZ).resolve_left h_not_all_acc
    have hbZ : b ∈ (Z : Set ℕ) := (InfSubNat.mem_dropFinset_iff.mp hb).1
    have h_ins_sub : ((insert b t : Finset ℕ) : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z₁ : Set ℕ) := by
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨Or.inr (hZZ₁ hbZ), htZ.trans (Set.union_subset_union_right _ hZZ₁)⟩
    rcases hDec₁ (insert b t) (hst.trans (Finset.subset_insert b t)) h_ins_sub with
      hAcc_ins | hRej_ins
    · exact False.elim (h_none_acc b hb hAcc_ins)
    · exact uRejects_mono_right hRej_ins (InfSubNat.dropFinset_mono_left hZZ₁ (insert b t))
  have hmain : ∀ k : ℕ, ∀ t : Finset ℕ, (t \ s₀).card = k →
      s₀ ⊆ t → (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) → uRejects U E t (Z.dropFinset t) := by
    intro k
    induction k with
    | zero =>
      intro t hcard hst _
      have hEq : t = s₀ := Finset.Subset.antisymm
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)) hst
      rw [hEq]
      exact uRejects_mono_right hRej ((Z.dropFinset_subset s₀).trans (hZZ₁.trans hZ₁A₀))
    | succ k ih =>
      intro t hcard hst htZ
      have hne : (t \ s₀).Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos k)
      let b : ℕ := (t \ s₀).max' hne
      have hb_sdiff : b ∈ t \ s₀ := Finset.max'_mem (t \ s₀) hne
      have hb_t : b ∈ t := (Finset.mem_sdiff.mp hb_sdiff).1
      have hb_not_s₀ : b ∉ s₀ := (Finset.mem_sdiff.mp hb_sdiff).2
      let t' : Finset ℕ := t.erase b
      have hst' : s₀ ⊆ t' := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxb ↦ hb_not_s₀ (hxb ▸ hx), hst hx⟩
      have ht'Z : (t' : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) :=
        (Finset.coe_subset.mpr (Finset.erase_subset b t)).trans htZ
      have hsdiff_eq : t' \ s₀ = (t \ s₀).erase b := by
        ext x; simp only [t', Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hcard' : (t' \ s₀).card = k := by
        rw [hsdiff_eq, Finset.card_erase_of_mem hb_sdiff, hcard, Nat.add_sub_cancel]
      have hRej_t' : uRejects U E t' (Z.dropFinset t') := ih t' hcard' hst' ht'Z
      have hb_Z : b ∈ (Z : Set ℕ) := (htZ hb_t).resolve_left hb_not_s₀
      have hb_drop : b ∈ Z.dropFinset t' := by
        refine InfSubNat.mem_dropFinset_iff.mpr ⟨hb_Z, fun a ha ↦ ?_⟩
        have ha_ne_b : a ≠ b := (Finset.mem_erase.mp ha).1
        have ha_t : a ∈ t := (Finset.mem_erase.mp ha).2
        by_cases ha_s₀ : a ∈ s₀
        · exact finsetLtInfSub_iff.mp hs₀ a ha_s₀ b (hZ₁A₀ (hZZ₁ hb_Z))
        · exact lt_of_le_of_ne (Finset.le_max' (t \ s₀) a (Finset.mem_sdiff.mpr ⟨ha_t, ha_s₀⟩))
            ha_ne_b
      have hRej_ins := hstep t' hst' ht'Z hRej_t' b hb_drop
      rwa [Finset.insert_erase hb_t] at hRej_ins
  exact fun t hst htZ ↦ hmain (t \ s₀).card t rfl hst htZ

/-- For any selective ultrafilter `U : Ultrafilter ℕ`, every subset `O ⊆ InfSubNat` open in
`InfSubNat.uEllentuckTopology U` is completely `U`-Ramsey. -/
theorem isCompletelyURamsey_of_isOpen_uEllentuckTopology {U : Ultrafilter ℕ}
    (hU : U.IsSelective) {O : Set InfSubNat}
    (hO : @IsOpen InfSubNat (InfSubNat.uEllentuckTopology U) O) :
    IsCompletelyURamsey U O := by
  let : TopologicalSpace InfSubNat := InfSubNat.uEllentuckTopology U
  intro s₀ A₀ hA₀U hs₀
  obtain ⟨Z₁, hZ₁U, hZ₁A₀, hDec⟩ := exists_subset_uDecides U O s₀ hA₀U
  rcases hDec with hAcc | hRej
  · exact ⟨Z₁, hZ₁U, hZ₁A₀, Or.inl hAcc⟩
  · obtain ⟨Z, hZU, hZZ₁, hRejZ⟩ :=
      exists_forall_dropFinset_uRejects hU hZ₁U (hs₀.mono_right hZ₁A₀) hRej
    refine ⟨Z, hZU, hZZ₁.trans hZ₁A₀, Or.inr (Set.disjoint_left.mpr fun X hX hXO ↦ ?_)⟩
    obtain ⟨_, hrW_mem, hXrW, hrWO⟩ :=
      (IsTopologicalBasis.mem_nhds_iff (InfSubNat.isTopologicalBasis_uEllentuckBasis hU.isFree)).mp
        (hO.mem_nhds hXO)
    obtain ⟨r, W, hWU, _, rfl⟩ := InfSubNat.mem_uEllentuckBasis_iff.mp hrW_mem
    let m : ℕ := max s₀.card r.card
    let t : Finset ℕ := X.initialFinset m
    have hst : s₀ ⊆ t := subset_initialFinset_of_mem_ellentuckSet hX (le_max_left _ _)
    have htZ : (t : Set ℕ) ⊆ (s₀ : Set ℕ) ∪ (Z : Set ℕ) :=
      coe_initialFinset_subset_union_of_mem_ellentuckSet hX m
    have hZtU : (Z.dropFinset t : Set ℕ) ∈ U := dropFinset_mem_ultrafilter hU.isFree hZU t
    have hWtU : (W.dropFinset t : Set ℕ) ∈ U := dropFinset_mem_ultrafilter hU.isFree hWU t
    let B : InfSubNat := infSubNatOfMem hU.isFree (Filter.inter_mem hZtU hWtU)
    have hB_acc : ellentuckSet t B ⊆ O :=
      ((ellentuckSet_mono_right t Set.inter_subset_right).trans
        (ellentuckSet_initialFinset_dropFinset_subset hXrW (le_max_right _ _))).trans hrWO
    exact hRejZ t hst htZ B (Filter.inter_mem hZtU hWtU) Set.inter_subset_left hB_acc

/-- For any selective ultrafilter `U : Ultrafilter ℕ`, every Polish-open subset `O ⊆ InfSubNat` is
completely `U`-Ramsey. -/
theorem isCompletelyURamsey_of_isOpen {U : Ultrafilter ℕ} (hU : U.IsSelective)
    {O : Set InfSubNat} (hO : IsOpen O) : IsCompletelyURamsey U O :=
  isCompletelyURamsey_of_isOpen_uEllentuckTopology hU
    (hO.mono (InfSubNat.uEllentuckTopology_le_instTopologicalSpace hU.isFree))

/-- For any selective ultrafilter `U : Ultrafilter ℕ`, every Polish-closed subset `F ⊆ InfSubNat` is
completely `U`-Ramsey. -/
theorem isCompletelyURamsey_of_isClosed {U : Ultrafilter ℕ} (hU : U.IsSelective)
    {F : Set InfSubNat} (hF : IsClosed F) : IsCompletelyURamsey U F :=
  isCompletelyURamsey_compl_iff.mp (isCompletelyURamsey_of_isOpen hU hF.isOpen_compl)

/-- **Nowhere-dense characterization of `IsURamseyNull`**: for a selective ultrafilter `U`, a subset
`N ⊆ InfSubNat` is `U`-Ramsey-null if and only if `N` is nowhere dense in
`InfSubNat.uEllentuckTopology U`. -/
theorem isURamseyNull_iff_isNowhereDense_uEllentuckTopology {U : Ultrafilter ℕ}
    (hU : U.IsSelective) {N : Set InfSubNat} :
    IsURamseyNull U N ↔ @IsNowhereDense InfSubNat (InfSubNat.uEllentuckTopology U) N := by
  let : TopologicalSpace InfSubNat := InfSubNat.uEllentuckTopology U
  constructor
  · intro hN
    rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
    intro X hX
    obtain ⟨_, hmem, -, hsub⟩ :=
      (IsTopologicalBasis.mem_nhds_iff (InfSubNat.isTopologicalBasis_uEllentuckBasis hU.isFree)).mp
        (mem_interior_iff_mem_nhds.mp hX)
    obtain ⟨s, A, hAU, hsA, rfl⟩ := InfSubNat.mem_uEllentuckBasis_iff.mp hmem
    obtain ⟨B, hBU, hBA, hdisj⟩ := hN s A hAU hsA
    obtain ⟨W, hW⟩ := ellentuckSet_nonempty_of_finsetLtInfSub (hsA.mono_right hBA)
    have hW_cl : W ∈ closure N := hsub (ellentuckSet_mono_right s hBA hW)
    obtain ⟨V, hVB, hVN⟩ := (mem_closure_iff.mp hW_cl) (ellentuckSet s B)
      (InfSubNat.isOpen_uEllentuckTopology_ellentuckSet hU.isFree s hBU) hW
    exact Set.disjoint_left.mp hdisj hVB hVN
  · intro hnd s A hAU hsA
    have hO_open : IsOpen (closure N)ᶜ := isClosed_closure.isOpen_compl
    have hO_dense : Dense (closure N)ᶜ := interior_eq_empty_iff_dense_compl.mp hnd
    obtain ⟨B, hBU, hBA, hB⟩ :=
      isCompletelyURamsey_of_isOpen_uEllentuckTopology hU hO_open s A hAU hsA
    rcases hB with hsub | hdisj
    · exact ⟨B, hBU, hBA, Set.subset_compl_iff_disjoint_right.mp
        (hsub.trans (Set.compl_subset_compl.mpr subset_closure))⟩
    · exfalso
      obtain ⟨W, hWB, hWO⟩ := hO_dense.inter_open_nonempty (ellentuckSet s B)
        (InfSubNat.isOpen_uEllentuckTopology_ellentuckSet hU.isFree s hBU)
        (ellentuckSet_nonempty_of_finsetLtInfSub (hsA.mono_right hBA))
      exact Set.disjoint_left.mp hdisj hWB hWO

/-- **Meager collapse for `IsURamseyNull`**: for a selective ultrafilter `U`, a subset
`N ⊆ InfSubNat` is `U`-Ramsey-null if and only if `N` is meager in
`InfSubNat.uEllentuckTopology U`. -/
theorem isURamseyNull_iff_isMeagre_uEllentuckTopology {U : Ultrafilter ℕ}
    (hU : U.IsSelective) {N : Set InfSubNat} :
    IsURamseyNull U N ↔ @IsMeagre InfSubNat (InfSubNat.uEllentuckTopology U) N := by
  let : TopologicalSpace InfSubNat := InfSubNat.uEllentuckTopology U
  constructor
  · exact fun h ↦ ((isURamseyNull_iff_isNowhereDense_uEllentuckTopology hU).mp h).isMeagre
  · intro h
    obtain ⟨S, hS_nd, hS_cnt, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · rw [Set.sUnion_empty] at hsub
      exact (isURamseyNull_empty U).mono hsub
    · obtain ⟨f, rfl⟩ := hS_cnt.exists_eq_range hSne
      rw [Set.sUnion_range] at hsub
      exact (IsURamseyNull.iUnion hU fun n ↦
        (isURamseyNull_iff_isNowhereDense_uEllentuckTopology hU).mpr
          (hS_nd (f n) (Set.mem_range_self n))).mono hsub

/-- For any selective ultrafilter `U : Ultrafilter ℕ`, `(InfSubNat, InfSubNat.uEllentuckTopology U)`
is a Baire space. -/
theorem InfSubNat.baireSpace_uEllentuckTopology {U : Ultrafilter ℕ} (hU : U.IsSelective) :
    @BaireSpace InfSubNat (InfSubNat.uEllentuckTopology U) := by
  let : TopologicalSpace InfSubNat := InfSubNat.uEllentuckTopology U
  refine ⟨fun f hf_open hf_dense ↦ ?_⟩
  have hnull : ∀ n : ℕ, IsURamseyNull U (f n)ᶜ := fun n ↦
    (isURamseyNull_iff_isNowhereDense_uEllentuckTopology hU).mpr
      ((isClosed_isNowhereDense_iff_compl.mpr
        ⟨by simpa using hf_open n, by simpa using hf_dense n⟩).2)
  have hnd_union : IsNowhereDense (⋃ n : ℕ, (f n)ᶜ) :=
    (isURamseyNull_iff_isNowhereDense_uEllentuckTopology hU).mp (IsURamseyNull.iUnion hU hnull)
  have hd_cl : Dense (closure (⋃ n : ℕ, (f n)ᶜ))ᶜ :=
    interior_eq_empty_iff_dense_compl.mp hnd_union
  refine hd_cl.mono fun X hX ↦ Set.mem_iInter.mpr fun n ↦ ?_
  by_contra hfn
  exact hX (subset_closure (Set.mem_iUnion.mpr ⟨n, hfn⟩))

/-- **Louveau–Mathias Baire characterization**: for any selective ultrafilter `U : Ultrafilter ℕ`, a
subset `E ⊆ InfSubNat` is completely `U`-Ramsey if and only if `E` has the property of Baire
(`BaireMeasurableSet`) in `InfSubNat.uEllentuckTopology U`. -/
theorem isCompletelyURamsey_iff_baireMeasurableSet_uEllentuckTopology {U : Ultrafilter ℕ}
    (hU : U.IsSelective) {E : Set InfSubNat} :
    IsCompletelyURamsey U E ↔
      @BaireMeasurableSet InfSubNat (InfSubNat.uEllentuckTopology U) E := by
  let : TopologicalSpace InfSubNat := InfSubNat.uEllentuckTopology U
  constructor
  · intro hE
    have hnull : IsURamseyNull U (E \ interior E) := by
      intro s A hAU hsA
      obtain ⟨B, hBU, hBA, hB⟩ := hE s A hAU hsA
      refine ⟨B, hBU, hBA, ?_⟩
      rcases hB with hsub | hdisj
      · have hint : ellentuckSet s B ⊆ interior E :=
          interior_maximal hsub (InfSubNat.isOpen_uEllentuckTopology_ellentuckSet hU.isFree s hBU)
        exact Set.disjoint_left.mpr fun X hX hXdiff ↦ hXdiff.2 (hint hX)
      · exact hdisj.mono_right Set.sdiff_subset
    have hmeagre : IsMeagre (E \ interior E) :=
      (isURamseyNull_iff_isMeagre_uEllentuckTopology hU).mp hnull
    rw [← Set.union_sdiff_cancel (interior_subset : interior E ⊆ E)]
    exact isOpen_interior.baireMeasurableSet.union hmeagre.baireMeasurableSet
  · intro hE
    obtain ⟨O, hO_open, hsymm_m⟩ := baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff.mp hE
    have hsymm_null : IsURamseyNull U (symmDiff E O) :=
      (isURamseyNull_iff_isMeagre_uEllentuckTopology hU).mpr hsymm_m
    have hO_cr : IsCompletelyURamsey U O :=
      isCompletelyURamsey_of_isOpen_uEllentuckTopology hU hO_open
    intro s A hAU hsA
    obtain ⟨B₁, hB₁U, hB₁A, hB₁O⟩ := hO_cr s A hAU hsA
    obtain ⟨B, hBU, hBB₁, hdisj_symm⟩ := hsymm_null s B₁ hB₁U (hsA.mono_right hB₁A)
    refine ⟨B, hBU, hBB₁.trans hB₁A, ?_⟩
    rcases hB₁O with hsubO | hdisjO
    · refine Or.inl fun X hXB ↦ ?_
      have hXO : X ∈ O := hsubO (ellentuckSet_mono_right s hBB₁ hXB)
      by_contra hXE
      exact Set.disjoint_left.mp hdisj_symm hXB (Or.inr ⟨hXO, hXE⟩)
    · refine Or.inr (Set.disjoint_left.mpr fun X hXB hXE ↦ ?_)
      have hnotO : X ∉ O :=
        Set.disjoint_left.mp (hdisjO.mono_left (ellentuckSet_mono_right s hBB₁)) hXB
      exact Set.disjoint_left.mp hdisj_symm hXB (Or.inl ⟨hXE, hnotO⟩)

/-- For any selective ultrafilter `U : Ultrafilter ℕ`, `IsCompletelyURamsey U` is closed under
countable unions. -/
theorem IsCompletelyURamsey.iUnion {U : Ultrafilter ℕ} (hU : U.IsSelective)
    {E : ℕ → Set InfSubNat} (hE : ∀ n : ℕ, IsCompletelyURamsey U (E n)) :
    IsCompletelyURamsey U (⋃ n : ℕ, E n) := by
  let : TopologicalSpace InfSubNat := InfSubNat.uEllentuckTopology U
  rw [isCompletelyURamsey_iff_baireMeasurableSet_uEllentuckTopology hU]
  exact BaireMeasurableSet.iUnion fun n ↦
    (isCompletelyURamsey_iff_baireMeasurableSet_uEllentuckTopology hU).mp (hE n)

/-- **Suslin-kernel preservation for `IsCompletelyURamsey`**: for any selective ultrafilter
`U : Ultrafilter ℕ` and any Suslin scheme `P : List ℕ → Set InfSubNat`, if `P s` is completely
`U`-Ramsey for every `s : List ℕ`, then `suslinKernel P` is completely `U`-Ramsey. -/
theorem isCompletelyURamsey_suslinKernel {U : Ultrafilter ℕ} (hU : U.IsSelective)
    {P : List ℕ → Set InfSubNat} (hP : ∀ s : List ℕ, IsCompletelyURamsey U (P s)) :
    IsCompletelyURamsey U (suslinKernel P) := by
  let : TopologicalSpace InfSubNat := InfSubNat.uEllentuckTopology U
  rw [isCompletelyURamsey_iff_baireMeasurableSet_uEllentuckTopology hU]
  exact baireMeasurableSet_suslinKernel fun s ↦
    (isCompletelyURamsey_iff_baireMeasurableSet_uEllentuckTopology hU).mp (hP s)

end Descriptive

namespace IsOpen

/-- Dot-notation form of `Descriptive.isCompletelyURamsey_of_isOpen`: every Polish-open subset of
`Descriptive.InfSubNat` is completely `U`-Ramsey for any selective ultrafilter `U`. -/
theorem isCompletelyURamsey {O : Set Descriptive.InfSubNat} (hO : IsOpen O)
    {U : Ultrafilter ℕ} (hU : U.IsSelective) : Descriptive.IsCompletelyURamsey U O :=
  Descriptive.isCompletelyURamsey_of_isOpen hU hO

end IsOpen

namespace MeasureTheory.AnalyticSet

open Set Descriptive TopologicalSpace

/-- **Mathias's analytic Ramsey theorem**: for any selective ultrafilter `U : Ultrafilter ℕ`, every
analytic subset `E ⊆ InfSubNat` (`MeasureTheory.AnalyticSet E`) is completely `U`-Ramsey. -/
theorem isCompletelyURamsey_of_isSelective {E : Set InfSubNat} (hE : AnalyticSet E)
    {U : Ultrafilter ℕ} (hU : U.IsSelective) :
    IsCompletelyURamsey U E := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact isCompletelyURamsey_empty U
  · obtain ⟨γ, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hE
    rcases hne with ⟨_, ⟨z₀, rfl⟩⟩
    have : Nonempty γ := ⟨z₀⟩
    obtain ⟨e, he_cont, he_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective γ
    let f : (ℕ → ℕ) → InfSubNat := g ∘ e
    have hf_cont : Continuous f := hg.comp he_cont
    rw [(he_surj.range_comp g).symm]
    let wordCyl : List ℕ → Set (ℕ → ℕ) :=
      fun s ↦ {β : ℕ → ℕ | (List.ofFn fun i : Fin s.length ↦ β i) = s}
    let P : List ℕ → Set InfSubNat := fun s ↦ closure (f '' wordCyl s)
    have hP : ∀ s : List ℕ, IsCompletelyURamsey U (P s) :=
      fun _ ↦ isCompletelyURamsey_of_isClosed hU isClosed_closure
    have hEq : range f = suslinKernel P := by
      ext X
      simp only [mem_range, mem_suslinKernel_iff, P]
      refine ⟨?_, ?_⟩
      · rintro ⟨α, rfl⟩
        refine ⟨α, fun n ↦ subset_closure ⟨α, ?_, rfl⟩⟩
        change (List.ofFn fun i : Fin (List.ofFn fun j : Fin n ↦ α j).length ↦ α i) =
          List.ofFn fun j : Fin n ↦ α j
        apply List.ext_getElem <;> simp
      · rintro ⟨α, hα⟩
        refine ⟨α, ?_⟩
        by_contra hne_fX
        obtain ⟨V₁, V₂, hV₁, hV₂, hXV₁, hfV₂, hdisj⟩ := t2_separation (Ne.symm hne_fX)
        rcases isOpen_pi_iff.mp (hV₂.preimage hf_cont) α hfV₂ with ⟨I, u, hu, hIsub⟩
        let n : ℕ := I.sup id + 1
        have hsub_V₂ : wordCyl (List.ofFn fun i : Fin n ↦ α i) ⊆ f ⁻¹' V₂ := by
          intro β hβ
          refine hIsub fun i hiI ↦ ?_
          have hi_lt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hiI)
          have hget := congrArg (fun L ↦ L[i]?) hβ
          simp only [List.length_ofFn, List.getElem?_ofFn, hi_lt, ↓reduceDIte, Option.some.injEq,
            Fin.val_cast] at hget
          rw [hget]
          exact (hu i hiI).2
        have hsub_compl : f '' wordCyl (List.ofFn fun i : Fin n ↦ α i) ⊆ V₁ᶜ := by
          rintro _ ⟨β, hβ, rfl⟩
          exact Set.disjoint_right.mp hdisj (hsub_V₂ hβ)
        exact (isClosed_compl_iff.mpr hV₁).closure_subset_iff.mpr hsub_compl (hα n) hXV₁
    rw [hEq]
    exact isCompletelyURamsey_suslinKernel hU hP

/-- **Mathias's analytic Ramsey cube theorem**: for any selective ultrafilter `U : Ultrafilter ℕ`
and any analytic subset `E ⊆ InfSubNat`, there exists `X : InfSubNat` with `(X : Set ℕ) ∈ U` such
that `infSubCube X ⊆ E` or `Disjoint (infSubCube X) E`. -/
theorem exists_infSubCube_mem_ultrafilter_of_isSelective {E : Set InfSubNat} (hE : AnalyticSet E)
    {U : Ultrafilter ℕ} (hU : U.IsSelective) :
    ∃ X : InfSubNat, (X : Set ℕ) ∈ U ∧ (infSubCube X ⊆ E ∨ Disjoint (infSubCube X) E) := by
  obtain ⟨X, hXU, -, hX⟩ :=
    hE.isCompletelyURamsey_of_isSelective hU ∅ InfSubNat.univ Filter.univ_mem
      (finsetLtInfSub_empty _)
  rw [ellentuckSet_empty] at hX
  exact ⟨X, hXU, hX⟩

end MeasureTheory.AnalyticSet

end MathiasAnalyticRamsey

section SelectiveUltrafilterCharacterizations

namespace Ultrafilter

open Set Filter Descriptive

private lemma exists_mem_of_biUnion_finset_mem (U : Ultrafilter ℕ) {ι : Type*} (s : Finset ι)
    (B : ι → Set ℕ) (h : (⋃ i ∈ s, B i) ∈ U) : ∃ i ∈ s, B i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at h
    exact False.elim (U.empty_notMem h)
  | insert a s ha ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at h
    rcases Ultrafilter.union_mem_iff.mp h with haU | hsU
    · exact ⟨a, Finset.mem_insert_self a s, haU⟩
    · obtain ⟨i, his, hiU⟩ := ih hsU
      exact ⟨i, Finset.mem_insert_of_mem his, hiU⟩

private lemma analyticRamsey_imp_ramseyPairs {U : Ultrafilter ℕ}
    (h4 : ∀ E : Set InfSubNat, MeasureTheory.AnalyticSet E →
      ∃ X : InfSubNat, (X : Set ℕ) ∈ U ∧ (infSubCube X ⊆ E ∨ Disjoint (infSubCube X) E))
    (E : Set (ℕ × ℕ)) :
    ∃ A ∈ U, (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∈ E) ∨
      (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∉ E) := by
  let φ : InfSubNat → ℕ × ℕ := fun Y ↦ (Y.enum 0, Y.enum 1)
  have hφ_cont : Continuous φ :=
    (InfSubNat.continuous_enum 0).prodMk (InfSubNat.continuous_enum 1)
  have hE'_an : MeasureTheory.AnalyticSet (φ ⁻¹' E) :=
    ((isOpen_discrete E).preimage hφ_cont).measurableSet.analyticSet
  obtain ⟨X, hXU, hX_cube⟩ := h4 (φ ⁻¹' E) hE'_an
  have hpair : ∀ {i j : ℕ}, i ∈ X → j ∈ X → i < j →
      ∃ Z ∈ infSubCube X, φ Z = (i, j) := by
    intro i j hiX hjX hij
    let Z : InfSubNat := InfSubNat.appendFinset ({i, j} : Finset ℕ) (X.dropUpTo j)
    have hZ_cube : Z ∈ infSubCube X := by
      intro n hn
      rcases InfSubNat.mem_appendFinset_iff.mp hn with hfin | htail
      · rcases Finset.mem_insert.mp hfin with rfl | hj_eq
        · exact hiX
        · exact (Finset.mem_singleton.mp hj_eq) ▸ hjX
      · exact (InfSubNat.mem_dropUpTo_iff.mp htail).1
    have hiZ : i ∈ Z := InfSubNat.mem_appendFinset_iff.mpr (Or.inl (Finset.mem_insert_self i {j}))
    have hjZ : j ∈ Z := InfSubNat.mem_appendFinset_iff.mpr
      (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
    have hminZ : Z.min = i := by
      refine le_antisymm (Z.min_le hiZ) ?_
      rcases InfSubNat.mem_appendFinset_iff.mp Z.min_mem with hfin | htail
      · rcases Finset.mem_insert.mp hfin with hEq | hj_eq
        · exact hEq.ge
        · exact hij.le.trans (Finset.mem_singleton.mp hj_eq).ge
      · exact hij.le.trans (InfSubNat.mem_dropUpTo_iff.mp htail).2.le
    have hj_shift : j ∈ shiftMap Z := mem_shiftMap_iff.mpr ⟨hjZ, hminZ ▸ hij.ne'⟩
    have hmin_shift : (shiftMap Z).min = j := by
      refine le_antisymm ((shiftMap Z).min_le hj_shift) ?_
      rcases mem_shiftMap_iff.mp (shiftMap Z).min_mem with ⟨hmZ, hm_ne⟩
      rcases InfSubNat.mem_appendFinset_iff.mp hmZ with hfin | htail
      · rcases Finset.mem_insert.mp hfin with hEq | hj_eq
        · exact False.elim (hm_ne (hEq.trans hminZ.symm))
        · exact (Finset.mem_singleton.mp hj_eq).ge
      · exact (InfSubNat.mem_dropUpTo_iff.mp htail).2.le
    refine ⟨Z, hZ_cube, Prod.ext hminZ ?_⟩
    dsimp only [φ]
    rw [← min_shiftMap Z, hmin_shift]
  refine ⟨(X : Set ℕ), hXU, ?_⟩
  rcases hX_cube with hsub | hdisj
  · refine Or.inl fun i hiX j hjX hij ↦ ?_
    obtain ⟨Z, hZ_cube, hφZ⟩ := hpair hiX hjX hij
    simpa [mem_preimage, hφZ] using hsub hZ_cube
  · refine Or.inr fun i hiX j hjX hij ↦ ?_
    obtain ⟨Z, hZ_cube, hφZ⟩ := hpair hiX hjX hij
    simpa [mem_preimage, hφZ] using Set.disjoint_left.mp hdisj hZ_cube

private lemma ramseyPairs_imp_disjoint_cover_subsingleton {U : Ultrafilter ℕ}
    (h3 : ∀ E : Set (ℕ × ℕ), ∃ A ∈ U,
      (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∈ E) ∨ (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∉ E))
    (P : ℕ → Set ℕ) (hPdisj : ∀ m n : ℕ, m ≠ n → Disjoint (P m) (P n))
    (hPcov : (⋃ n : ℕ, P n) = Set.univ) (hPnotU : ∀ n : ℕ, P n ∉ U) :
    ∃ X ∈ U, ∀ n : ℕ, (X ∩ P n).Subsingleton := by
  let E : Set (ℕ × ℕ) := {p : ℕ × ℕ | ∃ n : ℕ, p.1 ∈ P n ∧ p.2 ∈ P n}
  obtain ⟨X₀, hX₀U, hmono⟩ := h3 E
  rcases hmono with hall_in | hall_out
  · obtain ⟨i₀, hi₀X₀⟩ := Filter.nonempty_of_mem hX₀U
    obtain ⟨n₀, hi₀P⟩ := Set.mem_iUnion.mp (hPcov ▸ Set.mem_univ i₀)
    have hsubP : X₀ ⊆ P n₀ := by
      intro x hxX₀
      rcases lt_trichotomy x i₀ with hlt | rfl | hgt
      · obtain ⟨n, hxPn, hi₀Pn⟩ := hall_in x hxX₀ i₀ hi₀X₀ hlt
        have hEq : n = n₀ :=
          by_contra fun hne ↦ Set.disjoint_left.mp (hPdisj n n₀ hne) hi₀Pn hi₀P
        exact hEq ▸ hxPn
      · exact hi₀P
      · obtain ⟨n, hi₀Pn, hxPn⟩ := hall_in i₀ hi₀X₀ x hxX₀ hgt
        have hEq : n = n₀ :=
          by_contra fun hne ↦ Set.disjoint_left.mp (hPdisj n n₀ hne) hi₀Pn hi₀P
        exact hEq ▸ hxPn
    exact False.elim (hPnotU n₀ (Filter.mem_of_superset hX₀U hsubP))
  · refine ⟨X₀, hX₀U, fun n a ha b hb ↦ ?_⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact False.elim (hall_out a ha.1 b hb.1 hlt ⟨n, ha.2, hb.2⟩)
    · rfl
    · exact False.elim (hall_out b hb.1 a ha.1 hgt ⟨n, hb.2, ha.2⟩)

private lemma enlarge_subsingleton_selector {U : Ultrafilter ℕ} (P : ℕ → Set ℕ)
    (hPne : ∀ n : ℕ, (P n).Nonempty) (hPdisj : ∀ m n : ℕ, m ≠ n → Disjoint (P m) (P n))
    {X₀ : Set ℕ} (hX₀U : X₀ ∈ U) (hsub : ∀ n : ℕ, (X₀ ∩ P n).Subsingleton) :
    ∃ X ∈ U, ∀ n : ℕ, (X ∩ P n).ncard = 1 := by
  classical
  let X : Set ℕ := X₀ ∪ ⋃ n ∈ {n : ℕ | ¬ (X₀ ∩ P n).Nonempty}, {(hPne n).some}
  refine ⟨X, Filter.mem_of_superset hX₀U Set.subset_union_left, fun m ↦ ?_⟩
  rw [Set.ncard_eq_one]
  by_cases hm : (X₀ ∩ P m).Nonempty
  · rcases hm with ⟨x₀, hx₀X₀, hx₀Pm⟩
    refine ⟨x₀, Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
    · rintro ⟨hxX, hxPm⟩
      rcases hxX with hxX₀ | hxExtra
      · exact Set.mem_singleton_iff.mpr (hsub m ⟨hxX₀, hxPm⟩ ⟨hx₀X₀, hx₀Pm⟩)
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hxExtra
        rcases hxExtra with ⟨n, hn_empty, rfl⟩
        have hne : n ≠ m := fun hEq ↦ hn_empty (hEq ▸ ⟨x₀, hx₀X₀, hx₀Pm⟩)
        exact False.elim (Set.disjoint_left.mp (hPdisj n m hne) (hPne n).some_mem hxPm)
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨Or.inl hx₀X₀, hx₀Pm⟩
  · refine ⟨(hPne m).some, Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
    · rintro ⟨hxX, hxPm⟩
      rcases hxX with hxX₀ | hxExtra
      · exact False.elim (hm ⟨x, hxX₀, hxPm⟩)
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hxExtra
        rcases hxExtra with ⟨n, -, rfl⟩
        have hEq : n = m :=
          by_contra fun hne ↦ Set.disjoint_left.mp (hPdisj n m hne) (hPne n).some_mem hxPm
        exact Set.mem_singleton_iff.mpr (hEq ▸ rfl)
    · rw [Set.mem_singleton_iff.mp hx]
      refine ⟨Or.inr ?_, (hPne m).some_mem⟩
      exact Set.mem_iUnion₂.mpr ⟨m, hm, Set.mem_singleton _⟩

private lemma ramseyPairs_imp_partitionSelector {U : Ultrafilter ℕ}
    (h3 : ∀ E : Set (ℕ × ℕ), ∃ A ∈ U,
      (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∈ E) ∨ (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∉ E))
    (P : ℕ → Set ℕ) (hPne : ∀ n : ℕ, (P n).Nonempty)
    (hPdisj : ∀ m n : ℕ, m ≠ n → Disjoint (P m) (P n))
    (hPcov : (⋃ n : ℕ, P n) = Set.univ) (hPnotU : ∀ n : ℕ, P n ∉ U) :
    ∃ X ∈ U, ∀ n : ℕ, (X ∩ P n).ncard = 1 := by
  obtain ⟨X₀, hX₀U, hsub⟩ := ramseyPairs_imp_disjoint_cover_subsingleton h3 P hPdisj hPcov hPnotU
  exact enlarge_subsingleton_selector P hPne hPdisj hX₀U hsub

private lemma partitionSelector_imp_isSelective {U : Ultrafilter ℕ} (hFree : U.IsFree)
    (h2 : ∀ A : ℕ → Set ℕ, (∀ n : ℕ, (A n).Nonempty) →
      (∀ m n : ℕ, m ≠ n → Disjoint (A m) (A n)) → (⋃ n : ℕ, A n) = Set.univ →
      (∀ n : ℕ, A n ∉ U) → ∃ X ∈ U, ∀ n : ℕ, (X ∩ A n).ncard = 1) :
    U.IsSelective := by
  classical
  refine ⟨(Ultrafilter.isFree_iff U).mp hFree, fun g ↦ ?_⟩
  by_cases hex : ∃ y : ℕ, g ⁻¹' {y} ∈ U
  · obtain ⟨y, hyU⟩ := hex
    exact Or.inl (Filter.isBoundedMod_iff.mpr ⟨y, Filter.mem_of_superset hyU fun _ hx ↦ hx.le⟩)
  · push Not at hex
    have hrange_inf : (Set.range g).Infinite := by
      intro hfin
      have hcov : (⋃ y ∈ hfin.toFinset, g ⁻¹' {y}) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_range, Set.mem_preimage,
          Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact ⟨g x, ⟨x, rfl⟩, rfl⟩
      obtain ⟨y, -, hyU⟩ := exists_mem_of_biUnion_finset_mem U hfin.toFinset _
        (hcov.symm ▸ Filter.univ_mem)
      exact hex y hyU
    let R : InfSubNat := ⟨Set.range g, hrange_inf⟩
    let A : ℕ → Set ℕ := fun n ↦ g ⁻¹' {R.enum n}
    have hAne : ∀ n : ℕ, (A n).Nonempty := by
      intro n
      obtain ⟨x, hx⟩ := R.enum_mem n
      exact ⟨x, hx⟩
    have hAdisj : ∀ m n : ℕ, m ≠ n → Disjoint (A m) (A n) := by
      intro m n hmn
      refine Set.disjoint_left.mpr fun x hxm hxn ↦ hmn (R.enum_injective ?_)
      exact hxm.symm.trans hxn
    have hAcov : (⋃ n : ℕ, A n) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      have hgx : g x ∈ R := ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := R.mem_iff_exists_enum_eq.mp hgx
      exact Set.mem_iUnion.mpr ⟨n, hn.symm⟩
    obtain ⟨X, hXU, hcard⟩ := h2 A hAne hAdisj hAcov fun n ↦ hex (R.enum n)
    refine Or.inr (Filter.isInjMod_iff.mpr ⟨X, hXU, fun a haX b hbX hgab ↦ ?_⟩)
    have hga : g a ∈ R := ⟨a, rfl⟩
    obtain ⟨n, hn⟩ := R.mem_iff_exists_enum_eq.mp hga
    obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp (hcard n)
    have ha_mem : a ∈ X ∩ A n := ⟨haX, hn.symm⟩
    have hb_mem : b ∈ X ∩ A n := ⟨hbX, hgab.symm.trans hn.symm⟩
    rw [hc, Set.mem_singleton_iff] at ha_mem hb_mem
    exact ha_mem.trans hb_mem.symm

/-- **Four-way characterization of selective ultrafilters** (Kunen–Booth–Mathias): for any free
ultrafilter `U : Ultrafilter ℕ`, the following four properties are equivalent:
1. `U.IsSelective` (every `g : ℕ → ℕ` is bounded or injective modulo `U`);
2. **Partition selector**: every partition `A : ℕ → Set ℕ` of `ℕ` into nonempty `U`-small pieces
   admits a selector `X ∈ U` meeting every piece `A n` in exactly one point (`(X ∩ A n).ncard = 1`);
3. **Ramsey property for pairs**: every `2`-coloring `E : Set (ℕ × ℕ)` of increasing pairs admits a
   monochromatic member `A ∈ U`;
4. **Analytic Ramsey property on `[ℕ]^∞`**: every analytic subset `E ⊆ InfSubNat` admits a member
   `X : InfSubNat` with `(X : Set ℕ) ∈ U` such that `infSubCube X ⊆ E` or
   `Disjoint (infSubCube X) E`. -/
theorem isSelective_tfae {U : Ultrafilter ℕ} (hFree : U.IsFree) :
    List.TFAE
      [U.IsSelective,
       ∀ A : ℕ → Set ℕ, (∀ n : ℕ, (A n).Nonempty) →
         (∀ m n : ℕ, m ≠ n → Disjoint (A m) (A n)) → (⋃ n : ℕ, A n) = Set.univ →
         (∀ n : ℕ, A n ∉ U) → ∃ X ∈ U, ∀ n : ℕ, (X ∩ A n).ncard = 1,
       ∀ E : Set (ℕ × ℕ), ∃ A ∈ U,
         (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∈ E) ∨ (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∉ E),
       ∀ E : Set InfSubNat, MeasureTheory.AnalyticSet E →
         ∃ X : InfSubNat, (X : Set ℕ) ∈ U ∧
           (infSubCube X ⊆ E ∨ Disjoint (infSubCube X) E)] := by
  let P₁ : Prop := U.IsSelective
  let P₂ : Prop := ∀ A : ℕ → Set ℕ, (∀ n : ℕ, (A n).Nonempty) →
    (∀ m n : ℕ, m ≠ n → Disjoint (A m) (A n)) → (⋃ n : ℕ, A n) = Set.univ →
    (∀ n : ℕ, A n ∉ U) → ∃ X ∈ U, ∀ n : ℕ, (X ∩ A n).ncard = 1
  let P₃ : Prop := ∀ E : Set (ℕ × ℕ), ∃ A ∈ U,
    (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∈ E) ∨ (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∉ E)
  let P₄ : Prop := ∀ E : Set InfSubNat, MeasureTheory.AnalyticSet E →
    ∃ X : InfSubNat, (X : Set ℕ) ∈ U ∧ (infSubCube X ⊆ E ∨ Disjoint (infSubCube X) E)
  have h14 : P₁ → P₄ := fun hSel _ hE ↦ hE.exists_infSubCube_mem_ultrafilter_of_isSelective hSel
  have h43 : P₄ → P₃ := analyticRamsey_imp_ramseyPairs
  have h32 : P₃ → P₂ := ramseyPairs_imp_partitionSelector
  have h21 : P₂ → P₁ := partitionSelector_imp_isSelective hFree
  rintro p hp q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> tauto

/-- Partition-selector characterization of `Ultrafilter.IsSelective` among free ultrafilters on
`ℕ`. -/
theorem isSelective_iff_partition_selector {U : Ultrafilter ℕ} (hFree : U.IsFree) :
    U.IsSelective ↔
      ∀ A : ℕ → Set ℕ, (∀ n : ℕ, (A n).Nonempty) →
        (∀ m n : ℕ, m ≠ n → Disjoint (A m) (A n)) → (⋃ n : ℕ, A n) = Set.univ →
        (∀ n : ℕ, A n ∉ U) → ∃ X ∈ U, ∀ n : ℕ, (X ∩ A n).ncard = 1 :=
  (isSelective_tfae hFree) _ (by simp) _ (by simp)

/-- Pair-coloring Ramsey characterization of `Ultrafilter.IsSelective` among free ultrafilters on
`ℕ`. -/
theorem isSelective_iff_ramsey_pairs {U : Ultrafilter ℕ} (hFree : U.IsFree) :
    U.IsSelective ↔
      ∀ E : Set (ℕ × ℕ), ∃ A ∈ U,
        (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∈ E) ∨
          (∀ i ∈ A, ∀ j ∈ A, i < j → (i, j) ∉ E) :=
  (isSelective_tfae hFree) _ (by simp) _ (by simp)

/-- Analytic Ramsey characterization of `Ultrafilter.IsSelective` among free ultrafilters on `ℕ`. -/
theorem isSelective_iff_analytic_ramsey {U : Ultrafilter ℕ} (hFree : U.IsFree) :
    U.IsSelective ↔
      ∀ E : Set InfSubNat, MeasureTheory.AnalyticSet E →
        ∃ X : InfSubNat, (X : Set ℕ) ∈ U ∧
          (infSubCube X ⊆ E ∨ Disjoint (infSubCube X) E) :=
  (isSelective_tfae hFree) _ (by simp) _ (by simp)

/-- Disjoint-cover selector characterization of `Ultrafilter.IsSelective` allowing empty cells via
`Set.Subsingleton`. -/
theorem isSelective_iff_disjoint_cover_subsingleton {U : Ultrafilter ℕ} (hFree : U.IsFree) :
    U.IsSelective ↔
      ∀ A : ℕ → Set ℕ, (∀ m n : ℕ, m ≠ n → Disjoint (A m) (A n)) →
        (⋃ n : ℕ, A n) = Set.univ → (∀ n : ℕ, A n ∉ U) →
        ∃ X ∈ U, ∀ n : ℕ, (X ∩ A n).Subsingleton := by
  refine ⟨fun hSel ↦ ramseyPairs_imp_disjoint_cover_subsingleton
    ((isSelective_iff_ramsey_pairs hFree).mp hSel), fun hsub ↦ ?_⟩
  rw [isSelective_iff_partition_selector hFree]
  intro A hne hdisj hcov hnotU
  obtain ⟨X₀, hX₀U, hX₀_sub⟩ := hsub A hdisj hcov hnotU
  exact enlarge_subsingleton_selector A hne hdisj hX₀U hX₀_sub

/-- Unconditional ZFC sharpness witness for Mathias's analytic Ramsey theorem: there exists a free
ultrafilter `U : Ultrafilter ℕ` and an analytic subset `E ⊆ InfSubNat` such that no `X : InfSubNat`
with `(X : Set ℕ) ∈ U` makes `infSubCube X` monochromatic for `E`. -/
theorem exists_isFree_not_analytic_ramsey :
    ∃ (U : Ultrafilter ℕ) (E : Set InfSubNat), U.IsFree ∧ MeasureTheory.AnalyticSet E ∧
      ∀ X : InfSubNat, (X : Set ℕ) ∈ U →
        ¬ (infSubCube X ⊆ E ∨ Disjoint (infSubCube X) E) := by
  obtain ⟨U, hFree, hNotSel⟩ := exists_isFree_and_not_isSelective
  have hnot := mt (isSelective_iff_analytic_ramsey hFree).mpr hNotSel
  push Not at hnot
  obtain ⟨E, hE, hfail⟩ := hnot
  exact ⟨U, E, hFree, hE, fun X hXU ↦ not_or.mpr (hfail X hXU)⟩

end Ultrafilter

namespace Descriptive

/-- Sharpness of analyticity in Mathias's analytic Ramsey theorem: for every ultrafilter
`U : Ultrafilter ℕ`, `{X : InfSubNat | shiftTailParityColor X = true}` is not completely
`U`-Ramsey. -/
theorem exists_not_isCompletelyURamsey (U : Ultrafilter ℕ) :
    ∃ E : Set InfSubNat, ¬ IsCompletelyURamsey U E := by
  refine ⟨{X : InfSubNat | shiftTailParityColor X = true}, fun hCR ↦ ?_⟩
  obtain ⟨B, -, -, hB⟩ := hCR ∅ InfSubNat.univ Filter.univ_mem (finsetLtInfSub_empty _)
  rw [ellentuckSet_empty] at hB
  have hB_cube : B ∈ infSubCube B := self_mem_infSubCube B
  have hSB_cube : shiftMap B ∈ infSubCube B := shiftMap_subset B
  rcases hB with hsub | hdisj
  · have h1 : shiftTailParityColor B = true := hsub hB_cube
    have h2 : shiftTailParityColor (shiftMap B) = true := hsub hSB_cube
    rw [shiftTailParityColor_shiftMap, h1] at h2
    exact Bool.false_ne_true h2
  · have h1 : shiftTailParityColor B ≠ true := Set.disjoint_left.mp hdisj hB_cube
    have h2 : shiftTailParityColor (shiftMap B) ≠ true := Set.disjoint_left.mp hdisj hSB_cube
    rw [shiftTailParityColor_shiftMap, Bool.eq_false_iff.mpr h1] at h2
    exact h2 rfl

end Descriptive

end SelectiveUltrafilterCharacterizations
