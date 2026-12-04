module

public import PaperLib.Algebra.VectorLattice.RieszDecomposition
public import PaperLib.Analysis.ErgodicDualityPrinciple.OrderUnit
public import PaperLib.Analysis.Normed.BanachLattice.ContinuousMap
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Topology.UrysohnsLemma

/-!
# Positive Operators on Ordered Normed Spaces, `C(A, ℝ)` Ideals, and Irreducibility

This module develops reusable Banach-lattice and ordered-operator infrastructure for spaces of
continuous functions on compact spaces, quasi-interior points of positive cones, strictly positive
dual functionals, ideal irreducibility, and Schaefer eventual strong positivity under standard Lean
axioms:

1. **Riesz decomposition, `C(A, ℝ)` Banach-lattice structure, and closed lattice ideals**:
   - `HasRieszDecomposition.of_lattice` on any lattice-ordered abelian group.
   - `ContinuousMap.isGeneratingCone`, `ContinuousMap.hasRieszDecomposition`,
     `ContinuousMap.isNormalCone_real`, `ContinuousMap.isClosed_nonneg`,
     `ContinuousMap.interior_nonneg`, and `ContinuousMap.nonempty_interior_nonneg`.
   - `ContinuousMap.vanishingIdeal` (`{f : C(A, ℝ) | ∀ a ∈ C, f a = 0}`) and the bijective
     correspondence between closed subsets of a compact Hausdorff space `A` and closed lattice
     ideals of `C(A, ℝ)` (`ContinuousMap.eq_vanishingIdeal_of_isClosed_isLatticeIdeal`,
     `ContinuousMap.zeroLocus_vanishingIdeal_of_isClosed`).
2. **Quasi-interior points, strictly positive duals, ideal irreducibility, and strong positivity**:
   - `BanachLattice.IsQuasiInterior`, `BanachLattice.IsQuasiInterior.of_mem_interior`,
     `BanachLattice.IsQuasiInterior.mem_interior_of_nonempty`,
     `BanachLattice.isQuasiInterior_iff_mem_interior`, and
     `BanachLattice.IsQuasiInterior.dual_apply_pos`.
   - `BanachLattice.IsStrictlyPositiveDual`, `BanachLattice.IsIdealIrreducible`, and
     `BanachLattice.IsEventuallyStronglyPositive`, together with interior invariance
     (`BanachLattice.IsEventuallyStronglyPositive.mapsTo_interior`,
     `BanachLattice.IsEventuallyStronglyPositive.mapsTo_interior_pow`), stability under positive
     powers (`BanachLattice.IsEventuallyStronglyPositive.pow`), and ideal irreducibility
     (`BanachLattice.IsEventuallyStronglyPositive.isIdealIrreducible`,
     `BanachLattice.IsEventuallyStronglyPositive.isIdealIrreducible_pow`).
3. **Concrete witnesses and sharpness counterexamples** on `Fin 2 → ℝ`.

## Main declarations

- `HasRieszDecomposition.of_lattice`, `ContinuousMap.isGeneratingCone`,
  `ContinuousMap.hasRieszDecomposition`, `ContinuousMap.isNormalCone_real`,
  `ContinuousMap.isClosed_nonneg`, `ContinuousMap.interior_nonneg`,
  `ContinuousMap.nonempty_interior_nonneg`.
- `ContinuousMap.vanishingIdeal`, `ContinuousMap.isLatticeIdeal_vanishingIdeal`,
  `ContinuousMap.isClosed_vanishingIdeal`,
  `ContinuousMap.eq_vanishingIdeal_of_isClosed_isLatticeIdeal`,
  `ContinuousMap.zeroLocus_vanishingIdeal_of_isClosed`,
  `ContinuousMap.vanishingIdeal_eq_bot_iff`, `ContinuousMap.vanishingIdeal_eq_top_iff`.
- `BanachLattice.IsQuasiInterior`, `BanachLattice.IsQuasiInterior.of_mem_interior`,
  `BanachLattice.IsQuasiInterior.mem_interior_of_nonempty`,
  `BanachLattice.isQuasiInterior_iff_mem_interior`,
  `BanachLattice.IsQuasiInterior.dual_apply_pos`.
- `BanachLattice.IsStrictlyPositiveDual`, `BanachLattice.IsIdealIrreducible`,
  `BanachLattice.IsEventuallyStronglyPositive`,
  `BanachLattice.IsEventuallyStronglyPositive.mapsTo_interior`,
  `BanachLattice.IsEventuallyStronglyPositive.mapsTo_interior_pow`,
  `BanachLattice.IsEventuallyStronglyPositive.pow`,
  `BanachLattice.IsEventuallyStronglyPositive.isIdealIrreducible`,
  `BanachLattice.IsEventuallyStronglyPositive.isIdealIrreducible_pow`.
- `BanachLattice.isQuasiInterior_ones_fin_two`, `BanachLattice.not_isQuasiInterior_e0_fin_two`,
  `BanachLattice.sumDualFinTwo`, `BanachLattice.isStrictlyPositiveDual_sum_fin_two`,
  `BanachLattice.proj0DualFinTwo`, `BanachLattice.not_isStrictlyPositiveDual_proj0_fin_two`,
  `BanachLattice.avgFinTwoOp`, `BanachLattice.isPositiveLinearMap_avgFinTwoOp`,
  `BanachLattice.isEventuallyStronglyPositive_avg_fin_two`, `BanachLattice.swapFinTwoOp`,
  `BanachLattice.isPositiveLinearMap_swapFinTwoOp`, `BanachLattice.isIdealIrreducible_swap_fin_two`,
  `BanachLattice.not_isEventuallyStronglyPositive_swap_fin_two`,
  `BanachLattice.not_isIdealIrreducible_id_fin_two`.
-/

public section

open Filter Metric Set Topology

/-! ### Part 1: Riesz Decomposition, `C(A, ℝ)` Banach Lattice, and Closed Lattice Ideals -/

namespace HasRieszDecomposition

/-- Every lattice-ordered abelian group satisfies `PaperLib.HasRieszDecomposition` unconditionally
via `u₁ = u ⊓ x` and `u₂ = u - u ⊓ x`. -/
theorem of_lattice (X : Type*) [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] :
    PaperLib.HasRieszDecomposition X :=
  inferInstance

end HasRieszDecomposition

namespace ContinuousMap

private lemma apply_abs_eq {A E : Type*} [TopologicalSpace A] [TopologicalSpace E] [Lattice E]
    [AddGroup E] [IsTopologicalAddGroup E] [TopologicalLattice E] (f : C(A, E)) (a : A) :
    (|f| : C(A, E)) a = |f a| := by
  simp only [abs, sup_apply, neg_apply]

section ConeStructure

variable (A : Type*) [TopologicalSpace A]

/-- The positive cone of `C(A, ℝ)` is generating (`f = f⁺ - f⁻`). -/
theorem isGeneratingCone : IsGeneratingCone C(A, ℝ) :=
  IsGeneratingCone.of_lattice C(A, ℝ)

/-- `C(A, ℝ)` satisfies the Riesz decomposition property. -/
theorem hasRieszDecomposition : PaperLib.HasRieszDecomposition C(A, ℝ) :=
  HasRieszDecomposition.of_lattice C(A, ℝ)

variable [CompactSpace A]

/-- On a compact space `A`, the positive cone of `C(A, ℝ)` is normal. -/
theorem isNormalCone_real : IsNormalCone C(A, ℝ) :=
  IsNormalCone.of_hasSolidNorm C(A, ℝ)

/-- On a compact space `A`, the nonnegative cone `{f : C(A, ℝ) | 0 ≤ f}` is norm-closed. -/
theorem isClosed_nonneg : IsClosed {f : C(A, ℝ) | 0 ≤ f} :=
  orderClosedTopology_iff_isClosed_nonneg.mp inferInstance

/-- On a compact space `A`, the norm interior of `{f : C(A, ℝ) | 0 ≤ f}` is precisely the set of
pointwise strictly positive continuous functions `{f : C(A, ℝ) | ∀ a, 0 < f a}`. -/
theorem interior_nonneg :
    interior {f : C(A, ℝ) | 0 ≤ f} = {f : C(A, ℝ) | ∀ a, 0 < f a} := by
  ext f
  constructor
  · intro hf a
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior f hf
    let g : C(A, ℝ) := f - ContinuousMap.const A (r / 2)
    have hgf : g ∈ Metric.ball f r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖g - f‖ ≤ r / 2 := (g - f).norm_le (half_pos hr).le |>.mpr fun x ↦ by
        simp only [g, sub_sub_cancel_left, neg_apply, const_apply]
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
      exact hle.trans_lt (half_lt_self hr)
    have hg0 : 0 ≤ g a := by
      have hg_nonneg : 0 ≤ g := interior_subset (hball hgf)
      simpa only [coe_zero, Pi.zero_apply] using ContinuousMap.le_def.mp hg_nonneg a
    simp only [g, sub_apply, const_apply] at hg0
    linarith [half_pos hr]
  · intro hf
    rcases isEmpty_or_nonempty A with hE | hne
    · have huniv : {g : C(A, ℝ) | 0 ≤ g} = Set.univ :=
        Set.eq_univ_of_forall fun g ↦ ContinuousMap.le_def.mpr fun a ↦ hE.elim a
      rw [huniv, interior_univ]
      exact Set.mem_univ f
    · obtain ⟨a₀, -, ha₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        f.continuous.continuousOn
      have hc : 0 < f a₀ := hf a₀
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨f a₀, hc, fun g hg ↦ ContinuousMap.le_def.mpr fun a ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hg
      have hdiff : |g a - f a| < f a₀ :=
        (by simpa [Real.norm_eq_abs] using (g - f).norm_coe_le_norm a : |g a - f a| ≤ ‖g - f‖)
          |>.trans_lt hg
      have hfa : f a₀ ≤ f a := ha₀ (Set.mem_univ a)
      change 0 ≤ g a
      linarith [(abs_lt.mp hdiff).1]

/-- On any compact space `A`, the positive cone of `C(A, ℝ)` has nonempty interior (witnessed by
the constant function `1`). -/
theorem nonempty_interior_nonneg :
    (interior {f : C(A, ℝ) | 0 ≤ f}).Nonempty := by
  rw [interior_nonneg]
  exact ⟨1, fun _ ↦ zero_lt_one⟩

end ConeStructure

section VanishingIdeal

variable {A : Type*} [TopologicalSpace A]

/-- The submodule `{f : C(A, ℝ) | ∀ a ∈ C, f a = 0}` of continuous real-valued functions vanishing
on a subset `C ⊆ A`. -/
def vanishingIdeal (C : Set A) : Submodule ℝ C(A, ℝ) where
  carrier := {f : C(A, ℝ) | ∀ a ∈ C, f a = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg a ha := by simp [hf a ha, hg a ha]
  smul_mem' c _ hf a ha := by simp [hf a ha]

/-- Definitional unfolding of `ContinuousMap.vanishingIdeal`. -/
theorem vanishingIdeal_def (C : Set A) :
    (vanishingIdeal C : Set C(A, ℝ)) = {f : C(A, ℝ) | ∀ a ∈ C, f a = 0} := by rfl

@[simp, grind =]
theorem mem_vanishingIdeal_iff {C : Set A} {f : C(A, ℝ)} :
    f ∈ vanishingIdeal C ↔ ∀ a ∈ C, f a = 0 := by rfl

@[simp, grind =]
theorem vanishingIdeal_empty : vanishingIdeal (∅ : Set A) = ⊤ := by
  ext f; simp

@[simp, grind =]
theorem vanishingIdeal_univ : vanishingIdeal (Set.univ : Set A) = ⊥ := by
  ext f
  simp [DFunLike.ext_iff]

/-- For every subset `C ⊆ A`, `ContinuousMap.vanishingIdeal C` is a lattice ideal of `C(A, ℝ)`. -/
theorem isLatticeIdeal_vanishingIdeal (C : Set A) : IsLatticeIdeal (vanishingIdeal C) :=
  (isLatticeIdeal_iff _).mpr fun f g hg hfg a ha ↦ by
    have hle : |f a| ≤ |g a| := by
      have h := ContinuousMap.le_def.mp hfg a
      rwa [apply_abs_eq f a, apply_abs_eq g a] at h
    rw [mem_vanishingIdeal_iff.mp hg a ha, abs_zero] at hle
    exact abs_nonpos_iff.mp hle

/-- For every subset `C ⊆ A`, `ContinuousMap.vanishingIdeal C` is closed in `C(A, ℝ)`. -/
theorem isClosed_vanishingIdeal (C : Set A) : IsClosed (vanishingIdeal C : Set C(A, ℝ)) := by
  have heq : (vanishingIdeal C : Set C(A, ℝ)) =
      ⋂ a ∈ C, {f : C(A, ℝ) | f a = 0} := by
    ext f; simp
  rw [heq]
  exact isClosed_biInter fun a _ ↦ isClosed_eq (continuous_eval_const a) continuous_const

private lemma sup'_mem_of_isLatticeIdeal {I : Submodule ℝ C(A, ℝ)} (hI : IsLatticeIdeal I)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w : ι → C(A, ℝ)}
    (hw : ∀ i ∈ s, w i ∈ I) : s.sup' hs w ∈ I := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hw i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    rw [Finset.sup'_cons ht]
    exact hI.sup_mem (hw i (Finset.mem_cons_self i t))
      (ih fun j hj ↦ hw j (Finset.mem_cons_of_mem hj))

private lemma apply_le_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (w : ι → C(A, ℝ))
    {i : ι} (hi : i ∈ s) (a : A) :
    w i a ≤ (s.sup' hs w) a := by
  have hle : w i ≤ s.sup' hs w := Finset.le_sup' w hi
  exact ContinuousMap.le_def.mp hle a

/-- On a compact space `A`, every closed lattice ideal `I` of `C(A, ℝ)` equals the vanishing ideal
of its common zero locus `{a : A | ∀ f ∈ I, f a = 0}`. -/
theorem eq_vanishingIdeal_of_isClosed_isLatticeIdeal [CompactSpace A]
    {I : Submodule ℝ C(A, ℝ)} (hclosed : IsClosed (I : Set C(A, ℝ))) (hI : IsLatticeIdeal I) :
    I = vanishingIdeal {a : A | ∀ f ∈ I, f a = 0} := by
  let Z : Set A := {a : A | ∀ f ∈ I, f a = 0}
  refine le_antisymm (fun f hf ↦ mem_vanishingIdeal_iff.mpr fun a (ha : a ∈ Z) ↦ ha f hf) ?_
  have hnonneg : ∀ u : C(A, ℝ), 0 ≤ u → u ∈ vanishingIdeal Z → u ∈ I := fun u hu0 huZ ↦ by
    rw [← SetLike.mem_coe, ← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let K : Set A := {a : A | ε / 2 ≤ u a}
    have hK_closed : IsClosed K := isClosed_le continuous_const u.continuous
    have hK_cpt : IsCompact K := hK_closed.isCompact
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · refine ⟨0, I.zero_mem, ?_⟩
      rw [dist_zero_right]
      refine (u.norm_lt_iff hε).mpr fun a ↦ ?_
      have hanot : a ∉ K := hK_emp ▸ Set.notMem_empty a
      have hlt : u a < ε / 2 := not_le.mp hanot
      have hu0a : 0 ≤ u a := by
        simpa only [coe_zero, Pi.zero_apply] using ContinuousMap.le_def.mp hu0 a
      rw [Real.norm_eq_abs, abs_of_nonneg hu0a]
      exact hlt.trans (half_lt_self hε)
    · have hex : ∀ x : K, ∃ w : C(A, ℝ), w ∈ I ∧ 0 ≤ w ∧ u x.1 < w x.1 := fun ⟨x, hxK⟩ ↦ by
        have hxZ : x ∉ Z := fun hZ ↦ by
          have hu0x : u x = 0 := mem_vanishingIdeal_iff.mp huZ x hZ
          have hge : ε / 2 ≤ u x := hxK
          linarith
        change ¬ (∀ f ∈ I, f x = 0) at hxZ
        push Not at hxZ
        obtain ⟨f, hfI, hfx⟩ := hxZ
        have habs_pos : 0 < |f x| := abs_pos.mpr hfx
        let c : ℝ := (‖u‖ + 1) / |f x|
        have hc : 0 ≤ c := div_nonneg (by positivity) habs_pos.le
        have hcw0 : 0 ≤ c • |f| := smul_nonneg hc (abs_nonneg f)
        refine ⟨c • |f|, I.smul_mem c (hI.abs_mem hfI), hcw0, ?_⟩
        rw [smul_apply, apply_abs_eq f x, smul_eq_mul]
        dsimp only [c]
        rw [div_mul_cancel₀ _ habs_pos.ne']
        linarith [u.apply_le_norm x]
      choose w hwI hw0 hwu using hex
      have hopen : ∀ x : K, IsOpen {y : A | u y < w x y} :=
        fun x ↦ isOpen_lt u.continuous (w x).continuous
      have hcov : K ⊆ ⋃ x : K, {y : A | u y < w x y} :=
        fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hwu ⟨y, hy⟩⟩
      obtain ⟨F, hFcov⟩ := hK_cpt.elim_finite_subcover (fun x : K ↦ {y : A | u y < w x y})
        hopen hcov
      have hF_ne : F.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := hK_ne
        obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion₂.mp (hFcov hy₀)
        exact ⟨x₀, hx₀.1⟩
      let W : C(A, ℝ) := F.sup' hF_ne w
      have hWI : W ∈ I := sup'_mem_of_isLatticeIdeal hI hF_ne fun x _ ↦ hwI x
      have hW0 : 0 ≤ W := ContinuousMap.le_def.mpr fun a ↦ by
        have ⟨x₀, hx₀⟩ := hF_ne
        exact (ContinuousMap.le_def.mp (hw0 x₀) a).trans (apply_le_sup' hF_ne w hx₀ a)
      let h : C(A, ℝ) := u ⊓ W
      have hh0 : 0 ≤ h := le_inf hu0 hW0
      have hhI : h ∈ I := (isLatticeIdeal_iff I).mp hI hWI (abs_le_abs_of_nonneg hh0 inf_le_right)
      refine ⟨h, hhI, ?_⟩
      rw [dist_eq_norm]
      refine ((u - h).norm_lt_iff hε).mpr fun a ↦ ?_
      by_cases haK : a ∈ K
      · obtain ⟨x, hxF, hax⟩ := Set.mem_iUnion₂.mp (hFcov haK)
        have huW : u a ≤ W a := (le_of_lt hax).trans (apply_le_sup' hF_ne w hxF a)
        have hha : h a = u a := by
          simp only [h, inf_apply, inf_eq_left.mpr huW]
        simp [hha, hε]
      · have hlt : u a < ε / 2 := not_le.mp haK
        have hha0 : 0 ≤ h a := by
          simpa only [coe_zero, Pi.zero_apply] using ContinuousMap.le_def.mp hh0 a
        have hhau : h a ≤ u a := ContinuousMap.le_def.mp (inf_le_left (a := u) (b := W)) a
        rw [sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hhau)]
        linarith
  intro g hg
  have hIdZ := isLatticeIdeal_vanishingIdeal Z
  have hg_pos : g⁺ ∈ vanishingIdeal Z :=
    (isLatticeIdeal_iff _).mp hIdZ (hIdZ.abs_mem hg)
      (abs_le_abs_of_nonneg (posPart_nonneg g) (sup_le (le_abs_self g) (abs_nonneg g)))
  have hg_neg : g⁻ ∈ vanishingIdeal Z :=
    (isLatticeIdeal_iff _).mp hIdZ (hIdZ.abs_mem hg)
      (abs_le_abs_of_nonneg (negPart_nonneg g) (sup_le (neg_le_abs g) (abs_nonneg g)))
  rw [← posPart_sub_negPart g]
  exact I.sub_mem (hnonneg g⁺ (posPart_nonneg g) hg_pos) (hnonneg g⁻ (negPart_nonneg g) hg_neg)

/-- On a compact Hausdorff space `A`, the common zero locus of `ContinuousMap.vanishingIdeal C`
for any closed subset `C ⊆ A` recovers `C` (by Urysohn's lemma). -/
theorem zeroLocus_vanishingIdeal_of_isClosed [CompactSpace A] [T2Space A] {C : Set A}
    (hC : IsClosed C) :
    {a : A | ∀ f ∈ vanishingIdeal C, f a = 0} = C := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_) (fun a ha f hf ↦ mem_vanishingIdeal_iff.mp hf a ha)
  by_contra haC
  obtain ⟨f, hfC, hfa, -⟩ := exists_continuous_zero_one_of_isClosed hC isClosed_singleton
    (Set.disjoint_singleton_right.mpr haC)
  have hf_mem : f ∈ vanishingIdeal C := mem_vanishingIdeal_iff.mpr fun x hx ↦ hfC hx
  have h1 : f a = 1 := hfa (Set.mem_singleton a)
  exact one_ne_zero (h1.symm.trans (ha f hf_mem))

/-- On a compact Hausdorff space `A`, `vanishingIdeal C = ⊥` for closed `C` iff `C = Set.univ`. -/
theorem vanishingIdeal_eq_bot_iff [CompactSpace A] [T2Space A] {C : Set A} (hC : IsClosed C) :
    vanishingIdeal C = ⊥ ↔ C = Set.univ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ vanishingIdeal_univ⟩
  rw [← zeroLocus_vanishingIdeal_of_isClosed hC, h]
  ext a
  simp

/-- On a compact Hausdorff space `A`, `vanishingIdeal C = ⊤` for closed `C` iff `C = ∅`. -/
theorem vanishingIdeal_eq_top_iff [CompactSpace A] [T2Space A] {C : Set A} (hC : IsClosed C) :
    vanishingIdeal C = ⊤ ↔ C = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ vanishingIdeal_empty⟩
  rw [← zeroLocus_vanishingIdeal_of_isClosed hC, h]
  ext a
  simp only [Set.mem_ofPred_eq, Submodule.mem_top, forall_true_left, Set.mem_empty_iff_false,
    iff_false]
  intro hall
  exact one_ne_zero (hall 1)

end VanishingIdeal

end ContinuousMap

/-! ### Part 2: Quasi-Interior Points, Strictly Positive Duals, and Ideal Irreducibility -/

namespace BanachLattice

section QuasiInteriorDefs

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Preorder E] [Module ℝ E]
  [ContinuousAdd E] [ContinuousConstSMul ℝ E]

/-- An element `f : E` is a *quasi-interior point* of the positive cone if `0 ≤ f` and the real
linear span of the order interval `[0, f]` is dense in `E`. -/
def IsQuasiInterior (f : E) : Prop :=
  0 ≤ f ∧ (Submodule.span ℝ (Set.Icc (0 : E) f)).topologicalClosure = ⊤

/-- Definitional unfolding of `BanachLattice.IsQuasiInterior`. -/
theorem isQuasiInterior_def (f : E) :
    IsQuasiInterior f =
      (0 ≤ f ∧ (Submodule.span ℝ (Set.Icc (0 : E) f)).topologicalClosure = ⊤) := by rfl

@[simp, grind =]
theorem isQuasiInterior_iff {f : E} :
    IsQuasiInterior f ↔
      0 ≤ f ∧ (Submodule.span ℝ (Set.Icc (0 : E) f)).topologicalClosure = ⊤ := by rfl

/-- Every quasi-interior point is nonnegative. -/
theorem IsQuasiInterior.nonneg {f : E} (hf : IsQuasiInterior f) : 0 ≤ f := by exact hf.1

/-- For a quasi-interior point `f`, the topological closure of `span ℝ [0, f]` is `⊤`. -/
theorem IsQuasiInterior.topologicalClosure_span_Icc {f : E} (hf : IsQuasiInterior f) :
    (Submodule.span ℝ (Set.Icc (0 : E) f)).topologicalClosure = ⊤ := by exact hf.2

/-- For a quasi-interior point `f`, `span ℝ [0, f]` is dense in `E`. -/
theorem IsQuasiInterior.dense_span_Icc {f : E} (hf : IsQuasiInterior f) :
    Dense (Submodule.span ℝ (Set.Icc (0 : E) f) : Set E) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr hf.topologicalClosure_span_Icc

end QuasiInteriorDefs

section QuasiInteriorNormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E]

/-- Every interior point of the positive cone `{x : E | 0 ≤ x}` is a quasi-interior point. -/
theorem IsQuasiInterior.of_mem_interior {f : E} (hf : f ∈ interior {x : E | 0 ≤ x}) :
    IsQuasiInterior f := by
  have hf0 : 0 ≤ f := interior_subset hf
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior f hf
  refine ⟨hf0, ?_⟩
  have hspan_top : Submodule.span ℝ (Set.Icc (0 : E) f) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let t : ℝ := r / (2 * (‖x‖ + 1))
    have ht : 0 < t := by positivity
    have hnorm : t * ‖x‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖x‖ + 1))]
      nlinarith [norm_nonneg x]
    have hpos_mem : 0 ≤ f + t • x := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]
      exact hnorm
    have hneg_mem : 0 ≤ f - t • x := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      exact hnorm
    let y : E := (2⁻¹ : ℝ) • (f + t • x)
    have hy_mem : y ∈ Set.Icc (0 : E) f := by
      refine ⟨smul_nonneg (by norm_num) hpos_mem, sub_nonneg.mp ?_⟩
      have hdiff : f - y = (2⁻¹ : ℝ) • (f - t • x) := by
        dsimp only [y]; rw [smul_add, smul_sub]; module
      rw [hdiff]
      exact smul_nonneg (by norm_num) hneg_mem
    have hf_half : (2⁻¹ : ℝ) • f ∈ Set.Icc (0 : E) f := by
      refine ⟨smul_nonneg (by norm_num) hf0, sub_nonneg.mp ?_⟩
      rw [show f - (2⁻¹ : ℝ) • f = (2⁻¹ : ℝ) • f by module]
      exact smul_nonneg (by norm_num) hf0
    have hx_eq : x = ((2⁻¹ * t)⁻¹ : ℝ) • (y - (2⁻¹ : ℝ) • f) := by
      have hsub : y - (2⁻¹ : ℝ) • f = (2⁻¹ * t) • x := by
        dsimp only [y]; rw [smul_add, mul_smul]; abel
      rw [hsub, inv_smul_smul₀ (mul_ne_zero (by norm_num) ht.ne')]
    rw [hx_eq]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.subset_span hy_mem) (Submodule.subset_span hf_half))
  rw [hspan_top]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp (by simp)

private lemma span_Icc_le_multiple {f : E} (hf : 0 ≤ f) {v : E}
    (hv : v ∈ Submodule.span ℝ (Set.Icc (0 : E) f)) :
    ∃ M : ℝ, 0 < M ∧ -(M • f) ≤ v ∧ v ≤ M • f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · intro y hy
    refine ⟨1, zero_lt_one, ?_, by simpa using hy.2⟩
    have hneg : -f ≤ 0 := neg_nonpos.mpr hf
    simpa [one_smul] using hneg.trans hy.1
  · refine ⟨1, zero_lt_one, ?_, by simpa using hf⟩
    simpa [one_smul] using neg_nonpos.mpr hf
  · rintro x y - - ⟨Mx, hMx, hx1, hx2⟩ ⟨My, hMy, hy1, hy2⟩
    refine ⟨Mx + My, add_pos hMx hMy, ?_, ?_⟩
    · rw [add_smul, neg_add]
      exact add_le_add hx1 hy1
    · rw [add_smul]
      exact add_le_add hx2 hy2
  · rintro c x - ⟨M, hM, hx1, hx2⟩
    rcases le_or_gt 0 c with hc | hc
    · refine ⟨(c + 1) * M, mul_pos (by linarith) hM, ?_, ?_⟩
      · have hcx : c • -(M • f) ≤ c • x := smul_le_smul_of_nonneg_left hx1 hc
        have hle : -(((c + 1) * M) • f) ≤ c • -(M • f) := by
          rw [smul_neg, ← mul_smul, neg_le_neg_iff, add_mul, one_mul, add_smul]
          exact le_add_of_nonneg_right (smul_nonneg hM.le hf)
        exact hle.trans hcx
      · have hcx : c • x ≤ c • (M • f) := smul_le_smul_of_nonneg_left hx2 hc
        have hle : c • (M • f) ≤ ((c + 1) * M) • f := by
          rw [← mul_smul, add_mul, one_mul, add_smul]
          exact le_add_of_nonneg_right (smul_nonneg hM.le hf)
        exact hcx.trans hle
    · have hcneg : 0 < -c := neg_pos.mpr hc
      refine ⟨(-c + 1) * M, mul_pos (by linarith) hM, ?_, ?_⟩
      · have h1 : (-c) • x ≤ (-c) • (M • f) := smul_le_smul_of_nonneg_left hx2 hcneg.le
        rw [neg_smul, neg_le_iff_add_nonneg] at h1
        have h3 : -((-c) • (M • f)) ≤ c • x :=
          neg_le_iff_add_nonneg.mpr (by simpa [add_comm] using h1)
        have hle : -(((-c + 1) * M) • f) ≤ -((-c) • (M • f)) := by
          rw [← mul_smul, neg_le_neg_iff, add_mul, one_mul, add_smul]
          exact le_add_of_nonneg_right (smul_nonneg hM.le hf)
        exact hle.trans h3
      · have h1 : (-c) • -(M • f) ≤ (-c) • x := smul_le_smul_of_nonneg_left hx1 hcneg.le
        rw [smul_neg, neg_smul, neg_neg, neg_smul] at h1
        have h1' : c • x ≤ (-c) • (M • f) := by
          rw [neg_smul]
          exact le_neg.mp h1
        have hle : (-c) • (M • f) ≤ ((-c + 1) * M) • f := by
          rw [← mul_smul, add_mul, one_mul, add_smul]
          exact le_add_of_nonneg_right (smul_nonneg hM.le hf)
        exact h1'.trans hle

/-- When `{x : E | 0 ≤ x}` has nonempty interior, every quasi-interior point belongs to
`interior {x : E | 0 ≤ x}`. -/
theorem IsQuasiInterior.mem_interior_of_nonempty {f : E} (hf : IsQuasiInterior f)
    (hne : (interior {x : E | 0 ≤ x}).Nonempty) :
    f ∈ interior {x : E | 0 ≤ x} := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  obtain ⟨v, hv_span, hv_dist⟩ := Metric.mem_closure_iff.mp
    (hf.dense_span_Icc.closure_eq.symm ▸ Set.mem_univ u) r hr
  have hv_int : v ∈ interior {x : E | 0 ≤ x} :=
    hball (by rwa [Metric.mem_ball, dist_comm])
  obtain ⟨M, hM, -, hvM⟩ := span_Icc_le_multiple hf.nonneg hv_span
  have hle : M⁻¹ • v ≤ f := by
    have h := smul_le_smul_of_nonneg_left hvM (inv_nonneg.mpr hM.le)
    rwa [smul_smul, inv_mul_cancel₀ hM.ne', one_smul] at h
  obtain ⟨δ, hδ, hball_v⟩ := Metric.isOpen_iff.mp isOpen_interior v hv_int
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨M⁻¹ * δ, mul_pos (inv_pos.mpr hM) hδ, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hz_ball : M • (y - f) + v ∈ Metric.ball v δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hM]
    exact (lt_inv_mul_iff₀ hM).mp hy
  have hz0 : 0 ≤ M • (y - f) + v := interior_subset (hball_v hz_ball)
  have hsub : 0 ≤ (y - f) + M⁻¹ • v := by
    have h := smul_le_smul_of_nonneg_left hz0 (inv_nonneg.mpr hM.le)
    rwa [smul_zero, smul_add, smul_smul, inv_mul_cancel₀ hM.ne', one_smul] at h
  have hsum : (y - f) + M⁻¹ • v ≤ (y - f) + f := add_le_add_right hle (y - f)
  change 0 ≤ y
  simpa only [sub_add_cancel] using hsub.trans hsum

/-- When `(interior {x : E | 0 ≤ x}).Nonempty`, quasi-interiority characterizes the norm interior
of the positive cone. -/
theorem isQuasiInterior_iff_mem_interior (hne : (interior {x : E | 0 ≤ x}).Nonempty) (f : E) :
    IsQuasiInterior f ↔ f ∈ interior {x : E | 0 ≤ x} :=
  ⟨fun hf ↦ hf.mem_interior_of_nonempty hne, IsQuasiInterior.of_mem_interior⟩

end QuasiInteriorNormed

section QuasiInteriorDual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E] [IsOrderedAddMonoid E]

/-- Every nonzero positive continuous linear functional is strictly positive on every quasi-interior
point of the positive cone. -/
theorem IsQuasiInterior.dual_apply_pos {f : E} (hf : IsQuasiInterior f) {φ : StrongDual ℝ E}
    (hφ_nonneg : ∀ x : E, 0 ≤ x → 0 ≤ φ x) (hφ_ne : φ ≠ 0) :
    0 < φ f := by
  by_contra hle
  push Not at hle
  have hf0 : φ f = 0 := le_antisymm hle (hφ_nonneg f hf.nonneg)
  have hIcc_zero : ∀ y ∈ Set.Icc (0 : E) f, φ y = 0 := fun y hy ↦ by
    have h1 : 0 ≤ φ y := hφ_nonneg y hy.1
    have h2 : 0 ≤ φ (f - y) := hφ_nonneg (f - y) (sub_nonneg.mpr hy.2)
    rw [map_sub, hf0, zero_sub, neg_nonneg] at h2
    exact le_antisymm h2 h1
  have hspan_zero : ∀ y ∈ Submodule.span ℝ (Set.Icc (0 : E) f), φ y = 0 := by
    intro y hy
    refine Submodule.span_induction hIcc_zero (map_zero φ)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hy
  have hker_closed : IsClosed (LinearMap.ker φ.toLinearMap : Set E) := φ.isClosed_ker
  have hcl_le : (Submodule.span ℝ (Set.Icc (0 : E) f)).topologicalClosure ≤
      LinearMap.ker φ.toLinearMap :=
    Submodule.topologicalClosure_minimal _ (fun y hy ↦ hspan_zero y hy) hker_closed
  rw [hf.topologicalClosure_span_Icc, top_le_iff] at hcl_le
  exact hφ_ne (ContinuousLinearMap.ext fun x ↦ by
    change x ∈ LinearMap.ker φ.toLinearMap
    rw [hcl_le]
    trivial)

end QuasiInteriorDual

section IrreducibilityAndStrongPositivity

/-- A continuous linear functional `φ : StrongDual ℝ E` on an ordered normed space is *strictly
positive* if it maps nonnegative elements to nonnegative reals and nonzero nonnegative elements to
strictly positive reals. -/
def IsStrictlyPositiveDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    (φ : StrongDual ℝ E) : Prop :=
  (∀ x : E, 0 ≤ x → 0 ≤ φ x) ∧ (∀ x : E, 0 ≤ x → x ≠ 0 → 0 < φ x)

/-- Definitional unfolding of `BanachLattice.IsStrictlyPositiveDual`. -/
theorem isStrictlyPositiveDual_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (φ : StrongDual ℝ E) :
    IsStrictlyPositiveDual φ =
      ((∀ x : E, 0 ≤ x → 0 ≤ φ x) ∧ (∀ x : E, 0 ≤ x → x ≠ 0 → 0 < φ x)) := by rfl

@[simp, grind =]
theorem isStrictlyPositiveDual_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] {φ : StrongDual ℝ E} :
    IsStrictlyPositiveDual φ ↔
      (∀ x : E, 0 ≤ x → 0 ≤ φ x) ∧ (∀ x : E, 0 ≤ x → x ≠ 0 → 0 < φ x) := by rfl

/-- Applying a strictly positive dual functional to a nonzero nonnegative element gives a strictly
positive value. -/
theorem IsStrictlyPositiveDual.apply_pos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] {φ : StrongDual ℝ E} (hφ : IsStrictlyPositiveDual φ) {x : E} (hx : 0 ≤ x)
    (hx0 : x ≠ 0) : 0 < φ x := by
  exact hφ.2 x hx hx0

/-- Applying a strictly positive dual functional to a nonnegative element gives a nonnegative
value. -/
theorem IsStrictlyPositiveDual.apply_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] {φ : StrongDual ℝ E} (hφ : IsStrictlyPositiveDual φ) {x : E} (hx : 0 ≤ x) :
    0 ≤ φ x := by
  exact hφ.1 x hx

/-- A bounded linear operator `T : E →L[ℝ] E` on a real normed vector lattice is *ideal
irreducible* if every closed `T`-invariant lattice ideal of `E` is either `⊥` or `⊤`. -/
def IsIdealIrreducible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (T : E →L[ℝ] E) : Prop :=
  ∀ I : Submodule ℝ E, IsClosed (I : Set E) → IsLatticeIdeal I → (∀ x ∈ I, T x ∈ I) →
    I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `BanachLattice.IsIdealIrreducible`. -/
theorem isIdealIrreducible_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (T : E →L[ℝ] E) :
    IsIdealIrreducible T =
      (∀ I : Submodule ℝ E, IsClosed (I : Set E) → IsLatticeIdeal I → (∀ x ∈ I, T x ∈ I) →
        I = ⊥ ∨ I = ⊤) := by rfl

@[simp, grind =]
theorem isIdealIrreducible_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    {T : E →L[ℝ] E} :
    IsIdealIrreducible T ↔
      ∀ I : Submodule ℝ E, IsClosed (I : Set E) → IsLatticeIdeal I → (∀ x ∈ I, T x ∈ I) →
        I = ⊥ ∨ I = ⊤ := by rfl

/-- A bounded linear operator `T : E →L[ℝ] E` on an ordered real normed space is *eventually
strongly positive* (Schaefer strong positivity) if for every nonzero `x ≥ 0` there exists `p > 0`
such that `(T ^ p) x` is a quasi-interior point of the positive cone. -/
def IsEventuallyStronglyPositive {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (T : E →L[ℝ] E) : Prop :=
  ∀ x : E, 0 ≤ x → x ≠ 0 → ∃ p : ℕ, 0 < p ∧ IsQuasiInterior ((T ^ p) x)

/-- Definitional unfolding of `BanachLattice.IsEventuallyStronglyPositive`. -/
theorem isEventuallyStronglyPositive_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (T : E →L[ℝ] E) :
    IsEventuallyStronglyPositive T =
      (∀ x : E, 0 ≤ x → x ≠ 0 → ∃ p : ℕ, 0 < p ∧ IsQuasiInterior ((T ^ p) x)) := by rfl

@[simp, grind =]
theorem isEventuallyStronglyPositive_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] {T : E →L[ℝ] E} :
    IsEventuallyStronglyPositive T ↔
      ∀ x : E, 0 ≤ x → x ≠ 0 → ∃ p : ℕ, 0 < p ∧ IsQuasiInterior ((T ^ p) x) := by rfl

private lemma pow_apply_mem_of_invariant {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]
    {T : E →L[𝕜] E} {I : Submodule 𝕜 E} (hinv : ∀ x ∈ I, T x ∈ I) :
    ∀ (m : ℕ) {x : E}, x ∈ I → (T ^ m) x ∈ I
  | 0, _, hx => by simpa using hx
  | m + 1, x, hx => by
    rw [pow_succ', mul_apply_eq_comp]
    exact hinv _ (pow_apply_mem_of_invariant hinv m hx)

/-- Every positive eventually strongly positive operator maps `interior {x : E | 0 ≤ x}` into
itself. -/
theorem IsEventuallyStronglyPositive.mapsTo_interior {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {T : E →L[ℝ] E} (hT : IsPositiveLinearMap T) (hsp : IsEventuallyStronglyPositive T) :
    MapsTo T (interior {x : E | 0 ≤ x}) (interior {x : E | 0 ≤ x}) := by
  intro f hf
  have hne : (interior {x : E | 0 ≤ x}).Nonempty := ⟨f, hf⟩
  have hf0 : 0 ≤ f := interior_subset hf
  by_cases h0 : f = 0
  · subst h0
    rw [map_zero]
    by_cases hsub : Subsingleton E
    · have heq : {x : E | 0 ≤ x} = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ show 0 ≤ x by rw [hsub.elim 0 x]
      rw [heq, interior_univ]
      exact Set.mem_univ 0
    · exfalso
      rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hf
      let t : ℝ := r / (2 * (‖x₀‖ + 1))
      have ht : 0 < t := by positivity
      have htnorm : t * ‖x₀‖ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖x₀‖ + 1))]
        nlinarith [norm_nonneg x₀]
      let w : E := t • x₀
      have hw_ball : w ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        exact htnorm
      have hnw_ball : -w ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        exact htnorm
      have hw0 : 0 ≤ w := interior_subset (hball hw_ball)
      have hnw0 : 0 ≤ -w := interior_subset (hball hnw_ball)
      have hw_eq : w = 0 := le_antisymm (neg_nonneg.mp hnw0) hw0
      exact hx₀ ((smul_eq_zero.mp hw_eq).resolve_left ht.ne')
  · obtain ⟨p, hp, hp_qi⟩ := hsp f hf0 h0
    have hp_int : (T ^ p) f ∈ interior {x : E | 0 ≤ x} :=
      (isQuasiInterior_iff_mem_interior hne _).mp hp_qi
    obtain ⟨r, hr, hball_f⟩ := Metric.isOpen_iff.mp isOpen_interior f hf
    let y : E := (T ^ (p - 1)) f
    let t : ℝ := r / (2 * (‖y‖ + 1))
    have ht : 0 < t := by positivity
    have hty : f - t • y ∈ Metric.ball f r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖y‖ + 1))]
      nlinarith [norm_nonneg y]
    have hle_f : y ≤ t⁻¹ • f := by
      have h1 : t • y ≤ f := sub_nonneg.mp (interior_subset (hball_f hty))
      have h2 := smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr ht.le)
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h2
    have hle_Tf : (T ^ p) f ≤ t⁻¹ • T f := by
      have h1 := hT.monotone hle_f
      have hTp : T y = (T ^ p) f := by
        dsimp only [y]
        have hmul : (T * T ^ (p - 1)) f = T ((T ^ (p - 1)) f) := by rw [mul_apply_eq_comp]
        rw [← hmul, ← pow_succ', Nat.sub_add_cancel hp]
      rwa [hTp, map_smul] at h1
    obtain ⟨δ, hδ, hball_p⟩ := Metric.isOpen_iff.mp isOpen_interior ((T ^ p) f) hp_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨t * δ, mul_pos ht hδ, fun z hz ↦ ?_⟩
    have hz_ball : t⁻¹ • z - (t⁻¹ • T f - (T ^ p) f) ∈ Metric.ball ((T ^ p) f) δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have heq : t⁻¹ • z - (t⁻¹ • T f - (T ^ p) f) - (T ^ p) f = t⁻¹ • (z - T f) := by
        rw [smul_sub]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      exact (inv_mul_lt_iff₀ ht).mpr hz
    have hz1 : 0 ≤ t⁻¹ • z - (t⁻¹ • T f - (T ^ p) f) := interior_subset (hball_p hz_ball)
    have hz2 : 0 ≤ t⁻¹ • T f - (T ^ p) f := sub_nonneg.mpr hle_Tf
    have hz3 : 0 ≤ t⁻¹ • z := by simpa [sub_add_cancel] using add_nonneg hz1 hz2
    have hz4 := smul_le_smul_of_nonneg_left hz3 ht.le
    change 0 ≤ z
    rwa [smul_zero, smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hz4

/-- Every iterate `T ^ n` of a positive eventually strongly positive operator maps
`interior {x : E | 0 ≤ x}` into itself. -/
theorem IsEventuallyStronglyPositive.mapsTo_interior_pow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {T : E →L[ℝ] E} (hT : IsPositiveLinearMap T) (hsp : IsEventuallyStronglyPositive T) (n : ℕ) :
    MapsTo (T ^ n) (interior {x : E | 0 ≤ x}) (interior {x : E | 0 ≤ x}) := by
  intro f hf
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hsp.mapsTo_interior hT ih

/-- If `T : E →L[ℝ] E` is positive and eventually strongly positive on an ordered real normed space
with `(interior {x : E | 0 ≤ x}).Nonempty`, then every power `T ^ k` (`k ≥ 1`) is eventually
strongly positive. -/
theorem IsEventuallyStronglyPositive.pow {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] {T : E →L[ℝ] E}
    (hT : IsPositiveLinearMap T) (hsp : IsEventuallyStronglyPositive T)
    (hne : (interior {x : E | 0 ≤ x}).Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    IsEventuallyStronglyPositive (T ^ k) := by
  intro x hx hx0
  obtain ⟨p, hp, hp_qi⟩ := hsp x hx hx0
  have hp_int : (T ^ p) x ∈ interior {x : E | 0 ≤ x} :=
    (isQuasiInterior_iff_mem_interior hne _).mp hp_qi
  have hpow_int : ((T ^ k) ^ p) x ∈ interior {x : E | 0 ≤ x} := by
    rw [← pow_mul]
    have heq : k * p = (k * p - p) + p := (Nat.sub_add_cancel (Nat.le_mul_of_pos_left p hk)).symm
    rw [heq, pow_add, mul_apply_eq_comp]
    exact hsp.mapsTo_interior_pow hT (k * p - p) hp_int
  exact ⟨p, hp, (isQuasiInterior_iff_mem_interior hne _).mpr hpow_int⟩

/-- On a real normed vector lattice, every eventually strongly positive operator `T : E →L[ℝ] E` is
ideal irreducible. -/
theorem IsEventuallyStronglyPositive.isIdealIrreducible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    {T : E →L[ℝ] E} (hsp : IsEventuallyStronglyPositive T) :
    IsIdealIrreducible T := by
  intro I hclosed hI hinv
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hyabs_mem : |y| ∈ I := hI.abs_mem hyI
    have hyabs_ne : |y| ≠ 0 := fun h0 ↦ hy0 <| le_antisymm
      (by simpa [h0] using le_abs_self y)
      (neg_nonpos.mp (by simpa [h0] using neg_le_abs y))
    obtain ⟨p, _, hp_qi⟩ := hsp |y| (abs_nonneg y) hyabs_ne
    have hTp_mem : (T ^ p) |y| ∈ I := pow_apply_mem_of_invariant hinv p hyabs_mem
    have hIcc_le : Set.Icc (0 : E) ((T ^ p) |y|) ⊆ (I : Set E) := fun z hz ↦
      (isLatticeIdeal_iff I).mp hI hTp_mem (abs_le_abs_of_nonneg hz.1 hz.2)
    have hspan_le : Submodule.span ℝ (Set.Icc (0 : E) ((T ^ p) |y|)) ≤ I :=
      Submodule.span_le.mpr hIcc_le
    have hcl_le : (Submodule.span ℝ (Set.Icc (0 : E) ((T ^ p) |y|))).topologicalClosure ≤ I :=
      Submodule.topologicalClosure_minimal _ hspan_le hclosed
    rw [hp_qi.topologicalClosure_span_Icc] at hcl_le
    exact top_le_iff.mp hcl_le

/-- For a positive eventually strongly positive operator `T : E →L[ℝ] E` on a real normed vector
lattice with `(interior {x : E | 0 ≤ x}).Nonempty`, every power `T ^ k` (`k ≥ 1`) is ideal
irreducible. -/
theorem IsEventuallyStronglyPositive.isIdealIrreducible_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {T : E →L[ℝ] E} (hT : IsPositiveLinearMap T) (hsp : IsEventuallyStronglyPositive T)
    (hne : (interior {x : E | 0 ≤ x}).Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    IsIdealIrreducible (T ^ k) :=
  (hsp.pow hT hne hk).isIdealIrreducible

end IrreducibilityAndStrongPositivity

/-! ### Part 3: Concrete Witnesses and Sharpness Counterexamples on `Fin 2 → ℝ` -/

section Witnesses

/-- Positive witness: `![1, 1] : Fin 2 → ℝ` is a quasi-interior point of the positive cone. -/
theorem isQuasiInterior_ones_fin_two : IsQuasiInterior (![1, 1] : Fin 2 → ℝ) := by
  refine IsQuasiInterior.of_mem_interior ?_
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1, zero_lt_one, fun f hf i ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hf
  have hi : |f i - 1| < 1 := by
    have h := (norm_le_pi_norm (f - ![1, 1]) i).trans_lt hf
    fin_cases i <;> simpa [Real.norm_eq_abs] using h
  change 0 ≤ f i
  linarith [(abs_lt.mp hi).1]

/-- Negative witness: `![1, 0] : Fin 2 → ℝ` is nonnegative and nonzero, yet not quasi-interior. -/
theorem not_isQuasiInterior_e0_fin_two : ¬ IsQuasiInterior (![1, 0] : Fin 2 → ℝ) := by
  intro h
  let φ : StrongDual ℝ (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hφ_nonneg : ∀ x : Fin 2 → ℝ, 0 ≤ x → 0 ≤ φ x := fun x hx ↦ hx 1
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 (![0, 1] : Fin 2 → ℝ)
    simp [φ] at h1
  have hpos := h.dual_apply_pos hφ_nonneg hφ_ne
  simp [φ] at hpos

/-- Coordinate-sum continuous linear functional `v ↦ v 0 + v 1` on `Fin 2 → ℝ`. -/
noncomputable def sumDualFinTwo : StrongDual ℝ (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 0 + v 1
      map_add' := fun a b ↦ by simp; ring
      map_smul' := fun c a ↦ by simp; ring }

/-- Definitional unfolding of `BanachLattice.sumDualFinTwo`. -/
theorem sumDualFinTwo_def :
    sumDualFinTwo = LinearMap.toContinuousLinearMap
      { toFun := fun v : Fin 2 → ℝ ↦ v 0 + v 1
        map_add' := fun a b ↦ by simp; ring
        map_smul' := fun c a ↦ by simp; ring } := by rfl

@[simp, grind =]
theorem sumDualFinTwo_apply (v : Fin 2 → ℝ) : sumDualFinTwo v = v 0 + v 1 := by rfl

/-- Positive witness: `sumDualFinTwo` (`v ↦ v 0 + v 1`) is a strictly positive continuous linear
functional on `Fin 2 → ℝ`. -/
theorem isStrictlyPositiveDual_sum_fin_two : IsStrictlyPositiveDual sumDualFinTwo := by
  refine ⟨fun x hx ↦ add_nonneg (hx 0) (hx 1), fun x hx hx0 ↦ ?_⟩
  rw [sumDualFinTwo_apply]
  have hx0_nn : 0 ≤ x 0 := hx 0
  have hx1_nn : 0 ≤ x 1 := hx 1
  by_contra hle
  push Not at hle
  have hx0' : x 0 = 0 := by linarith
  have hx1' : x 1 = 0 := by linarith
  exact hx0 (funext fun i ↦ by fin_cases i <;> simp [hx0', hx1'])

/-- First-coordinate continuous linear functional `v ↦ v 0` on `Fin 2 → ℝ`. -/
noncomputable def proj0DualFinTwo : StrongDual ℝ (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `BanachLattice.proj0DualFinTwo`. -/
theorem proj0DualFinTwo_def :
    proj0DualFinTwo = LinearMap.toContinuousLinearMap
      { toFun := fun v : Fin 2 → ℝ ↦ v 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := by rfl

@[simp, grind =]
theorem proj0DualFinTwo_apply (v : Fin 2 → ℝ) : proj0DualFinTwo v = v 0 := by rfl

/-- Negative witness: `proj0DualFinTwo` (`v ↦ v 0`) is a nonzero positive functional on `Fin 2 → ℝ`
that is not strictly positive. -/
theorem not_isStrictlyPositiveDual_proj0_fin_two : ¬ IsStrictlyPositiveDual proj0DualFinTwo := by
  intro h
  have hpos := h.apply_pos (x := ![0, 1]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun h0 ↦ one_ne_zero (congrFun h0 1))
  simp at hpos

/-- Coordinate-averaging operator `(v₀, v₁) ↦ ((v₀ + v₁)/2, (v₀ + v₁)/2)` on `Fin 2 → ℝ`. -/
noncomputable def avgFinTwoOp : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v _ ↦ (2⁻¹ : ℝ) * (v 0 + v 1)
      map_add' := fun a b ↦ by ext i; simp; ring
      map_smul' := fun c a ↦ by ext i; simp; ring }

/-- Definitional unfolding of `BanachLattice.avgFinTwoOp`. -/
theorem avgFinTwoOp_def :
    avgFinTwoOp = LinearMap.toContinuousLinearMap
      { toFun := fun (v : Fin 2 → ℝ) _ ↦ (2⁻¹ : ℝ) * (v 0 + v 1)
        map_add' := fun a b ↦ by ext i; simp; ring
        map_smul' := fun c a ↦ by ext i; simp; ring } := by rfl

@[simp, grind =]
theorem avgFinTwoOp_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    avgFinTwoOp v i = (2⁻¹ : ℝ) * (v 0 + v 1) := by rfl

/-- `avgFinTwoOp` is a positive linear operator on `Fin 2 → ℝ`. -/
theorem isPositiveLinearMap_avgFinTwoOp : IsPositiveLinearMap avgFinTwoOp := by
  intro x hx i
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  change 0 ≤ avgFinTwoOp x i
  rw [avgFinTwoOp_apply]
  linarith

/-- Positive witness: `avgFinTwoOp` on `Fin 2 → ℝ` is eventually strongly positive (in `1` step). -/
theorem isEventuallyStronglyPositive_avg_fin_two : IsEventuallyStronglyPositive avgFinTwoOp := by
  intro x hx hx0
  refine ⟨1, zero_lt_one, ?_⟩
  have hx0_nn : 0 ≤ x 0 := hx 0
  have hx1_nn : 0 ≤ x 1 := hx 1
  have hsum_pos : 0 < x 0 + x 1 := by
    by_contra hle
    push Not at hle
    have hx_0 : x 0 = 0 := by linarith
    have hx_1 : x 1 = 0 := by linarith
    exact hx0 (funext fun i ↦ by fin_cases i <;> simp [hx_0, hx_1])
  have hpow : (avgFinTwoOp ^ 1) x = ((2⁻¹ * (x 0 + x 1)) : ℝ) • (![1, 1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [pow_one]
  rw [hpow]
  refine IsQuasiInterior.of_mem_interior ?_
  have hc : 0 < (2⁻¹ * (x 0 + x 1) : ℝ) := by positivity
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨2⁻¹ * (x 0 + x 1), hc, fun f hf i ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hf
  have hi : |f i - 2⁻¹ * (x 0 + x 1)| < 2⁻¹ * (x 0 + x 1) := by
    have h := (norm_le_pi_norm (f - (2⁻¹ * (x 0 + x 1)) • (![1, 1] : Fin 2 → ℝ)) i).trans_lt hf
    fin_cases i <;> simpa [Real.norm_eq_abs] using h
  change 0 ≤ f i
  linarith [(abs_lt.mp hi).1]

/-- Coordinate-swap operator `(v₀, v₁) ↦ (v₁, v₀)` on `Fin 2 → ℝ`. -/
noncomputable def swapFinTwoOp : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![v 1, v 0]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }

/-- Definitional unfolding of `BanachLattice.swapFinTwoOp`. -/
theorem swapFinTwoOp_def :
    swapFinTwoOp = LinearMap.toContinuousLinearMap
      { toFun := fun v : Fin 2 → ℝ ↦ ![v 1, v 0]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp } := by rfl

@[simp, grind =]
theorem swapFinTwoOp_apply_zero (v : Fin 2 → ℝ) : swapFinTwoOp v 0 = v 1 := by rfl

@[simp, grind =]
theorem swapFinTwoOp_apply_one (v : Fin 2 → ℝ) : swapFinTwoOp v 1 = v 0 := by rfl

/-- `swapFinTwoOp` is a positive linear operator on `Fin 2 → ℝ`. -/
theorem isPositiveLinearMap_swapFinTwoOp : IsPositiveLinearMap swapFinTwoOp := by
  intro x hx i
  fin_cases i
  · exact hx 1
  · exact hx 0

/-- Positive witness for `IsIdealIrreducible`: the coordinate swap `swapFinTwoOp` on `Fin 2 → ℝ`
is ideal irreducible. -/
theorem isIdealIrreducible_swap_fin_two : IsIdealIrreducible swapFinTwoOp := by
  intro I _ hI hinv
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hyabs : |y| ∈ I := hI.abs_mem hyI
    have hswap_abs : swapFinTwoOp |y| ∈ I := hinv _ hyabs
    have hsum : |y| + swapFinTwoOp |y| ∈ I := I.add_mem hyabs hswap_abs
    have hc_pos : 0 < |y 0| + |y 1| := by
      by_contra hle
      push Not at hle
      have h0 : |y 0| = 0 := by linarith [abs_nonneg (y 0), abs_nonneg (y 1)]
      have h1 : |y 1| = 0 := by linarith [abs_nonneg (y 0), abs_nonneg (y 1)]
      exact hy0 (funext fun i ↦ by fin_cases i <;> simp [abs_eq_zero.mp h0, abs_eq_zero.mp h1])
    have hsum_eq : |y| + swapFinTwoOp |y| = (|y 0| + |y 1|) • (![1, 1] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp [add_comm]
    have hones : (![1, 1] : Fin 2 → ℝ) ∈ I := by
      have h := I.smul_mem (|y 0| + |y 1|)⁻¹ hsum
      rwa [hsum_eq, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at h
    rw [eq_top_iff]
    intro x _
    have hle : |x| ≤ |‖x‖ • (![1, 1] : Fin 2 → ℝ)| := fun i ↦ by
      fin_cases i
      · simpa [abs_of_nonneg (norm_nonneg x), Real.norm_eq_abs] using norm_le_pi_norm x 0
      · simpa [abs_of_nonneg (norm_nonneg x), Real.norm_eq_abs] using norm_le_pi_norm x 1
    exact (isLatticeIdeal_iff I).mp hI (I.smul_mem ‖x‖ hones) hle

/-- Sharpness witness separating `IsIdealIrreducible` from `IsEventuallyStronglyPositive`:
`swapFinTwoOp` on `Fin 2 → ℝ` is positive and ideal irreducible yet not eventually strongly
positive. -/
theorem not_isEventuallyStronglyPositive_swap_fin_two :
    ¬ IsEventuallyStronglyPositive swapFinTwoOp := by
  intro hsp
  have he0_nn : (0 : Fin 2 → ℝ) ≤ ![1, 0] := fun i ↦ by fin_cases i <;> norm_num
  have he0_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpow : ∀ q : ℕ, (swapFinTwoOp ^ q) (![1, 0] : Fin 2 → ℝ) =
      if q % 2 = 0 then ![1, 0] else ![0, 1] := fun q ↦ by
    induction q with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change swapFinTwoOp ((swapFinTwoOp ^ k) ![1, 0]) = _
      rw [ih]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp only [hk, ↓reduceIte, hk1, one_ne_zero]
        ext i; fin_cases i <;> simp
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, one_ne_zero, ↓reduceIte, hk1]
        ext i; fin_cases i <;> simp
  obtain ⟨p, -, hp⟩ := hsp (![1, 0] : Fin 2 → ℝ) he0_nn he0_ne
  rw [hpow p] at hp
  split_ifs at hp
  · exact not_isQuasiInterior_e0_fin_two hp
  · have hpos := hp.dual_apply_pos (φ := proj0DualFinTwo) (fun x hx ↦ hx 0) fun h0 ↦ by
      have h1 := DFunLike.congr_fun h0 (![1, 0] : Fin 2 → ℝ)
      simp at h1
    simp at hpos

/-- Negative witness: the identity operator on `Fin 2 → ℝ` is not ideal irreducible. -/
theorem not_isIdealIrreducible_id_fin_two :
    ¬ IsIdealIrreducible (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) := by
  intro hirr
  let I : Submodule ℝ (Fin 2 → ℝ) :=
    { carrier := {f : Fin 2 → ℝ | f 1 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a 1 + b 1 = 0
        change a 1 = 0 at ha
        change b 1 = 0 at hb
        simp [ha, hb]
      smul_mem' := fun c {a} ha ↦ by
        change c * a 1 = 0
        change a 1 = 0 at ha
        simp [ha] }
  have hclosed : IsClosed (I : Set (Fin 2 → ℝ)) :=
    isClosed_eq (continuous_apply 1) continuous_const
  have hI : IsLatticeIdeal I := (isLatticeIdeal_iff I).mpr fun x y hy hxy ↦ by
    have hle : |x 1| ≤ |y 1| := hxy 1
    change y 1 = 0 at hy
    rw [hy, abs_zero] at hle
    exact abs_nonpos_iff.mp hle
  rcases hirr I hclosed hI (fun x hx ↦ hx) with hbot | htop
  · have hmem : (![1, 0] : Fin 2 → ℝ) ∈ I := rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  · have hmem : (![0, 1] : Fin 2 → ℝ) ∈ I := htop ▸ Submodule.mem_top
    exact one_ne_zero hmem

end Witnesses

end BanachLattice

end
