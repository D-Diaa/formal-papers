module

public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteAttractor
public import PaperLib.Dynamics.IteratedFunctionSystem.ShiftSpace

/-!
# Symbolic Coding Maps and Periodic Point Density for Contracting Infinite Iterated Function Systems

This module develops contraction fixed points under `Metric.eLipschitzConst`, the canonical
contracting infinite iterated function system (IIFS) structure on `Dynamics.MetricShiftSpace ι`,
finite-word contraction bounds, symbolic cells and word fixed points, the Miculescu--Mihail
symbolic coding theorem (uniform continuity, semiconjugacy, periodic word-fixed-point density, and
the exact union characterization of surjectivity), finite-alphabet specialization, and the
countable-branch non-surjective coding witness on $\mathbb{R}$.

## Main declarations

- `Dynamics.MetricShiftSpace.prefixWord_add`, `Dynamics.MetricShiftSpace.prefixWord_succ_append`,
  `Dynamics.MetricShiftSpace.eLipschitzConst_prepend`,
  `Dynamics.MetricShiftSpace.isIIFSOfContractions_prepend`,
  `Dynamics.MetricShiftSpace.contractionFactor_prepend`,
  `Dynamics.MetricShiftSpace.attractor_prepend_eq_univBounded`:
  prefix decompositions and contracting IIFS structure of right shifts on `MetricShiftSpace ι`.
- `Dynamics.contractingWith_toNNReal_eLipschitzConst`, `Dynamics.contractionFixedPoint`,
  `Dynamics.apply_contractionFixedPoint`,
  `Dynamics.existsUnique_fixedPoint_of_eLipschitzConst_lt_one`,
  `Dynamics.tendsto_iterate_contractionFixedPoint`,
  `Dynamics.contractionFixedPoint_mem_of_isClosed_image_subset`: Banach fixed point under
  `Metric.eLipschitzConst f < 1` and closed forward-invariant set containment.
- `Dynamics.IsIIFSOfContractions.eLipschitzConst_wordMap_le`,
  `Dynamics.IsIIFSOfContractions.eLipschitzConst_wordMap_lt_one`,
  `Dynamics.IsIIFSOfContractions.wordFixedPoint`, `Dynamics.IsIIFSOfContractions.attractorCell`,
  `Dynamics.IsIIFSOfContractions.wordFixedPoint_mem_attractorCell`,
  `Dynamics.IsIIFSOfContractions.antitone_attractorCell_prefixWord`,
  `Dynamics.IsIIFSOfContractions.diam_attractorCell_prefixWord_le`,
  `Dynamics.IsIIFSOfContractions.tendsto_diam_attractorCell_prefixWord`: finite-word contractions,
  symbolic cells $A_u = f_u(A)$, word fixed points $e_u \in A_u$, and geometric cell shrinking.
- `Dynamics.IsIIFSOfContractions.codingMap`, `Dynamics.IsIIFSOfContractions.codingMapToAttractor`,
  `Dynamics.IsIIFSOfContractions.iInter_attractorCell_eq_singleton`,
  `Dynamics.IsIIFSOfContractions.tendsto_wordFixedPoint_prefixWord`,
  `Dynamics.IsIIFSOfContractions.tendsto_wordMap_prefixWord`,
  `Dynamics.IsIIFSOfContractions.codingMap_prepend`,
  `Dynamics.IsIIFSOfContractions.codingMap_prependWord`,
  `Dynamics.IsIIFSOfContractions.uniformContinuous_codingMap`,
  `Dynamics.IsIIFSOfContractions.closure_range_codingMap`,
  `Dynamics.IsIIFSOfContractions.denseRange_codingMapToAttractor`,
  `Dynamics.IsIIFSOfContractions.closure_attractorCell_eq_closure_range_prependWord`,
  `Dynamics.IsIIFSOfContractions.closure_prefixWordFixedPoints_eq_attractor`,
  `Dynamics.IsIIFSOfContractions.closure_wordFixedPoints_eq_attractor`,
  `Dynamics.IsIIFSOfContractions.surjective_codingMapToAttractor_iff`,
  `Dynamics.IsIIFSOfContractions.attractorCell_eq_image_prependWord_of_surjective`,
  `Dynamics.IsIIFSOfContractions.surjective_codingMapToAttractor_of_finite`: Miculescu--Mihail
  symbolic coding API and surjectivity equivalence.
- `Dynamics.le_codingMap_geometricContractionIIFS`,
  `Dynamics.zero_notMem_range_codingMap_geometricContractionIIFS`,
  `Dynamics.not_surjective_codingMapToAttractor_geometricContractionIIFS`,
  `Dynamics.range_codingMap_geometricContractionIIFS`: non-surjective coding witness on
  $\mathbb{R}$.

## Source correspondence

- `sec:iifs-symbolic-coding`: module overview (`InfiniteCoding.tex`).
- `def:iifs-cells-and-word-fixed-points`: `Dynamics.contractionFixedPoint`,
  `Dynamics.IsIIFSOfContractions.attractorCell`, `Dynamics.IsIIFSOfContractions.wordFixedPoint`.
- `prop:shift-prepend-iifs-and-word-contractions`:
  `Dynamics.MetricShiftSpace.eLipschitzConst_prepend_le`,
  `Dynamics.MetricShiftSpace.eLipschitzConst_prepend`,
  `Dynamics.MetricShiftSpace.isBoundedFamily_prepend`,
  `Dynamics.MetricShiftSpace.isIIFSOfContractions_prepend`,
  `Dynamics.MetricShiftSpace.contractionFactor_prepend_le`,
  `Dynamics.MetricShiftSpace.contractionFactor_prepend`,
  `Dynamics.MetricShiftSpace.attractor_prepend_eq_univBounded`,
  `Dynamics.MetricShiftSpace.coe_attractor_prepend`,
  `Dynamics.contractingWith_toNNReal_eLipschitzConst`,
  `Dynamics.apply_contractionFixedPoint`,
  `Dynamics.existsUnique_fixedPoint_of_eLipschitzConst_lt_one`,
  `Dynamics.contractionFixedPoint_mem_of_isClosed_image_subset`,
  `Dynamics.IsIIFSOfContractions.eLipschitzConst_wordMap_le`,
  `Dynamics.IsIIFSOfContractions.eLipschitzConst_wordMap_lt_one`,
  `Dynamics.IsIIFSOfContractions.wordFixedPoint_mem_attractorCell`,
  `Dynamics.IsIIFSOfContractions.attractorCell_prepend`.
- `thm:miculescu-mihail-coding`: `Dynamics.IsIIFSOfContractions.antitone_attractorCell_prefixWord`,
  `Dynamics.IsIIFSOfContractions.diam_closure_attractorCell`,
  `Dynamics.IsIIFSOfContractions.diam_attractorCell_prefixWord_le`,
  `Dynamics.IsIIFSOfContractions.tendsto_diam_attractorCell_prefixWord`,
  `Dynamics.IsIIFSOfContractions.codingMap`, `Dynamics.IsIIFSOfContractions.codingMapToAttractor`,
  `Dynamics.IsIIFSOfContractions.iInter_attractorCell_eq_singleton`,
  `Dynamics.IsIIFSOfContractions.iInter_closure_attractorCell_eq_singleton`,
  `Dynamics.IsIIFSOfContractions.tendsto_wordFixedPoint_prefixWord`,
  `Dynamics.IsIIFSOfContractions.tendsto_wordMap_prefixWord`,
  `Dynamics.IsIIFSOfContractions.closure_range_codingMap`,
  `Dynamics.IsIIFSOfContractions.closure_attractorCell_eq_closure_range_prependWord`,
  `Dynamics.IsIIFSOfContractions.closure_prefixWordFixedPoints_eq_attractor`,
  `Dynamics.IsIIFSOfContractions.closure_wordFixedPoints_eq_attractor`,
  `Dynamics.IsIIFSOfContractions.uniformContinuous_codingMap`,
  `Dynamics.IsIIFSOfContractions.continuous_codingMapToAttractor`,
  `Dynamics.IsIIFSOfContractions.denseRange_codingMapToAttractor`,
  `Dynamics.IsIIFSOfContractions.surjective_codingMapToAttractor_iff`,
  `Dynamics.IsIIFSOfContractions.attractorCell_eq_image_prependWord_of_surjective`,
  `Dynamics.IsIIFSOfContractions.surjective_codingMapToAttractor_of_finite`,
  `Dynamics.IsIIFSOfContractions.codingMap_prepend`,
  `Dynamics.IsIIFSOfContractions.codingMap_prependWord`,
  `Dynamics.IsIIFSOfContractions.codingMap_wordFixedPoint_prepend`.
- `ex:iifs-coding-non-surjective`: `Dynamics.le_codingMap_geometricContractionIIFS`,
  `Dynamics.zero_notMem_range_codingMap_geometricContractionIIFS`,
  `Dynamics.not_surjective_codingMapToAttractor_geometricContractionIIFS`,
  `Dynamics.range_codingMap_geometricContractionIIFS`,
  `Dynamics.closure_range_codingMap_geometricContractionIIFS`.
-/

@[expose] public section

open Bornology ENNReal Filter Metric Set TopologicalSpace
open scoped NNReal Topology

namespace Dynamics

/-! ### Part 1: Right-Shift Prefix Decompositions and IIFS Structure on `MetricShiftSpace` -/

namespace MetricShiftSpace

section PrefixAndPrependIIFS

variable {ι : Type*}

/-- Prefix decomposition $[\omega]_{m + k} = [\omega]_m [\sigma^m \omega]_k$ on
`MetricShiftSpace ι`. -/
theorem prefixWord_add (ω : MetricShiftSpace ι) (m k : ℕ) :
    ω.prefixWord (m + k) = ω.prefixWord m ++ (shift^[m] ω).prefixWord k := by
  induction m generalizing ω with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, prefixWord_succ, prefixWord_succ, List.cons_append, ih (shift ω),
      Function.iterate_succ_apply]

/-- One-step right-end prefix decomposition $[\omega]_{m + 1} = [\omega]_m \omega_m$. -/
theorem prefixWord_succ_append (ω : MetricShiftSpace ι) (m : ℕ) :
    ω.prefixWord (m + 1) = ω.prefixWord m ++ [ω m] := by
  rw [prefixWord_def, prefixWord_def]; exact seqRestrict_succ_append ω m

lemma prefixWord_succ_ne_nil (ω : MetricShiftSpace ι) (m : ℕ) : ω.prefixWord (m + 1) ≠ [] := by
  simp

/-- Every right-shift branch map `MetricShiftSpace.prepend i` has extended Lipschitz constant at
most `ENNReal.ofReal (1 / 3)`. -/
theorem eLipschitzConst_prepend_le (i : ι) :
    Metric.eLipschitzConst (prepend i) ≤ ENNReal.ofReal (1 / 3) := by
  have hcoe : (((1 / 3 : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal (1 / 3) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  exact hcoe ▸ (lipschitzWith_prepend i).eLipschitzConst_le

/-- Over `[Nontrivial ι]`, `Metric.eLipschitzConst (prepend i) = ENNReal.ofReal (1 / 3)`. -/
theorem eLipschitzConst_prepend [Nontrivial ι] (i : ι) :
    Metric.eLipschitzConst (prepend (ι := ι) i) = ENNReal.ofReal (1 / 3) :=
  Metric.eLipschitzConst_eq_ofReal_of_dist_eq (by norm_num) (dist_prepend i)

/-- The right-shift branch family `MetricShiftSpace.prepend` is a bounded family for every `ι`. -/
theorem isBoundedFamily_prepend (ι : Type*) : Metric.IsBoundedFamily (prepend (ι := ι)) :=
  Metric.isBoundedFamily_iff.mpr fun _ _ ↦ BoundedSpace.bounded_univ.subset (subset_univ _)

/-- The symbolic right-shift system `(MetricShiftSpace ι, MetricShiftSpace.prepend)` is an IIFS
of contractions for every alphabet `ι`. -/
theorem isIIFSOfContractions_prepend (ι : Type*) : IsIIFSOfContractions (prepend (ι := ι)) :=
  isIIFSOfContractions_iff.mpr ⟨isBoundedFamily_prepend ι,
    (iSup_le eLipschitzConst_prepend_le).trans_lt (ENNReal.ofReal_lt_one.mpr (by norm_num))⟩

/-- The contraction factor of `MetricShiftSpace.prepend` on `MetricShiftSpace ι` is at most
`1 / 3`. -/
theorem contractionFactor_prepend_le (ι : Type*) :
    contractionFactor (prepend (ι := ι)) ≤ 1 / 3 := by
  rw [contractionFactor_def, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le eLipschitzConst_prepend_le)

/-- Over `[Nontrivial ι]`, `contractionFactor prepend = 1 / 3`. -/
theorem contractionFactor_prepend [Nontrivial ι] :
    contractionFactor (prepend (ι := ι)) = 1 / 3 := by
  have _ : Nonempty ι := inferInstance
  rw [contractionFactor_def]; simp_rw [eLipschitzConst_prepend]
  rw [iSup_const, ENNReal.toReal_ofReal (by norm_num)]

/-- For `[Nonempty ι]`, the unique attractor of `MetricShiftSpace.prepend` in
`TopologicalSpace.NonemptyBoundedCloseds (MetricShiftSpace ι)` is
`NonemptyBoundedCloseds.univBounded`. -/
@[simp, grind =] theorem attractor_prepend_eq_univBounded [Nonempty ι] :
    (isIIFSOfContractions_prepend ι).attractor = NonemptyBoundedCloseds.univBounded := by
  symm; refine (isIIFSOfContractions_prepend ι).eq_attractor_of_setClosedHutchinsonOp_eq ?_
  rw [setClosedHutchinsonOp_apply, NonemptyBoundedCloseds.coe_univBounded]
  simp_rw [image_univ]; rw [iUnion_range_prepend, closure_univ]

/-- Set-level carrier of the attractor of `MetricShiftSpace.prepend`: `Set.univ`. -/
theorem coe_attractor_prepend [Nonempty ι] :
    ((isIIFSOfContractions_prepend ι).attractor : Set (MetricShiftSpace ι)) = Set.univ := by
  rw [attractor_prepend_eq_univBounded, NonemptyBoundedCloseds.coe_univBounded]

end PrefixAndPrependIIFS

end MetricShiftSpace

/-! ### Part 2: Contraction Fixed Points under `Metric.eLipschitzConst < 1` -/

section ContractionFixedPoint

/-- Any self-map `f : X → X` on a metric space satisfying `Metric.eLipschitzConst f < 1` is
strictly contracting with factor `(Metric.eLipschitzConst f).toNNReal`. -/
theorem contractingWith_toNNReal_eLipschitzConst {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Metric.eLipschitzConst f < 1) :
    ContractingWith (Metric.eLipschitzConst f).toNNReal f := by
  have hfin : Metric.eLipschitzConst f < ⊤ := hf.trans ENNReal.one_lt_top
  exact ⟨ENNReal.coe_lt_one_iff.mp (by simpa only [ENNReal.coe_toNNReal hfin.ne] using hf),
    Metric.eLipschitzConst_le_coe_iff.mp (ENNReal.coe_toNNReal hfin.ne).ge⟩

section CompleteNonempty

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]

/-- The unique Banach fixed point $e_f \in X$ of a contraction `f : X → X`
(`Metric.eLipschitzConst f < 1`) on a nonempty complete metric space `X`. -/
noncomputable def contractionFixedPoint (f : X → X) (hf : Metric.eLipschitzConst f < 1) : X :=
  ContractingWith.fixedPoint f (contractingWith_toNNReal_eLipschitzConst hf)

lemma contractionFixedPoint_def (f : X → X) (hf : Metric.eLipschitzConst f < 1) :
    contractionFixedPoint f hf =
      ContractingWith.fixedPoint f (contractingWith_toNNReal_eLipschitzConst hf) := rfl

/-- `Dynamics.contractionFixedPoint f hf` is a fixed point of `f`. -/
theorem isFixedPt_contractionFixedPoint {f : X → X} (hf : Metric.eLipschitzConst f < 1) :
    Function.IsFixedPt f (contractionFixedPoint f hf) :=
  ContractingWith.fixedPoint_isFixedPt (contractingWith_toNNReal_eLipschitzConst hf)

/-- Fixed-point equation `f (contractionFixedPoint f hf) = contractionFixedPoint f hf`. -/
theorem apply_contractionFixedPoint {f : X → X} (hf : Metric.eLipschitzConst f < 1) :
    f (contractionFixedPoint f hf) = contractionFixedPoint f hf :=
  isFixedPt_contractionFixedPoint hf

/-- Any point `x : X` fixed by `f` coincides with `Dynamics.contractionFixedPoint f hf`. -/
theorem eq_contractionFixedPoint_of_map_eq {f : X → X} (hf : Metric.eLipschitzConst f < 1)
    {x : X} (hx : f x = x) : x = contractionFixedPoint f hf :=
  ContractingWith.fixedPoint_unique (contractingWith_toNNReal_eLipschitzConst hf) hx

/-- Existence and uniqueness of the fixed point of `f : X → X` when
`Metric.eLipschitzConst f < 1`. -/
theorem existsUnique_fixedPoint_of_eLipschitzConst_lt_one {f : X → X}
    (hf : Metric.eLipschitzConst f < 1) : ∃! x : X, f x = x :=
  ⟨contractionFixedPoint f hf, apply_contractionFixedPoint hf,
    fun _ hx ↦ eq_contractionFixedPoint_of_map_eq hf hx⟩

/-- For every `x₀ : X`, the iterates `f^[n] x₀` converge to `contractionFixedPoint f hf`. -/
theorem tendsto_iterate_contractionFixedPoint {f : X → X} (hf : Metric.eLipschitzConst f < 1)
    (x₀ : X) : Tendsto (fun n : ℕ ↦ f^[n] x₀) atTop (𝓝 (contractionFixedPoint f hf)) :=
  ContractingWith.tendsto_iterate_fixedPoint (contractingWith_toNNReal_eLipschitzConst hf) x₀

/-- If `s ⊆ X` is nonempty, closed, and forward-invariant under `f`, then
`contractionFixedPoint f hf ∈ s`. -/
theorem contractionFixedPoint_mem_of_isClosed_mapsTo {f : X → X} (hf : Metric.eLipschitzConst f < 1)
    {s : Set X} (hs : IsClosed s) (hne : s.Nonempty) (hmaps : MapsTo f s s) :
    contractionFixedPoint f hf ∈ s := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hiter : ∀ n : ℕ, f^[n] x₀ ∈ s := fun n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps ih
  exact hs.mem_of_tendsto (tendsto_iterate_contractionFixedPoint hf x₀) (Eventually.of_forall hiter)

/-- Image-inclusion variant: if `s ⊆ X` is nonempty, closed, and satisfies `f '' s ⊆ s`, then
`contractionFixedPoint f hf ∈ s`. -/
theorem contractionFixedPoint_mem_of_isClosed_image_subset {f : X → X}
    (hf : Metric.eLipschitzConst f < 1) {s : Set X} (hs : IsClosed s) (hne : s.Nonempty)
    (hsub : f '' s ⊆ s) : contractionFixedPoint f hf ∈ s :=
  contractionFixedPoint_mem_of_isClosed_mapsTo hf hs hne (mapsTo_iff_image_subset.mpr hsub)

end CompleteNonempty

end ContractionFixedPoint

/-! ### Part 3: Finite-Word Contractions, Symbolic Cells, and Word Fixed Points -/

namespace IsIIFSOfContractions

section WordContractions

variable {ι X : Type*} [MetricSpace X]

private lemma coe_contractionFactor_nnreal {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    ENNReal.ofNNReal ⟨contractionFactor w, contractionFactor_nonneg w⟩ =
      ⨆ i : ι, Metric.eLipschitzConst (w i) := by
  have hne : (⨆ i : ι, Metric.eLipschitzConst (w i)) ≠ ⊤ :=
    (hw.iSup_eLipschitzConst_lt_one.trans ENNReal.one_lt_top).ne
  exact (ENNReal.ofReal_eq_coe_nnreal (contractionFactor_nonneg w)).symm.trans
    (by rw [contractionFactor_def, ENNReal.ofReal_toReal hne])

/-- For an IIFS of contractions `w` and any `u : Word ι`, `wordMap w u` is Lipschitz with constant
`contractionFactor w ^ u.length`. -/
theorem lipschitzWith_wordMap_contractionFactor {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (u : Word ι) :
    LipschitzWith ((⟨contractionFactor w, contractionFactor_nonneg w⟩ : ℝ≥0) ^ u.length)
      (wordMap w u) :=
  lipschitzWith_wordMap (fun i ↦ (lipschitzWith_contractionFactor hw i :
    LipschitzWith (⟨contractionFactor w, contractionFactor_nonneg w⟩ : ℝ≥0) (w i))) u

/-- Extended Lipschitz bound
$\mathrm{Lip}_{\mathrm{e}}(f_u) \le (\sup_{i \in \iota} \mathrm{Lip}_{\mathrm{e}}(f_i))^{|u|}$. -/
theorem eLipschitzConst_wordMap_le {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι) :
    Metric.eLipschitzConst (wordMap w u) ≤
      (⨆ i : ι, Metric.eLipschitzConst (w i)) ^ u.length := by
  let K : ℝ≥0 := ⟨contractionFactor w, contractionFactor_nonneg w⟩
  have hlip : LipschitzWith (K ^ u.length) (wordMap w u) :=
    hw.lipschitzWith_wordMap_contractionFactor u
  refine hlip.eLipschitzConst_le.trans_eq ?_
  rw [ENNReal.coe_pow]; exact congrArg (· ^ u.length) (coe_contractionFactor_nnreal hw)

/-- For `u ≠ []`, `wordMap w u` is strictly contracting with factor
`contractionFactor w ^ u.length < 1`. -/
theorem contractingWith_wordMap {w : ι → X → X} (hw : IsIIFSOfContractions w) {u : Word ι}
    (hu : u ≠ []) :
    ContractingWith ((⟨contractionFactor w, contractionFactor_nonneg w⟩ : ℝ≥0) ^ u.length)
      (wordMap w u) := by
  let K : ℝ≥0 := ⟨contractionFactor w, contractionFactor_nonneg w⟩
  have hlt : K < 1 := by exact_mod_cast contractionFactor_lt_one hw
  exact ⟨pow_lt_one₀ zero_le hlt (List.length_pos_iff.mpr hu).ne',
    hw.lipschitzWith_wordMap_contractionFactor u⟩

/-- For `u ≠ []`, `Metric.eLipschitzConst (wordMap w u) < 1`. -/
theorem eLipschitzConst_wordMap_lt_one {w : ι → X → X} (hw : IsIIFSOfContractions w)
    {u : Word ι} (hu : u ≠ []) : Metric.eLipschitzConst (wordMap w u) < 1 :=
  Metric.eLipschitzConst_lt_one_iff_exists_contractingWith.mpr ⟨_, hw.contractingWith_wordMap hu⟩

end WordContractions

section WordFixedPoints

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]

/-- The unique fixed point $e_u \in X$ of `wordMap w u` ($u \ne \emptyset$). -/
noncomputable def wordFixedPoint {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι)
    (hu : u ≠ []) : X :=
  contractionFixedPoint (wordMap w u) (hw.eLipschitzConst_wordMap_lt_one hu)

lemma wordFixedPoint_def {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι)
    (hu : u ≠ []) :
    hw.wordFixedPoint u hu =
      contractionFixedPoint (wordMap w u) (hw.eLipschitzConst_wordMap_lt_one hu) :=
  rfl

@[simp, grind =] theorem wordMap_wordFixedPoint {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (u : Word ι) (hu : u ≠ []) : wordMap w u (hw.wordFixedPoint u hu) = hw.wordFixedPoint u hu :=
  apply_contractionFixedPoint (hw.eLipschitzConst_wordMap_lt_one hu)

/-- Any point `x : X` fixed by `wordMap w u` ($u \ne \emptyset$) equals `hw.wordFixedPoint u hu`. -/
theorem eq_wordFixedPoint_of_wordMap_eq {w : ι → X → X} (hw : IsIIFSOfContractions w) {u : Word ι}
    (hu : u ≠ []) {x : X} (hx : wordMap w u x = x) : x = hw.wordFixedPoint u hu :=
  eq_contractionFixedPoint_of_map_eq (hw.eLipschitzConst_wordMap_lt_one hu) hx

/-- Existence and uniqueness of the fixed point of `wordMap w u` for `u ≠ []`. -/
theorem existsUnique_fixedPoint_wordMap {w : ι → X → X} (hw : IsIIFSOfContractions w) {u : Word ι}
    (hu : u ≠ []) : ∃! x : X, wordMap w u x = x :=
  existsUnique_fixedPoint_of_eLipschitzConst_lt_one (hw.eLipschitzConst_wordMap_lt_one hu)

/-- Iterates `(wordMap w u)^[n] x₀` converge to `hw.wordFixedPoint u hu` for every `x₀ : X`. -/
theorem tendsto_iterate_wordMap_wordFixedPoint {w : ι → X → X} (hw : IsIIFSOfContractions w)
    {u : Word ι} (hu : u ≠ []) (x₀ : X) :
    Tendsto (fun n : ℕ ↦ (wordMap w u)^[n] x₀) atTop (𝓝 (hw.wordFixedPoint u hu)) :=
  tendsto_iterate_contractionFixedPoint (hw.eLipschitzConst_wordMap_lt_one hu) x₀

end WordFixedPoints

section AttractorCells

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty ι]

/-- Symbolic cell $A_u := f_u(A(\mathcal{S}))$ associated with a finite word `u : Word ι`. -/
noncomputable def attractorCell {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι) :
    Set X := wordMap w u '' (hw.attractor : Set X)

lemma attractorCell_def {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι) :
    hw.attractorCell u = wordMap w u '' (hw.attractor : Set X) := rfl

lemma attractorCell_eq_ifsCell {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι) :
    hw.attractorCell u = ifsCell w (hw.attractor : Set X) u := by
  rw [attractorCell_def, ifsCell_def]

@[simp, grind =] lemma attractorCell_nil {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    hw.attractorCell [] = (hw.attractor : Set X) := by rw [attractorCell_eq_ifsCell, ifsCell_nil]

@[simp, grind =] lemma attractorCell_cons {w : ι → X → X} (hw : IsIIFSOfContractions w) (i : ι)
    (u : Word ι) : hw.attractorCell (i :: u) = w i '' hw.attractorCell u := by
  rw [attractorCell_eq_ifsCell, attractorCell_eq_ifsCell, ifsCell_cons]

@[grind =] lemma attractorCell_singleton {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (i : ι) : hw.attractorCell [i] = w i '' (hw.attractor : Set X) := by
  rw [attractorCell_eq_ifsCell, ifsCell_singleton]

lemma attractorCell_append {w : ι → X → X} (hw : IsIIFSOfContractions w) (u v : Word ι) :
    hw.attractorCell (u ++ v) = wordMap w u '' hw.attractorCell v := by
  rw [attractorCell_eq_ifsCell, attractorCell_eq_ifsCell, ifsCell_append]

/-- Every symbolic cell `hw.attractorCell u` is nonempty. -/
theorem nonempty_attractorCell {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι) :
    (hw.attractorCell u).Nonempty := hw.attractor.nonempty.image (wordMap w u)

/-- Every symbolic cell `hw.attractorCell u` is bounded in `X`. -/
theorem isBounded_attractorCell {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι) :
    IsBounded (hw.attractorCell u) :=
  (hw.lipschitzWith_wordMap_contractionFactor u).isBounded_image hw.attractor.isBounded

/-- Every symbolic cell `hw.attractorCell u` is contained in `(hw.attractor : Set X)`. -/
theorem attractorCell_subset_attractor {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (u : Word ι) : hw.attractorCell u ⊆ (hw.attractor : Set X) := by
  rw [attractorCell_eq_ifsCell]; exact ifsCell_subset_of_mapsTo hw.image_attractor_subset u

lemma wordMap_mem_attractorCell {w : ι → X → X} (hw : IsIIFSOfContractions w) {a : X}
    (ha : a ∈ hw.attractor) (u : Word ι) : wordMap w u a ∈ hw.attractorCell u :=
  mem_image_of_mem (wordMap w u) ha

lemma wordMap_mem_attractor {w : ι → X → X} (hw : IsIIFSOfContractions w) {a : X}
    (ha : a ∈ hw.attractor) (u : Word ι) : wordMap w u a ∈ hw.attractor :=
  hw.attractorCell_subset_attractor u (hw.wordMap_mem_attractorCell ha u)

/-- For every nonempty word `u ≠ []`, `hw.wordFixedPoint u hu ∈ hw.attractor`. -/
theorem wordFixedPoint_mem_attractor {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι)
    (hu : u ≠ []) : hw.wordFixedPoint u hu ∈ hw.attractor :=
  contractionFixedPoint_mem_of_isClosed_image_subset (hw.eLipschitzConst_wordMap_lt_one hu)
    hw.attractor.isClosed hw.attractor.nonempty (hw.attractorCell_subset_attractor u)

/-- For every nonempty word `u ≠ []`, `hw.wordFixedPoint u hu ∈ hw.attractorCell u`. -/
theorem wordFixedPoint_mem_attractorCell {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι)
    (hu : u ≠ []) : hw.wordFixedPoint u hu ∈ hw.attractorCell u := by
  rw [← hw.wordMap_wordFixedPoint u hu]
  exact hw.wordMap_mem_attractorCell (hw.wordFixedPoint_mem_attractor u hu) u

/-- On `MetricShiftSpace ι`, the symbolic cell associated with `u : Word ι` under
`MetricShiftSpace.prepend`
coincides with `MetricShiftSpace.cylinder u`. -/
@[simp, grind =] theorem attractorCell_prepend (u : Word ι) :
    (MetricShiftSpace.isIIFSOfContractions_prepend ι).attractorCell u =
      MetricShiftSpace.cylinder u := by
  rw [attractorCell_def, MetricShiftSpace.coe_attractor_prepend,
    ← MetricShiftSpace.prependWord_eq_wordMap,
    image_univ, MetricShiftSpace.cylinder_def]

/-- For every `ω : MetricShiftSpace ι`, the prefix cells `m ↦ hw.attractorCell [ω]_m` are
antitone. -/
theorem antitone_attractorCell_prefixWord {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) : Antitone (fun m : ℕ ↦ hw.attractorCell (ω.prefixWord m)) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rw [MetricShiftSpace.prefixWord_succ_append, hw.attractorCell_append, hw.attractorCell_singleton]
  exact image_mono (hw.image_attractor_subset (ω m))

/-- Stepwise prefix cell inclusion $A_{[\omega]_{m+1}} \subseteq A_{[\omega]_m}$. -/
theorem attractorCell_prefixWord_succ_subset {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) (m : ℕ) :
    hw.attractorCell (ω.prefixWord (m + 1)) ⊆ hw.attractorCell (ω.prefixWord m) :=
  hw.antitone_attractorCell_prefixWord ω (Nat.le_succ m)

/-- Real diameter invariance $\mathrm{diam}(\overline{A_u}) = \mathrm{diam}(A_u)$. -/
theorem diam_closure_attractorCell {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι) :
    Metric.diam (_root_.closure (hw.attractorCell u)) = Metric.diam (hw.attractorCell u) :=
  Metric.diam_closure (hw.attractorCell u)

/-- Quantitative cell diameter bound $\mathrm{diam}(A_u) \le c^{|u|} \mathrm{diam}(A)$. -/
theorem diam_attractorCell_le {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι) :
    Metric.diam (hw.attractorCell u) ≤
      contractionFactor w ^ u.length * Metric.diam (hw.attractor : Set X) := by
  let K : ℝ≥0 := ⟨contractionFactor w, contractionFactor_nonneg w⟩
  have hlip : LipschitzWith (K ^ u.length) (wordMap w u) :=
    hw.lipschitzWith_wordMap_contractionFactor u
  have h := hlip.diam_image_le (hw.attractor : Set X) hw.attractor.isBounded
  rw [attractorCell_def]; exact h.trans_eq (by rw [NNReal.coe_pow]; rfl)

/-- Quantitative prefix-cell diameter bound
$\mathrm{diam}(A_{[\omega]_m}) \le c^m \mathrm{diam}(A)$. -/
theorem diam_attractorCell_prefixWord_le {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) (m : ℕ) :
    Metric.diam (hw.attractorCell (ω.prefixWord m)) ≤
      contractionFactor w ^ m * Metric.diam (hw.attractor : Set X) := by
  simpa only [MetricShiftSpace.length_prefixWord] using hw.diam_attractorCell_le (ω.prefixWord m)

private lemma tendsto_contractionFactor_pow_mul_diam {w : ι → X → X}
    (hw : IsIIFSOfContractions w) :
    Tendsto (fun m : ℕ ↦ contractionFactor w ^ m * Metric.diam (hw.attractor : Set X))
      atTop (𝓝 0) := by
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (contractionFactor_nonneg w)
      (contractionFactor_lt_one hw)).mul_const (Metric.diam (hw.attractor : Set X))

/-- The diameters $\mathrm{diam}(A_{[\omega]_m})$ converge to `0` as `m → ∞`. -/
theorem tendsto_diam_attractorCell_prefixWord {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) :
    Tendsto (fun m : ℕ ↦ Metric.diam (hw.attractorCell (ω.prefixWord m))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_contractionFactor_pow_mul_diam hw) (fun _ ↦ Metric.diam_nonneg)
    (hw.diam_attractorCell_prefixWord_le ω)

/-- The diameters $\mathrm{diam}(\overline{A_{[\omega]_m}})$ converge to `0` as `m → ∞`. -/
theorem tendsto_diam_closure_attractorCell_prefixWord {w : ι → X → X}
    (hw : IsIIFSOfContractions w) (ω : MetricShiftSpace ι) :
    Tendsto (fun m : ℕ ↦ Metric.diam (_root_.closure (hw.attractorCell (ω.prefixWord m))))
      atTop (𝓝 0) := by
  simp_rw [hw.diam_closure_attractorCell]; exact hw.tendsto_diam_attractorCell_prefixWord ω

end AttractorCells

/-! ### Part 4: The Miculescu--Mihail Symbolic Coding Theorem -/

section SymbolicCoding

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty ι]

private lemma cauchySeq_wordMap_prefixWord {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) {a : X} (ha : a ∈ hw.attractor) :
    CauchySeq (fun m : ℕ ↦ wordMap w (ω.prefixWord m) a) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (tendsto_contractionFactor_pow_mul_diam hw)) ε hε)
  refine ⟨N, fun p hp q hq ↦ ?_⟩
  have hp_mem := hw.antitone_attractorCell_prefixWord ω hp (hw.wordMap_mem_attractorCell ha _)
  have hq_mem := hw.antitone_attractorCell_prefixWord ω hq (hw.wordMap_mem_attractorCell ha _)
  have hbound : contractionFactor w ^ N * Metric.diam (hw.attractor : Set X) < ε := by
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg (contractionFactor_nonneg w) N) Metric.diam_nonneg)]
      using hN N le_rfl
  exact (Metric.dist_le_diam_of_mem (hw.isBounded_attractorCell _) hp_mem hq_mem).trans_lt
    ((hw.diam_attractorCell_prefixWord_le ω N).trans_lt hbound)

/-- Existence and uniqueness of the point in
$\bigcap_{m \in \mathbb{N}} \overline{A_{[\omega]_m}}$. -/
theorem existsUnique_mem_iInter_closure_attractorCell {w : ι → X → X}
    (hw : IsIIFSOfContractions w) (ω : MetricShiftSpace ι) :
    ∃! x : X, x ∈ ⋂ m : ℕ, _root_.closure (hw.attractorCell (ω.prefixWord m)) := by
  obtain ⟨x₀, hx₀⟩ := hw.attractor.nonempty
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_wordMap_prefixWord hw ω hx₀)
  have hy_mem : y ∈ ⋂ m : ℕ, _root_.closure (hw.attractorCell (ω.prefixWord m)) :=
    mem_iInter.mpr fun m₀ ↦ isClosed_closure.mem_of_tendsto hy (eventually_atTop.mpr ⟨m₀,
      fun _ hm ↦ subset_closure
        (hw.antitone_attractorCell_prefixWord ω hm (hw.wordMap_mem_attractorCell hx₀ _))⟩)
  refine ⟨y, hy_mem, fun z hz ↦ dist_le_zero.mp
    (ge_of_tendsto' (tendsto_contractionFactor_pow_mul_diam hw) fun m ↦ ?_)⟩
  exact (Metric.dist_le_diam_of_mem (hw.isBounded_attractorCell _).closure (mem_iInter.mp hz m)
    (mem_iInter.mp hy_mem m)).trans ((hw.diam_closure_attractorCell _).trans_le
      (hw.diam_attractorCell_prefixWord_le ω m))

/-- **Canonical symbolic coding map** $\pi : \Lambda(\iota) \to X$ of a contracting IIFS `hw`,
sending each $\omega \in \Lambda(\iota)$ to the unique point $a_\omega \in A$ in
$\bigcap_{m \in \mathbb{N}} \overline{A_{[\omega]_m}}$ (`= ⋂ m, A_{[\omega]_m}`). -/
noncomputable def codingMap {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) : X :=
  (hw.existsUnique_mem_iInter_closure_attractorCell ω).choose

lemma codingMap_def {w : ι → X → X} (hw : IsIIFSOfContractions w) (ω : MetricShiftSpace ι) :
    hw.codingMap ω = (hw.existsUnique_mem_iInter_closure_attractorCell ω).choose := rfl

/-- For every `ω : MetricShiftSpace ι` and `m : ℕ`,
`hw.codingMap ω ∈ closure (hw.attractorCell (ω.prefixWord m))`. -/
theorem codingMap_mem_closure_attractorCell {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) (m : ℕ) :
    hw.codingMap ω ∈ _root_.closure (hw.attractorCell (ω.prefixWord m)) :=
  mem_iInter.mp (hw.existsUnique_mem_iInter_closure_attractorCell ω).choose_spec.1 m

/-- Any point in `closure (hw.attractorCell (ω.prefixWord m))` for all `m : ℕ` equals
`hw.codingMap ω`. -/
theorem eq_codingMap_of_forall_mem_closure_attractorCell {w : ι → X → X}
    (hw : IsIIFSOfContractions w) {ω : MetricShiftSpace ι} {x : X}
    (hx : ∀ m : ℕ, x ∈ _root_.closure (hw.attractorCell (ω.prefixWord m))) :
    x = hw.codingMap ω :=
  (hw.existsUnique_mem_iInter_closure_attractorCell ω).choose_spec.2 x (mem_iInter.mpr hx)

/-- Closed prefix-cell intersection identity
$\bigcap_{m \in \mathbb{N}} \overline{A_{[\omega]_m}} = \{a_\omega\}$. -/
theorem iInter_closure_attractorCell_eq_singleton {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) :
    (⋂ m : ℕ, _root_.closure (hw.attractorCell (ω.prefixWord m))) = {hw.codingMap ω} := by
  ext x; simp only [mem_iInter, mem_singleton_iff]
  exact ⟨hw.eq_codingMap_of_forall_mem_closure_attractorCell,
    fun h ↦ h ▸ hw.codingMap_mem_closure_attractorCell ω⟩

/-- Every coded point `hw.codingMap ω` belongs to the attractor `hw.attractor`. -/
theorem codingMap_mem_attractor {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) :
    hw.codingMap ω ∈ hw.attractor := by
  have h0 := hw.codingMap_mem_closure_attractorCell ω 0
  rwa [MetricShiftSpace.prefixWord_zero, hw.attractorCell_nil,
    hw.attractor.isClosed.closure_eq] at h0

/-- The canonical coding map $\pi : \Lambda(\iota) \to A(\mathcal{S})$ corestricted to
`hw.attractor`. -/
noncomputable def codingMapToAttractor {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) : hw.attractor := ⟨hw.codingMap ω, hw.codingMap_mem_attractor ω⟩

lemma codingMapToAttractor_def {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) :
    hw.codingMapToAttractor ω = ⟨hw.codingMap ω, hw.codingMap_mem_attractor ω⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_codingMapToAttractor {w : ι → X → X}
    (hw : IsIIFSOfContractions w) (ω : MetricShiftSpace ι) :
    (hw.codingMapToAttractor ω : X) = hw.codingMap ω := rfl

@[simp] lemma injective_codingMapToAttractor_iff {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    Function.Injective hw.codingMapToAttractor ↔ Function.Injective hw.codingMap :=
  ⟨fun hinj _ _ h ↦ hinj (Subtype.ext h), fun hinj _ _ h ↦ hinj (congrArg Subtype.val h)⟩

lemma surjective_codingMapToAttractor_iff_range_eq {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    Function.Surjective hw.codingMapToAttractor ↔
      Set.range hw.codingMap = (hw.attractor : Set X) := by
  refine ⟨fun hsurj ↦ Subset.antisymm (range_subset_iff.mpr hw.codingMap_mem_attractor)
    fun x hx ↦ ?_, fun hrange ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨ω, hω⟩ := hsurj ⟨x, hx⟩; exact ⟨ω, congrArg Subtype.val hω⟩
  · have hx' : x ∈ (hw.attractor : Set X) := hx
    rw [← hrange] at hx'; obtain ⟨ω, hω⟩ := hx'; exact ⟨ω, Subtype.ext hω⟩

/-- Quantitative prefix orbit bound $d(f_{[\omega]_m}(a), a_\omega) \le c^m \mathrm{diam}(A)$ for
$a \in A$. -/
theorem dist_wordMap_prefixWord_codingMap_le {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) {a : X} (ha : a ∈ hw.attractor) (m : ℕ) :
    dist (wordMap w (ω.prefixWord m) a) (hw.codingMap ω) ≤
      contractionFactor w ^ m * Metric.diam (hw.attractor : Set X) :=
  (Metric.dist_le_diam_of_mem (hw.isBounded_attractorCell _).closure
    (subset_closure (hw.wordMap_mem_attractorCell ha _))
    (hw.codingMap_mem_closure_attractorCell ω m)).trans
    ((hw.diam_closure_attractorCell _).trans_le (hw.diam_attractorCell_prefixWord_le ω m))

/-- For every $a \in A$ and $\omega \in \Lambda(\iota)$, $f_{[\omega]_m}(a) \to a_\omega$. -/
theorem tendsto_wordMap_prefixWord {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) {a : X} (ha : a ∈ hw.attractor) :
    Tendsto (fun m : ℕ ↦ wordMap w (ω.prefixWord m) a) atTop (𝓝 (hw.codingMap ω)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_contractionFactor_pow_mul_diam hw) (fun _ ↦ dist_nonneg)
    (hw.dist_wordMap_prefixWord_codingMap_le ω ha)

/-- Pairwise distance convergence
$\lim_{m \to \infty} d(f_{[\alpha]_m}(x), f_{[\beta]_m}(y)) = d(\pi(\alpha), \pi(\beta))$ for
$x, y \in A$. -/
theorem tendsto_dist_wordMap_prefixWord {w : ι → X → X} (hw : IsIIFSOfContractions w)
    {α β : MetricShiftSpace ι} {x y : X} (hx : x ∈ hw.attractor) (hy : y ∈ hw.attractor) :
    Tendsto (fun m : ℕ ↦ dist (wordMap w (α.prefixWord m) x) (wordMap w (β.prefixWord m) y))
      atTop (𝓝 (dist (hw.codingMap α) (hw.codingMap β))) :=
  (hw.tendsto_wordMap_prefixWord α hx).dist (hw.tendsto_wordMap_prefixWord β hy)

/-- Semiconjugacy $\pi(F_i(\omega)) = f_i(\pi(\omega))$ intertwining `MetricShiftSpace.prepend` and
`w`. -/
@[simp, grind =] theorem codingMap_prepend {w : ι → X → X} (hw : IsIIFSOfContractions w) (i : ι)
    (ω : MetricShiftSpace ι) :
    hw.codingMap (MetricShiftSpace.prepend i ω) = w i (hw.codingMap ω) := by
  obtain ⟨x₀, hx₀⟩ := hw.attractor.nonempty
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr
    (hw.tendsto_wordMap_prefixWord (MetricShiftSpace.prepend i ω) hx₀)
  have h2 : Tendsto (fun m : ℕ ↦ wordMap w ((MetricShiftSpace.prepend i ω).prefixWord (m + 1)) x₀)
      atTop (𝓝 (w i (hw.codingMap ω))) := by
    simp_rw [MetricShiftSpace.prefixWord_prepend_succ, wordMap_cons, Function.comp_apply]
    exact (hw.continuous i).continuousAt.tendsto.comp (hw.tendsto_wordMap_prefixWord ω hx₀)
  exact tendsto_nhds_unique h1 h2

/-- Finite-word semiconjugacy $\pi(F_u(\omega)) = f_u(\pi(\omega))$ for every `u : Word ι`. -/
@[simp, grind =] theorem codingMap_prependWord {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (u : Word ι) (ω : MetricShiftSpace ι) :
    hw.codingMap (MetricShiftSpace.prependWord u ω) = wordMap w u (hw.codingMap ω) := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [MetricShiftSpace.prependWord_cons, hw.codingMap_prepend, ih, wordMap_cons]; rfl

/-- One-step shift decomposition $a_\omega = f_{\omega_0}(a_{\sigma \omega})$. -/
theorem codingMap_eq_branch_shift {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) :
    hw.codingMap ω = w (ω 0) (hw.codingMap (MetricShiftSpace.shift ω)) := by
  conv_lhs => rw [← MetricShiftSpace.prepend_zero_shift ω]
  exact hw.codingMap_prepend (ω 0) (MetricShiftSpace.shift ω)

/-- Multi-step shift decomposition $a_\omega = f_{[\omega]_m}(a_{\sigma^m \omega})$. -/
theorem codingMap_eq_wordMap_prefixWord_shift {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) (m : ℕ) :
    hw.codingMap ω = wordMap w (ω.prefixWord m) (hw.codingMap (MetricShiftSpace.shift^[m] ω)) := by
  conv_lhs => rw [← MetricShiftSpace.prependWord_prefixWord_shift ω m]
  exact hw.codingMap_prependWord (ω.prefixWord m) (MetricShiftSpace.shift^[m] ω)

/-- Under `hw.codingMap`, the periodic symbolic fixed point of `MetricShiftSpace.prependWord u`
($u \ne
[]$) maps to `hw.wordFixedPoint u hu`. -/
theorem codingMap_wordFixedPoint_prepend {w : ι → X → X} (hw : IsIIFSOfContractions w) (u : Word ι)
    (hu : u ≠ []) :
    hw.codingMap ((MetricShiftSpace.isIIFSOfContractions_prepend ι).wordFixedPoint u hu) =
      hw.wordFixedPoint u hu := by
  set η := (MetricShiftSpace.isIIFSOfContractions_prepend ι).wordFixedPoint u hu
  refine hw.eq_wordFixedPoint_of_wordMap_eq hu ?_
  rw [← hw.codingMap_prependWord u η, MetricShiftSpace.prependWord_eq_wordMap,
    wordMap_wordFixedPoint]

/-- Every coded point $a_\omega$ belongs to the unclosed symbolic cell $A_{[\omega]_m}$ for every
`m : ℕ` (without assuming $A_{[\omega]_m}$ is closed). -/
theorem codingMap_mem_attractorCell {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) (m : ℕ) : hw.codingMap ω ∈ hw.attractorCell (ω.prefixWord m) := by
  rw [hw.codingMap_eq_wordMap_prefixWord_shift ω m]
  exact hw.wordMap_mem_attractorCell (hw.codingMap_mem_attractor _) (ω.prefixWord m)

/-- Unclosed prefix-cell intersection identity
$\bigcap_{m \in \mathbb{N}} A_{[\omega]_m} = \{a_\omega\}$. -/
theorem iInter_attractorCell_eq_singleton {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) : (⋂ m : ℕ, hw.attractorCell (ω.prefixWord m)) = {hw.codingMap ω} :=
  Subset.antisymm ((iInter_mono fun _ ↦ subset_closure).trans_eq
    (hw.iInter_closure_attractorCell_eq_singleton ω))
    (singleton_subset_iff.mpr (mem_iInter.mpr (hw.codingMap_mem_attractorCell ω)))

/-- Any point in `hw.attractorCell (ω.prefixWord m)` for all `m : ℕ` equals `hw.codingMap ω`. -/
theorem eq_codingMap_of_forall_mem_attractorCell {w : ι → X → X} (hw : IsIIFSOfContractions w)
    {ω : MetricShiftSpace ι} {x : X} (hx : ∀ m : ℕ, x ∈ hw.attractorCell (ω.prefixWord m)) :
    x = hw.codingMap ω :=
  hw.eq_codingMap_of_forall_mem_closure_attractorCell fun m ↦ subset_closure (hx m)

/-- Existence and uniqueness of the point in $\bigcap_{m \in \mathbb{N}} A_{[\omega]_m}$. -/
theorem existsUnique_mem_iInter_attractorCell {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) : ∃! x : X, x ∈ ⋂ m : ℕ, hw.attractorCell (ω.prefixWord m) :=
  ⟨hw.codingMap ω, mem_iInter.mpr (hw.codingMap_mem_attractorCell ω),
    fun _ hx ↦ hw.eq_codingMap_of_forall_mem_attractorCell (mem_iInter.mp hx)⟩

/-- Quantitative error bound $d(e_{[\omega]_{m+1}}, a_\omega) \le c^{m+1} \mathrm{diam}(A)$. -/
theorem dist_wordFixedPoint_prefixWord_codingMap_le {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) (m : ℕ) :
    dist (hw.wordFixedPoint (ω.prefixWord (m + 1)) (MetricShiftSpace.prefixWord_succ_ne_nil ω m))
        (hw.codingMap ω) ≤
      contractionFactor w ^ (m + 1) * Metric.diam (hw.attractor : Set X) :=
  (Metric.dist_le_diam_of_mem (hw.isBounded_attractorCell _)
    (hw.wordFixedPoint_mem_attractorCell _ _) (hw.codingMap_mem_attractorCell ω (m + 1))).trans
    (hw.diam_attractorCell_prefixWord_le ω (m + 1))

/-- For every $\omega \in \Lambda(\iota)$, $e_{[\omega]_{m+1}} \to a_\omega$ as $m \to \infty$. -/
theorem tendsto_wordFixedPoint_prefixWord {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) :
    Tendsto (fun m : ℕ ↦
        hw.wordFixedPoint (ω.prefixWord (m + 1)) (MetricShiftSpace.prefixWord_succ_ne_nil ω m))
      atTop (𝓝 (hw.codingMap ω)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hpow := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_contractionFactor_pow_mul_diam hw)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ ↦ dist_nonneg)
    (hw.dist_wordFixedPoint_prefixWord_codingMap_le ω)

/-- Distance convergence $\lim_{m \to \infty} d(e_{[\omega]_{m+1}}, a_\omega) = 0$. -/
theorem tendsto_dist_wordFixedPoint_prefixWord {w : ι → X → X} (hw : IsIIFSOfContractions w)
    (ω : MetricShiftSpace ι) :
    Tendsto (fun m : ℕ ↦
        dist (hw.wordFixedPoint (ω.prefixWord (m + 1))
          (MetricShiftSpace.prefixWord_succ_ne_nil ω m))
          (hw.codingMap ω))
      atTop (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero.mp (hw.tendsto_wordFixedPoint_prefixWord ω)

/-- Modulus of continuity bound: if $d_\Lambda(\alpha, \beta) < 1 / 3^m$, then
$d(\pi(\alpha), \pi(\beta)) \le c^m \mathrm{diam}(A)$. -/
theorem dist_codingMap_le_of_dist_lt {w : ι → X → X} (hw : IsIIFSOfContractions w)
    {α β : MetricShiftSpace ι} {m : ℕ} (h : dist α β < 1 / (3 : ℝ) ^ m) :
    dist (hw.codingMap α) (hw.codingMap β) ≤
      contractionFactor w ^ m * Metric.diam (hw.attractor : Set X) := by
  have hpref : α.prefixWord m = β.prefixWord m :=
    MetricShiftSpace.prefixWord_eq_iff.mpr fun _ hk ↦
      MetricShiftSpace.eq_of_dist_lt_one_div_pow_three h hk
  have hβ : hw.codingMap β ∈ hw.attractorCell (α.prefixWord m) :=
    hpref ▸ hw.codingMap_mem_attractorCell β m
  exact (Metric.dist_le_diam_of_mem (hw.isBounded_attractorCell _)
    (hw.codingMap_mem_attractorCell α m) hβ).trans (hw.diam_attractorCell_prefixWord_le α m)

/-- The canonical coding map `hw.codingMap : MetricShiftSpace ι → X` is uniformly continuous. -/
theorem uniformContinuous_codingMap {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    UniformContinuous hw.codingMap := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨m, hm⟩ := ((Metric.tendsto_nhds.mp (tendsto_contractionFactor_pow_mul_diam hw)) ε
    hε).exists
  have hbound : contractionFactor w ^ m * Metric.diam (hw.attractor : Set X) < ε := by
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg (contractionFactor_nonneg w) m) Metric.diam_nonneg)]
      using hm
  exact ⟨1 / (3 : ℝ) ^ m, by positivity,
    fun {_ _} h ↦ (hw.dist_codingMap_le_of_dist_lt h).trans_lt hbound⟩

/-- The canonical coding map `hw.codingMap : MetricShiftSpace ι → X` is continuous. -/
theorem continuous_codingMap {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    Continuous hw.codingMap := hw.uniformContinuous_codingMap.continuous

/-- The attractor-valued coding map `hw.codingMapToAttractor` is uniformly continuous. -/
theorem uniformContinuous_codingMapToAttractor {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    UniformContinuous hw.codingMapToAttractor := hw.uniformContinuous_codingMap.subtype_mk _

/-- The attractor-valued coding map `hw.codingMapToAttractor` is continuous. -/
theorem continuous_codingMapToAttractor {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    Continuous hw.codingMapToAttractor := hw.continuous_codingMap.subtype_mk _

/-- **Dense coding range**: $\overline{\{a_\omega \mid \omega \in \Lambda(\iota)\}} = A$. -/
theorem closure_range_codingMap {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    _root_.closure (Set.range hw.codingMap) = (hw.attractor : Set X) := by
  set S : Set X := Set.range hw.codingMap
  have hS_sub : S ⊆ (hw.attractor : Set X) := range_subset_iff.mpr hw.codingMap_mem_attractor
  let B : NonemptyBoundedCloseds X :=
    NonemptyBoundedCloseds.closure S (range_nonempty hw.codingMap)
      (hw.attractor.isBounded.subset hS_sub)
  have hfix : setClosedHutchinsonOp w (B : Set X) = (B : Set X) := by
    rw [NonemptyBoundedCloseds.coe_closure]
    refine Subset.antisymm ?_ ?_
    · rw [setClosedHutchinsonOp_apply]
      refine closure_minimal (iUnion_subset fun i ↦ ?_) isClosed_closure
      refine (image_closure_subset_closure_image (hw.continuous i)).trans (closure_mono ?_)
      rintro _ ⟨_, ⟨ω, rfl⟩, rfl⟩; exact ⟨MetricShiftSpace.prepend i ω, hw.codingMap_prepend i ω⟩
    · refine closure_minimal (range_subset_iff.mpr fun ω ↦ ?_)
        (isClosed_setClosedHutchinsonOp w (_root_.closure S))
      rw [hw.codingMap_eq_branch_shift ω]
      exact image_subset_setClosedHutchinsonOp w (_root_.closure S) (ω 0)
        (mem_image_of_mem (w (ω 0)) (subset_closure (mem_range_self _)))
  exact congrArg SetLike.coe (hw.eq_attractor_of_setClosedHutchinsonOp_eq hfix)

/-- `hw.codingMapToAttractor : MetricShiftSpace ι → hw.attractor` has dense range. -/
theorem denseRange_codingMapToAttractor {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    DenseRange hw.codingMapToAttractor := by
  intro ⟨x, hx⟩; rw [Metric.mem_closure_iff]; intro ε hε
  have hx_cl : x ∈ _root_.closure (Set.range hw.codingMap) := hw.closure_range_codingMap.symm ▸ hx
  obtain ⟨_, ⟨ω, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
  exact ⟨hw.codingMapToAttractor ω, mem_range_self ω, hdist⟩

/-- Symbolic cell closure formula
$\overline{A_u} = \overline{\{a_{u\omega} \mid \omega \in \Lambda(\iota)\}}$. -/
theorem closure_attractorCell_eq_closure_range_prependWord {w : ι → X → X}
    (hw : IsIIFSOfContractions w) (u : Word ι) :
    _root_.closure (hw.attractorCell u) =
      _root_.closure
        (Set.range (fun ω : MetricShiftSpace ι ↦
          hw.codingMap (MetricShiftSpace.prependWord u ω))) := by
  have hrng : Set.range (fun ω : MetricShiftSpace ι ↦
      hw.codingMap (MetricShiftSpace.prependWord u ω)) =
      wordMap w u '' Set.range hw.codingMap := by
    ext x; simp only [mem_range, mem_image, hw.codingMap_prependWord]
    exact ⟨fun ⟨ω, h⟩ ↦ ⟨hw.codingMap ω, ⟨ω, rfl⟩, h⟩, fun ⟨_, ⟨ω, rfl⟩, h⟩ ↦ ⟨ω, h⟩⟩
  rw [hrng, attractorCell_def]
  refine Subset.antisymm ?_
    (closure_mono (image_mono (range_subset_iff.mpr hw.codingMap_mem_attractor)))
  refine closure_minimal ?_ isClosed_closure
  rw [← hw.closure_range_codingMap]
  exact image_closure_subset_closure_image (continuous_wordMap hw.continuous u)

/-- Cylinder-image formulation of symbolic cell closure:
$\overline{A_u} = \overline{\pi(\Lambda_u)}$. -/
theorem closure_attractorCell_eq_closure_image_cylinder {w : ι → X → X}
    (hw : IsIIFSOfContractions w) (u : Word ι) :
    _root_.closure (hw.attractorCell u) =
      _root_.closure (hw.codingMap '' MetricShiftSpace.cylinder u) := by
  rw [MetricShiftSpace.cylinder_def, ← range_comp]
  exact hw.closure_attractorCell_eq_closure_range_prependWord u

/-- **Periodic point density (prefix form)**:
$A = \overline{\{e_{[\omega]_{m+1}} \mid \omega \in \Lambda(\iota),\, m \in \mathbb{N}\}}$. -/
theorem closure_prefixWordFixedPoints_eq_attractor {w : ι → X → X}
    (hw : IsIIFSOfContractions w) :
    _root_.closure {x : X | ∃ (ω : MetricShiftSpace ι) (m : ℕ),
        hw.wordFixedPoint (ω.prefixWord (m + 1))
          (MetricShiftSpace.prefixWord_succ_ne_nil ω m) = x} =
      (hw.attractor : Set X) := by
  refine Subset.antisymm (hw.attractor.isClosed.closure_subset_iff.mpr ?_) ?_
  · rintro _ ⟨ω, m, rfl⟩; exact hw.wordFixedPoint_mem_attractor _ _
  · rw [← hw.closure_range_codingMap]
    refine closure_minimal (range_subset_iff.mpr fun ω ↦ ?_) isClosed_closure
    exact mem_closure_of_tendsto (hw.tendsto_wordFixedPoint_prefixWord ω)
      (Eventually.of_forall fun m ↦ ⟨ω, m, rfl⟩)

/-- **Periodic point density (all nonempty words)**:
$A = \overline{\{e_u \mid u \in \iota^*,\, u \ne \emptyset\}}$. -/
theorem closure_wordFixedPoints_eq_attractor {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    _root_.closure {x : X | ∃ (u : Word ι) (hu : u ≠ []), hw.wordFixedPoint u hu = x} =
      (hw.attractor : Set X) := by
  refine Subset.antisymm (hw.attractor.isClosed.closure_subset_iff.mpr ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩; exact hw.wordFixedPoint_mem_attractor u hu
  · rw [← hw.closure_prefixWordFixedPoints_eq_attractor]
    exact closure_mono fun _ ⟨ω, m, h⟩ ↦
      ⟨ω.prefixWord (m + 1), MetricShiftSpace.prefixWord_succ_ne_nil ω m, h⟩

private lemma subset_range_codingMap_of_subset_iUnion {w : ι → X → X} (hw : IsIIFSOfContractions w)
    {S : Set X} (hSA : S ⊆ (hw.attractor : Set X))
    (hS : ∀ y ∈ S, ∃ i : ι, ∃ z ∈ S, w i z = y) : S ⊆ Set.range hw.codingMap := by
  intro x hx
  have hstep : ∀ q : S, ∃ p : ι × S, w p.1 p.2 = q := fun ⟨y, hy⟩ ↦ by
    obtain ⟨i, z, hz, hzy⟩ := hS y hy; exact ⟨(i, ⟨z, hz⟩), hzy⟩
  choose step hstep_eq using hstep
  let states : ℕ → S := fun n ↦ (fun q ↦ (step q).2)^[n] ⟨x, hx⟩
  let ω : MetricShiftSpace ι := ⟨fun n ↦ (step (states n)).1⟩
  have hiter : ∀ m : ℕ, x = wordMap w (ω.prefixWord m) (states m) := fun m ↦ by
    induction m with
    | zero => simp [states]
    | succ m ih =>
      rw [MetricShiftSpace.prefixWord_succ_append, wordMap_append, Function.comp_apply,
        wordMap_singleton]
      have hst : w (ω m) (states (m + 1)) = (states m : X) := by
        rw [show states (m + 1) = (step (states m)).2 from
          Function.iterate_succ_apply' (fun q ↦ (step q).2) m ⟨x, hx⟩]
        exact hstep_eq (states m)
      rw [hst, ← ih]
  refine ⟨ω, (hw.eq_codingMap_of_forall_mem_attractorCell fun m ↦ ?_).symm⟩
  rw [hiter m]; exact hw.wordMap_mem_attractorCell (hSA (states m).2) (ω.prefixWord m)

/-- **Miculescu--Mihail surjectivity criterion (set form)**: `Set.range hw.codingMap = hw.attractor`
if and only if `setHutchinsonOp w (hw.attractor : Set X) = hw.attractor`. -/
theorem range_codingMap_eq_attractor_iff {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    Set.range hw.codingMap = (hw.attractor : Set X) ↔
      setHutchinsonOp w (hw.attractor : Set X) = hw.attractor := by
  constructor
  · intro hrange
    refine Subset.antisymm (iUnion_subset hw.image_attractor_subset) fun x hx ↦ ?_
    obtain ⟨ω, rfl⟩ := hrange ▸ hx
    rw [setHutchinsonOp_apply, hw.codingMap_eq_branch_shift ω]
    exact mem_iUnion.mpr ⟨ω 0, mem_image_of_mem (w (ω 0)) (hw.codingMap_mem_attractor _)⟩
  · intro hA
    refine Subset.antisymm (range_subset_iff.mpr hw.codingMap_mem_attractor)
      (subset_range_codingMap_of_subset_iUnion hw Subset.rfl fun y hy ↦ ?_)
    have hy_union : y ∈ ⋃ i : ι, w i '' (hw.attractor : Set X) := by
      rwa [← setHutchinsonOp_apply, hA]
    exact mem_iUnion.mp hy_union

/-- **Miculescu--Mihail surjectivity criterion**: `hw.codingMapToAttractor` is surjective onto
`hw.attractor` if and only if `setHutchinsonOp w (hw.attractor : Set X) = hw.attractor`. -/
theorem surjective_codingMapToAttractor_iff {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    Function.Surjective hw.codingMapToAttractor ↔
      setHutchinsonOp w (hw.attractor : Set X) = hw.attractor :=
  hw.surjective_codingMapToAttractor_iff_range_eq.trans hw.range_codingMap_eq_attractor_iff

/-- When `hw.codingMapToAttractor` is surjective, every symbolic cell $A_u$ equals
$\{a_{u\omega} \mid \omega \in \Lambda(\iota)\}$. -/
theorem attractorCell_eq_image_prependWord_of_surjective {w : ι → X → X}
    (hw : IsIIFSOfContractions w) (hsurj : Function.Surjective hw.codingMapToAttractor)
    (u : Word ι) :
    hw.attractorCell u =
      Set.range (fun ω : MetricShiftSpace ι ↦ hw.codingMap (MetricShiftSpace.prependWord u ω)) := by
  have hrange := hw.surjective_codingMapToAttractor_iff_range_eq.mp hsurj
  rw [attractorCell_def, ← hrange, ← range_comp]
  ext x; simp only [mem_range, Function.comp_apply, hw.codingMap_prependWord]

/-- Cylinder-image formulation: when `hw.codingMapToAttractor` is surjective,
$A_u = \pi(\Lambda_u)$ for every finite word `u : Word ι`. -/
theorem attractorCell_eq_image_cylinder_of_surjective {w : ι → X → X}
    (hw : IsIIFSOfContractions w) (hsurj : Function.Surjective hw.codingMapToAttractor)
    (u : Word ι) : hw.attractorCell u = hw.codingMap '' MetricShiftSpace.cylinder u := by
  rw [MetricShiftSpace.cylinder_def, ← range_comp]
  exact hw.attractorCell_eq_image_prependWord_of_surjective hsurj u

/-- Over `[Finite ι]`, `hw.attractor` has the same carrier as `hw.isHyperbolicIFS.attractor`. -/
theorem coe_attractor_eq_of_finite [Finite ι] {w : ι → X → X} (hw : IsIIFSOfContractions w) :
    (hw.attractor : Set X) = (hw.isHyperbolicIFS.attractor : Set X) := by
  symm
  let B : NonemptyBoundedCloseds X :=
    NonemptyCompacts.toClosedBoundeds hw.isHyperbolicIFS.attractor
  have hfix : setClosedHutchinsonOp w (B : Set X) = (B : Set X) := by
    rw [setClosedHutchinsonOp_apply, NonemptyCompacts.coe_toClosedBoundeds,
      iUnion_image_attractor hw.isHyperbolicIFS,
      hw.isHyperbolicIFS.attractor.isCompact.isClosed.closure_eq]
  exact congrArg SetLike.coe (hw.eq_attractor_of_setClosedHutchinsonOp_eq hfix)

/-- Over `[Finite ι]`, `setHutchinsonOp w` fixes `hw.attractor`. -/
theorem setHutchinsonOp_attractor_of_finite [Finite ι] {w : ι → X → X}
    (hw : IsIIFSOfContractions w) : setHutchinsonOp w (hw.attractor : Set X) = hw.attractor := by
  rw [hw.coe_attractor_eq_of_finite, setHutchinsonOp_apply,
    iUnion_image_attractor hw.isHyperbolicIFS]

/-- Over `[Finite ι]`, `hw.codingMapToAttractor` is automatically surjective. -/
theorem surjective_codingMapToAttractor_of_finite [Finite ι] {w : ι → X → X}
    (hw : IsIIFSOfContractions w) : Function.Surjective hw.codingMapToAttractor :=
  hw.surjective_codingMapToAttractor_iff.mpr hw.setHutchinsonOp_attractor_of_finite

end SymbolicCoding

end IsIIFSOfContractions

/-! ### Part 5: Concrete Non-Surjective Coding Map Witness on `ℝ` -/

section GeometricContractionCodingWitness

/-- Lower bound $\frac{1}{2^{\omega_0 + 1}} \le \pi(\omega)$ for `geometricContractionIIFS`. -/
theorem le_codingMap_geometricContractionIIFS (ω : MetricShiftSpace ℕ) :
    (1 / 2 : ℝ) ^ (ω 0 + 1) ≤ isIIFSOfContractions_geometricContractionIIFS.codingMap ω := by
  have hmem : isIIFSOfContractions_geometricContractionIIFS.codingMap (MetricShiftSpace.shift ω) ∈
      Icc (0 : ℝ) (3 / 4) := by
    rw [← coe_attractor_geometricContractionIIFS]
    exact isIIFSOfContractions_geometricContractionIIFS.codingMap_mem_attractor _
  rw [isIIFSOfContractions_geometricContractionIIFS.codingMap_eq_branch_shift ω,
    geometricContractionIIFS_apply]
  linarith [hmem.1]

/-- Every coded point of `Dynamics.geometricContractionIIFS` is strictly positive. -/
theorem codingMap_geometricContractionIIFS_pos (ω : MetricShiftSpace ℕ) :
    0 < isIIFSOfContractions_geometricContractionIIFS.codingMap ω :=
  lt_of_lt_of_le (by positivity) (le_codingMap_geometricContractionIIFS ω)

/-- Concrete non-surjectivity witness: `0 ∉ Set.range codingMap` for `geometricContractionIIFS`. -/
theorem zero_notMem_range_codingMap_geometricContractionIIFS :
    (0 : ℝ) ∉ Set.range isIIFSOfContractions_geometricContractionIIFS.codingMap := by
  rintro ⟨ω, hω⟩; exact (codingMap_geometricContractionIIFS_pos ω).ne' hω

/-- `codingMapToAttractor` of `geometricContractionIIFS` is not surjective onto `[0, 3 / 4]`. -/
theorem not_surjective_codingMapToAttractor_geometricContractionIIFS :
    ¬ Function.Surjective isIIFSOfContractions_geometricContractionIIFS.codingMapToAttractor := by
  rw [isIIFSOfContractions_geometricContractionIIFS.surjective_codingMapToAttractor_iff]
  exact setHutchinsonOp_attractor_ne_geometricContractionIIFS

private lemma exists_preimage_Ioc_geometricContractionIIFS {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) (3 / 4)) :
    ∃ n : ℕ, ∃ z' ∈ Ioc (0 : ℝ) (3 / 4), geometricContractionIIFS n z' = z := by
  rcases hz with ⟨hz₀, hz₁⟩
  by_cases h12 : (1 / 2 : ℝ) < z
  · exact ⟨0, 3 * (z - 1 / 2), ⟨by linarith, by linarith⟩,
      by rw [geometricContractionIIFS_apply]; ring⟩
  · by_cases h14 : (1 / 4 : ℝ) < z
    · exact ⟨1, 3 * (z - 1 / 4), ⟨by linarith, by linarith⟩,
        by rw [geometricContractionIIFS_apply]; ring⟩
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hz₀ (by norm_num : (1 / 2 : ℝ) < 1)
      have hn_nn : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
      have hn1 : (1 / 2 : ℝ) ^ (n + 1) < z := lt_of_le_of_lt (by rw [pow_succ']; linarith) hn
      have hpow_pos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      exact ⟨n, 3 * (z - (1 / 2 : ℝ) ^ (n + 1)), ⟨by linarith, by linarith⟩,
        by rw [geometricContractionIIFS_apply]; ring⟩

/-- Exact range evaluation $\pi(\Lambda(\mathbb{N})) = (0, 3 / 4]$ for
`Dynamics.geometricContractionIIFS`. -/
theorem range_codingMap_geometricContractionIIFS :
    Set.range isIIFSOfContractions_geometricContractionIIFS.codingMap = Ioc 0 (3 / 4) := by
  refine Subset.antisymm ?_
    (IsIIFSOfContractions.subset_range_codingMap_of_subset_iUnion
      isIIFSOfContractions_geometricContractionIIFS
      (by rw [coe_attractor_geometricContractionIIFS]; exact Ioc_subset_Icc_self)
      fun _ hz ↦ exists_preimage_Ioc_geometricContractionIIFS hz)
  rintro _ ⟨ω, rfl⟩
  have hmem : isIIFSOfContractions_geometricContractionIIFS.codingMap ω ∈ Icc (0 : ℝ) (3 / 4) := by
    rw [← coe_attractor_geometricContractionIIFS]
    exact isIIFSOfContractions_geometricContractionIIFS.codingMap_mem_attractor ω
  exact ⟨codingMap_geometricContractionIIFS_pos ω, hmem.2⟩

/-- Dense-image identity $\overline{\pi(\Lambda(\mathbb{N}))} = [0, 3 / 4]$ for
`Dynamics.geometricContractionIIFS`. -/
theorem closure_range_codingMap_geometricContractionIIFS :
    _root_.closure (Set.range isIIFSOfContractions_geometricContractionIIFS.codingMap) =
      Icc 0 (3 / 4) := by
  rw [isIIFSOfContractions_geometricContractionIIFS.closure_range_codingMap,
    coe_attractor_geometricContractionIIFS]

end GeometricContractionCodingWitness

end Dynamics
