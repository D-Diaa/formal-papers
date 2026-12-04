module

public import PaperLib.Dynamics.LatticeDensity.BanachDensity
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Measure.Count

import PaperLib.Dynamics.LatticeDensity.ShiftSpace
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Additive Følner Sequences and Følner Upper Banach Density

Additive Følner sequences $(F_n)_{n \in \mathbb{N}}$ of nonempty finite subsets in an additive
group $\Lambda$, Følner densities $\delta(E; F) = |E \cap F| / |F|$, upper densities along a
sequence $\overline{d}_F(E) = \limsup_{n \to \infty} \delta(E; F_n)$, and Følner upper Banach
density
$$d_{\mathrm{F}}^*(E) = \sup \bigl\{ \overline{d}_F(E) \;\big|\;
  F : \mathbb{N} \to \mathcal{P}_{\mathrm{fin}}(\Lambda) \text{ Følner} \bigr\}$$
for arbitrary subsets $E \subseteq \Lambda$ without decidability assumptions in public density
signatures.

Every totalized Mathlib operation is explicitly guarded: Følner sequences require every window
$F_n$ to be nonempty; `Filter.limsup` is paired with explicit `Filter.IsBoundedUnder` and
`Filter.IsCoboundedUnder` witnesses on $[0, 1]$; `sSup` is guarded by explicit `BddAbove` and
nonnegativity hypotheses (handling groups without Følner sequences cleanly); and the discrete
counting-measure bridge explicitly installs the discrete `⊤` measurable space.

On $\mathbb{Z}^r = \mathrm{Fin}\,r \to \mathbb{Z}$, a finite-average double-counting argument
proves the exact equivalence $d_{\mathrm{F}}^*(E) = d^*(E)$ with cube-window upper Banach density
`Dynamics.upperBanachDensityZN`. Transporting symmetric cube windows along a $\mathbb{Z}$-basis
yields Følner sequences in every finitely generated free abelian group.

## Main declarations

- `Dynamics.IsAddFoelnerSeq`, `Dynamics.isAddFoelnerSeq_def`, `Dynamics.isAddFoelnerSeq_iff`,
  `Dynamics.IsAddFoelnerSeq.nonempty`, `Dynamics.IsAddFoelnerSeq.tendsto_symmDiff_ncard`,
  `Dynamics.isAddFoelnerSeq_iff_card_symmDiff`, `Dynamics.isAddFoelnerSeq_iff_isAddFoelner_count`,
  `Dynamics.IsAddFoelnerSeq.isAddFoelner_count`, `Dynamics.IsAddFoelnerSeq.map_addEquiv`,
  `Dynamics.isAddFoelnerSeq_map_addEquiv_iff`, `Dynamics.IsAddFoelnerSeq.vadd`,
  `Dynamics.isAddFoelnerSeq_cubeWindow`, `Dynamics.isAddFoelnerSeq_vadd_cubeWindow`: additive
  Følner sequences, counting-measure bridge to Mathlib `IsAddFoelner`, isomorphism and translation
  invariance, and symmetric cube-window witnesses.
- `Dynamics.folnerDensity`, `Dynamics.folnerDensity_def`, `Dynamics.folnerDensity_nonneg`,
  `Dynamics.folnerDensity_le_one`, `Dynamics.folnerDensity_mono`, `Dynamics.folnerDensity_empty`,
  `Dynamics.folnerDensity_univ`, `Dynamics.folnerDensity_vadd`,
  `Dynamics.folnerDensity_sub_singleton`, `Dynamics.folnerDensity_map_addEquiv`,
  `Dynamics.folnerDensity_vadd_cubeWindow_eq_cubeDensity`: finite-window Følner densities.
- `Dynamics.folnerUpperDensity`, `Dynamics.folnerUpperDensity_def`,
  `Dynamics.isBoundedUnder_folnerDensity`, `Dynamics.isCoboundedUnder_folnerDensity`,
  `Dynamics.folnerUpperDensity_nonneg`, `Dynamics.folnerUpperDensity_le_one`,
  `Dynamics.folnerUpperDensity_mono`, `Dynamics.folnerUpperDensity_empty`,
  `Dynamics.folnerUpperDensity_univ`, `Dynamics.folnerUpperDensity_vadd`,
  `Dynamics.folnerUpperDensity_sub_singleton`, `Dynamics.folnerUpperDensity_map_addEquiv`,
  `Dynamics.folnerUpperDensity_vadd_cubeWindow_eq_seqUpperDensity`: upper density along a sequence
  of finite windows.
- `Dynamics.folnerUpperBanachDensity`, `Dynamics.folnerUpperBanachDensity_def`,
  `Dynamics.bddAbove_folnerUpperDensity_set`, `Dynamics.folnerUpperBanachDensity_nonneg`,
  `Dynamics.folnerUpperBanachDensity_le_one`, `Dynamics.folnerUpperBanachDensity_mono`,
  `Dynamics.folnerUpperBanachDensity_empty`,
  `Dynamics.folnerUpperDensity_le_folnerUpperBanachDensity`,
  `Dynamics.folnerUpperBanachDensity_le_iff`,
  `Dynamics.folnerUpperBanachDensity_univ_of_exists_isAddFoelnerSeq`,
  `Dynamics.folnerUpperBanachDensity_vadd`, `Dynamics.folnerUpperBanachDensity_sub_singleton`,
  `Dynamics.folnerUpperBanachDensity_map_addEquiv`,
  `Dynamics.folnerUpperBanachDensity_preimage_addEquiv`,
  `Dynamics.nonempty_of_folnerUpperBanachDensity_pos`: Følner upper Banach density on additive
  groups.
- `Dynamics.folnerUpperBanachDensity_eq_upperBanachDensityZN`,
  `Dynamics.exists_isAddFoelnerSeq_of_free_finite`,
  `Dynamics.folnerUpperBanachDensity_univ_of_free_finite`: equivalence with cube-window upper
  Banach density on $\mathbb{Z}^r$ and existence on finitely generated free abelian groups.
- `Dynamics.not_isAddFoelnerSeq_singleton_zero`, `Dynamics.folnerUpperBanachDensity_singleton_zero`,
  `Dynamics.folnerUpperBanachDensity_evenCoordSet_pos_and_lt_one`,
  `Dynamics.exists_folner_separation_witnesses_fin2`: `[Nontrivial]` positive, negative, extremal,
  and intermediate separation witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise symmDiff Topology

namespace Dynamics

section Helpers

private lemma coe_map_addLeft {Λ : Type*} [AddGroup Λ] (a : Λ) (F : Finset Λ) :
    ((F.map (Equiv.addLeft a).toEmbedding : Finset Λ) : Set Λ) = a +ᵥ (F : Set Λ) := by
  ext x
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding,
    Set.mem_vadd_set, vadd_eq_add]
  rfl

private lemma coe_vadd_finset_eq {Λ : Type*} [AddGroup Λ] [DecidableEq Λ]
    (a : Λ) (F : Finset Λ) :
    ((a +ᵥ F : Finset Λ) : Set Λ) = a +ᵥ (F : Set Λ) := by
  ext x
  simp [Set.mem_vadd_set, vadd_eq_add]

private lemma vadd_finset_eq_map_addLeft {Λ : Type*} [AddGroup Λ] [DecidableEq Λ]
    (a : Λ) (F : Finset Λ) :
    a +ᵥ F = F.map (Equiv.addLeft a).toEmbedding := by
  apply Finset.coe_injective
  rw [coe_vadd_finset_eq, coe_map_addLeft]

private lemma vadd_set_eq_image_add {Λ : Type*} [AddGroup Λ] (a : Λ) (s : Set Λ) :
    a +ᵥ s = (a + ·) '' s := by
  ext x
  simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]

private lemma coe_map_addEquiv {Λ Λ' : Type*} [AddGroup Λ] [AddGroup Λ']
    (e : Λ ≃+ Λ') (F : Finset Λ) :
    ((F.map e.toEquiv.toEmbedding : Finset Λ') : Set Λ') = e '' (F : Set Λ) := by
  ext y
  simp

private lemma sub_singleton_eq_neg_vadd_group {Λ : Type*} [AddCommGroup Λ]
    (E : Set Λ) (b : Λ) : E - {b} = (-b) +ᵥ E := by
  ext x
  simp only [Set.mem_sub, Set.mem_singleton_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_neg]
  constructor
  · rintro ⟨_, hy, _, rfl, rfl⟩
    convert hy using 1; abel
  · exact fun hx ↦ ⟨b + x, hx, b, rfl, by abel⟩

private lemma image_symmDiff_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (s t : Set α) : f '' (s ∆ t) = (f '' s) ∆ (f '' t) := by
  ext y
  simp only [Set.mem_symmDiff, Set.mem_image]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩, rfl⟩
    · exact Or.inl ⟨⟨x, hx1, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ hx2 (hf hzx ▸ hz)⟩
    · exact Or.inr ⟨⟨x, hx1, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ hx2 (hf hzx ▸ hz)⟩
  · rintro (⟨⟨x, hx1, rfl⟩, hnot⟩ | ⟨⟨x, hx1, rfl⟩, hnot⟩)
    · exact ⟨x, Or.inl ⟨hx1, fun hx2 ↦ hnot ⟨x, hx2, rfl⟩⟩, rfl⟩
    · exact ⟨x, Or.inr ⟨hx1, fun hx2 ↦ hnot ⟨x, hx2, rfl⟩⟩, rfl⟩

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma limsup_le_limsup_of_le_add_tendsto_zero {u v ε : ℕ → ℝ}
    (hle : ∀ n, u n ≤ v n + ε n)
    (hu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u)
    (hv_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v)
    (hε : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    Filter.limsup u Filter.atTop ≤ Filter.limsup v Filter.atTop := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hv_ev : ∀ᶠ n in Filter.atTop, v n < Filter.limsup v Filter.atTop + δ / 2 :=
    Filter.eventually_lt_of_limsup_lt (by linarith) hv_bdd
  have hε_ev : ∀ᶠ n in Filter.atTop, ε n < δ / 2 :=
    hε.eventually (gt_mem_nhds (half_pos hδ))
  refine Filter.limsup_le_of_le hu_cobdd ?_
  filter_upwards [hv_ev, hε_ev] with n hvn hεn
  linarith [hle n]

end Helpers

section FoelnerSequence

/-- An additive Følner sequence in an additive group $\Lambda$: a sequence of nonempty finite
subsets $F_n \subset \Lambda$ whose relative left-translation boundary ratios
$|(g + F_n) \triangle F_n| / |F_n|$ tend to $0$ as $n \to \infty$ for every $g \in \Lambda$. -/
def IsAddFoelnerSeq {Λ : Type*} [AddGroup Λ] (F : ℕ → Finset Λ) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    ∀ g : Λ,
      Filter.Tendsto
        (fun n ↦ (((g +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)).ncard : ℝ) / ((F n).card : ℝ))
        Filter.atTop (𝓝 0)

lemma isAddFoelnerSeq_def {Λ : Type*} [AddGroup Λ] (F : ℕ → Finset Λ) :
    IsAddFoelnerSeq F =
      ((∀ n, (F n).Nonempty) ∧
        ∀ g : Λ,
          Filter.Tendsto
            (fun n ↦ (((g +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)).ncard : ℝ) / ((F n).card : ℝ))
            Filter.atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
lemma isAddFoelnerSeq_iff {Λ : Type*} [AddGroup Λ] {F : ℕ → Finset Λ} :
    IsAddFoelnerSeq F ↔
      (∀ n, (F n).Nonempty) ∧
        ∀ g : Λ,
          Filter.Tendsto
            (fun n ↦ (((g +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)).ncard : ℝ) / ((F n).card : ℝ))
            Filter.atTop (𝓝 0) :=
  Iff.rfl

lemma IsAddFoelnerSeq.nonempty {Λ : Type*} [AddGroup Λ] {F : ℕ → Finset Λ}
    (hF : IsAddFoelnerSeq F) (n : ℕ) : (F n).Nonempty :=
  hF.1 n

lemma IsAddFoelnerSeq.tendsto_symmDiff_ncard {Λ : Type*} [AddGroup Λ] {F : ℕ → Finset Λ}
    (hF : IsAddFoelnerSeq F) (g : Λ) :
    Filter.Tendsto
      (fun n ↦ (((g +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)).ncard : ℝ) / ((F n).card : ℝ))
      Filter.atTop (𝓝 0) :=
  hF.2 g

/-- Decidable-equality bridge characterizing additive Følner sequences via `Finset.card` of the
pointwise translate symmetric difference `(g +ᵥ F n) ∆ F n`. -/
theorem isAddFoelnerSeq_iff_card_symmDiff {Λ : Type*} [AddGroup Λ] [DecidableEq Λ]
    {F : ℕ → Finset Λ} :
    IsAddFoelnerSeq F ↔
      (∀ n, (F n).Nonempty) ∧
        ∀ g : Λ,
          Filter.Tendsto
            (fun n ↦ ((((g +ᵥ F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)))
            Filter.atTop (𝓝 0) := by
  rw [isAddFoelnerSeq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  have hfun :
      (fun n ↦ (((g +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)).ncard : ℝ) / ((F n).card : ℝ)) =
        fun n ↦ (((g +ᵥ F n) ∆ F n).card : ℝ) / ((F n).card : ℝ) := by
    funext n
    rw [← coe_vadd_finset_eq, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
  rw [hfun]

private lemma count_symmDiff_div_eq_ofReal {Λ : Type*} [AddGroup Λ]
    (F : Finset Λ) (hF : F.Nonempty) (g : Λ) :
    let : MeasurableSpace Λ := ⊤
    Measure.count ((g +ᵥ (F : Set Λ)) ∆ (F : Set Λ)) / Measure.count (F : Set Λ) =
      ENNReal.ofReal
        ((((g +ᵥ (F : Set Λ)) ∆ (F : Set Λ)).ncard : ℝ) / (F.card : ℝ)) := by
  dsimp only
  let : MeasurableSpace Λ := ⊤
  have hfin : ((g +ᵥ (F : Set Λ)) ∆ (F : Set Λ)).Finite :=
    (F.finite_toSet.vadd_set.sdiff).union F.finite_toSet.sdiff
  have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  rw [Measure.count_apply_finite' hfin MeasurableSpace.measurableSet_top,
    Measure.count_apply_finset' MeasurableSpace.measurableSet_top,
    ← Set.ncard_eq_toFinset_card _ hfin, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Bridge connecting `Dynamics.IsAddFoelnerSeq` to Mathlib's `IsAddFoelner` with counting
measure on the discrete `⊤` measurable space. -/
theorem isAddFoelnerSeq_iff_isAddFoelner_count {Λ : Type*} [AddGroup Λ] {F : ℕ → Finset Λ} :
    let : MeasurableSpace Λ := ⊤
    IsAddFoelnerSeq F ↔
      (∀ n, (F n).Nonempty) ∧
        IsAddFoelner Λ Measure.count Filter.atTop (fun n ↦ (F n : Set Λ)) := by
  dsimp only
  let : MeasurableSpace Λ := ⊤
  constructor
  · intro hF
    refine ⟨hF.nonempty, ⟨Eventually.of_forall fun _ ↦ MeasurableSpace.measurableSet_top,
      Eventually.of_forall fun n ↦ ?_, Eventually.of_forall fun n ↦ ?_, fun g ↦ ?_⟩⟩
    · rw [Measure.count_apply_finset' MeasurableSpace.measurableSet_top]
      exact Nat.cast_ne_zero.mpr (hF.nonempty n).card_pos.ne'
    · rw [Measure.count_apply_finset' MeasurableSpace.measurableSet_top]
      exact ENNReal.natCast_ne_top _
    · have heq :
          (fun n ↦ Measure.count ((g +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)) /
            Measure.count (F n : Set Λ)) =
          fun n ↦ ENNReal.ofReal
            ((((g +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)).ncard : ℝ) / ((F n).card : ℝ)) :=
        funext fun n ↦ count_symmDiff_div_eq_ofReal (F n) (hF.nonempty n) g
      rw [heq]
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (hF.tendsto_symmDiff_ncard g)
  · rintro ⟨hne, hfoel⟩
    refine isAddFoelnerSeq_iff.mpr ⟨hne, fun g ↦ ?_⟩
    have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hfoel.tendsto_meas_vadd_symmDiff g)
    have heq :
        (fun n ↦ (Measure.count ((g +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)) /
          Measure.count (F n : Set Λ)).toReal) =
        fun n ↦ (((g +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)).ncard : ℝ) / ((F n).card : ℝ) := by
      funext n
      rw [count_symmDiff_div_eq_ofReal (F n) (hne n) g,
        ENNReal.toReal_ofReal (by positivity)]
    simpa only [Function.comp_def, heq, ENNReal.toReal_zero] using hlim

/-- Every additive Følner sequence induces a Mathlib counting-measure `IsAddFoelner` sequence on
the discrete `⊤` measurable space. -/
theorem IsAddFoelnerSeq.isAddFoelner_count {Λ : Type*} [AddGroup Λ] {F : ℕ → Finset Λ}
    (hF : IsAddFoelnerSeq F) :
    let : MeasurableSpace Λ := ⊤
    IsAddFoelner Λ Measure.count Filter.atTop (fun n ↦ (F n : Set Λ)) :=
  (isAddFoelnerSeq_iff_isAddFoelner_count.mp hF).2

/-- Transport of an additive Følner sequence along an additive group isomorphism `e : Λ ≃+ Λ'`. -/
theorem IsAddFoelnerSeq.map_addEquiv {Λ Λ' : Type*} [AddGroup Λ] [AddGroup Λ']
    {F : ℕ → Finset Λ} (hF : IsAddFoelnerSeq F) (e : Λ ≃+ Λ') :
    IsAddFoelnerSeq (fun n ↦ (F n).map e.toEquiv.toEmbedding) := by
  refine isAddFoelnerSeq_iff.mpr ⟨fun n ↦ (hF.nonempty n).map, fun g' ↦ ?_⟩
  have hfun :
      (fun n ↦ (((g' +ᵥ (((F n).map e.toEquiv.toEmbedding : Finset Λ') : Set Λ')) ∆
          (((F n).map e.toEquiv.toEmbedding : Finset Λ') : Set Λ')).ncard : ℝ) /
          (((F n).map e.toEquiv.toEmbedding).card : ℝ)) =
      fun n ↦ (((e.symm g' +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)).ncard : ℝ) / ((F n).card : ℝ) := by
    funext n
    have hvadd : g' +ᵥ (e '' (F n : Set Λ)) = e '' (e.symm g' +ᵥ (F n : Set Λ)) := by
      ext y
      simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e.symm g' + x, ⟨x, hx, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
    rw [coe_map_addEquiv, hvadd, ← image_symmDiff_of_injective e.injective,
      Set.ncard_image_of_injective _ e.injective, Finset.card_map]
  rw [hfun]
  exact hF.tendsto_symmDiff_ncard (e.symm g')

/-- Invariance of the additive Følner property under an additive group isomorphism `e : Λ ≃+ Λ'`. -/
theorem isAddFoelnerSeq_map_addEquiv_iff {Λ Λ' : Type*} [AddGroup Λ] [AddGroup Λ']
    (e : Λ ≃+ Λ') {F : ℕ → Finset Λ} :
    IsAddFoelnerSeq (fun n ↦ (F n).map e.toEquiv.toEmbedding) ↔ IsAddFoelnerSeq F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_addEquiv e⟩
  have hinv := h.map_addEquiv e.symm
  have heq : (fun n ↦ ((F n).map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding) = F := by
    funext n
    ext x
    simp
  rwa [heq] at hinv

/-- Translating an additive Følner sequence in an additive commutative group by an arbitrary shift
sequence `a : ℕ → Λ` preserves the Følner property without decidability assumptions. -/
theorem IsAddFoelnerSeq.vadd {Λ : Type*} [AddCommGroup Λ] {F : ℕ → Finset Λ}
    (hF : IsAddFoelnerSeq F) (a : ℕ → Λ) :
    IsAddFoelnerSeq (fun n ↦ (F n).map (Equiv.addLeft (a n)).toEmbedding) := by
  refine isAddFoelnerSeq_iff.mpr ⟨fun n ↦ (hF.nonempty n).map, fun g ↦ ?_⟩
  have hfun :
      (fun n ↦ (((g +ᵥ (((F n).map (Equiv.addLeft (a n)).toEmbedding : Finset Λ) : Set Λ)) ∆
          (((F n).map (Equiv.addLeft (a n)).toEmbedding : Finset Λ) : Set Λ)).ncard : ℝ) /
          (((F n).map (Equiv.addLeft (a n)).toEmbedding).card : ℝ)) =
      fun n ↦ (((g +ᵥ (F n : Set Λ)) ∆ (F n : Set Λ)).ncard : ℝ) / ((F n).card : ℝ) := by
    funext n
    rw [coe_map_addLeft, Finset.card_map]
    have hcomm : g +ᵥ (a n +ᵥ (F n : Set Λ)) = a n +ᵥ (g +ᵥ (F n : Set Λ)) := by
      rw [vadd_vadd, vadd_vadd, add_comm g (a n)]
    rw [hcomm]
    simp_rw [vadd_set_eq_image_add]
    rw [← image_symmDiff_of_injective (add_right_injective (a n)),
      Set.ncard_image_of_injective _ (add_right_injective (a n))]
  rw [hfun]
  exact hF.tendsto_symmDiff_ncard g

/-- The symmetric integer cube windows $F_n = [-n, n]^r \subset \mathbb{Z}^r$ form an additive
Følner sequence in every dimension $r \in \mathbb{N}$. -/
theorem isAddFoelnerSeq_cubeWindow (r : ℕ) : IsAddFoelnerSeq (cubeWindow r) := by
  rw [isAddFoelnerSeq_iff_card_symmDiff]
  refine ⟨fun n ↦ cubeWindow_nonempty r n, fun g ↦ ?_⟩
  have heq : (fun n ↦ ((((g +ᵥ cubeWindow r n) ∆ cubeWindow r n).card : ℝ) /
      ((cubeWindow r n).card : ℝ))) =
      fun n ↦ ((((cubeWindow r n).image (· + g)) ∆ cubeWindow r n).card : ℝ) /
        ((cubeWindow r n).card : ℝ) := by
    funext n
    have hv : g +ᵥ cubeWindow r n = (cubeWindow r n).image (· + g) := by
      ext x
      simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
      exact exists_congr fun y ↦ and_congr_right fun _ ↦ by rw [add_comm]
    rw [hv]
  rw [heq]
  exact tendsto_cubeWindow_folner g

/-- Shifted symmetric cube windows $a_n + [-n, n]^r \subset \mathbb{Z}^r$ form an additive Følner
sequence for every dimension $r \in \mathbb{N}$ and every sequence of centers
$a : \mathbb{N} \to \mathbb{Z}^r$. -/
theorem isAddFoelnerSeq_vadd_cubeWindow (r : ℕ) (a : ℕ → Fin r → ℤ) :
    IsAddFoelnerSeq (fun n ↦ a n +ᵥ cubeWindow r n) := by
  have heq : (fun n ↦ a n +ᵥ cubeWindow r n) =
      fun n ↦ (cubeWindow r n).map (Equiv.addLeft (a n)).toEmbedding :=
    funext fun n ↦ vadd_finset_eq_map_addLeft (a n) (cubeWindow r n)
  rw [heq]
  exact (isAddFoelnerSeq_cubeWindow r).vadd a

end FoelnerSequence

section FolnerDensity

/-- The density of a subset $E \subseteq \Lambda$ inside a finite window $F \subset \Lambda$,
defined as $|E \cap F| / |F|$ without decidability assumptions. -/
noncomputable def folnerDensity {Λ : Type*} (E : Set Λ) (F : Finset Λ) : ℝ :=
  ((E ∩ (F : Set Λ)).ncard : ℝ) / (F.card : ℝ)

lemma folnerDensity_def {Λ : Type*} (E : Set Λ) (F : Finset Λ) :
    folnerDensity E F = ((E ∩ (F : Set Λ)).ncard : ℝ) / (F.card : ℝ) :=
  rfl

lemma folnerDensity_nonneg {Λ : Type*} (E : Set Λ) (F : Finset Λ) :
    0 ≤ folnerDensity E F := by
  rw [folnerDensity_def]
  positivity

lemma folnerDensity_le_one {Λ : Type*} (E : Set Λ) (F : Finset Λ) :
    folnerDensity E F ≤ 1 := by
  rw [folnerDensity_def]
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hF.card_pos)]
    exact Nat.cast_le.mpr
      ((Set.ncard_le_ncard Set.inter_subset_right F.finite_toSet).trans_eq
        (Set.ncard_coe_finset F))

lemma folnerDensity_mono {Λ : Type*} {E₁ E₂ : Set Λ} (h : E₁ ⊆ E₂) (F : Finset Λ) :
    folnerDensity E₁ F ≤ folnerDensity E₂ F := by
  rw [folnerDensity_def, folnerDensity_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
    (F.finite_toSet.subset Set.inter_subset_right))

@[simp, grind =]
lemma folnerDensity_empty {Λ : Type*} (F : Finset Λ) :
    folnerDensity (∅ : Set Λ) F = 0 := by
  simp [folnerDensity_def]

@[simp, grind =]
lemma folnerDensity_univ {Λ : Type*} {F : Finset Λ} (hF : F.Nonempty) :
    folnerDensity (Set.univ : Set Λ) F = 1 := by
  rw [folnerDensity_def, Set.univ_inter, Set.ncard_coe_finset,
    div_self (Nat.cast_pos.mpr hF.card_pos).ne']

/-- Translating $E$ by $b$ shifts the finite window $F$ by $-b$. -/
lemma folnerDensity_vadd {Λ : Type*} [AddGroup Λ] (E : Set Λ) (b : Λ) (F : Finset Λ) :
    folnerDensity (b +ᵥ E) F =
      folnerDensity E (F.map (Equiv.addLeft (-b)).toEmbedding) := by
  rw [folnerDensity_def, folnerDensity_def, coe_map_addLeft, Finset.card_map]
  have hinter : (b +ᵥ E) ∩ (F : Set Λ) = (b + ·) '' (E ∩ ((-b) +ᵥ (F : Set Λ))) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      Set.mem_image, neg_neg]
    constructor
    · rintro ⟨hxE, hxF⟩
      exact ⟨-b + x, ⟨hxE, by simpa [add_assoc] using hxF⟩, by simp⟩
    · rintro ⟨y, ⟨hyE, hyF⟩, rfl⟩
      exact ⟨by simpa [add_assoc] using hyE, hyF⟩
  rw [hinter, Set.ncard_image_of_injective _ (add_right_injective b)]

/-- Difference-shift identity for finite-window density in an additive commutative group. -/
lemma folnerDensity_sub_singleton {Λ : Type*} [AddCommGroup Λ] (E : Set Λ) (b : Λ)
    (F : Finset Λ) :
    folnerDensity (E - {b}) F =
      folnerDensity E (F.map (Equiv.addLeft b).toEmbedding) := by
  rw [sub_singleton_eq_neg_vadd_group, folnerDensity_vadd, neg_neg]

/-- Finite-window density is preserved under additive group isomorphisms. -/
lemma folnerDensity_map_addEquiv {Λ Λ' : Type*} [AddGroup Λ] [AddGroup Λ']
    (e : Λ ≃+ Λ') (E : Set Λ) (F : Finset Λ) :
    folnerDensity (e '' E) (F.map e.toEquiv.toEmbedding) = folnerDensity E F := by
  rw [folnerDensity_def, folnerDensity_def, coe_map_addEquiv,
    ← Set.image_inter e.injective, Set.ncard_image_of_injective _ e.injective, Finset.card_map]

/-- On $\mathbb{Z}^r$, the Følner density in a shifted symmetric cube $a + F_n$ coincides with
`Dynamics.cubeDensity`. -/
theorem folnerDensity_vadd_cubeWindow_eq_cubeDensity {r : ℕ} (E : Set (Fin r → ℤ))
    (n : ℕ) (a : Fin r → ℤ) :
    folnerDensity E (a +ᵥ cubeWindow r n) = cubeDensity E n a := by
  classical
  rw [folnerDensity_def, cubeDensity_def, vadd_finset_eq_map_addLeft, coe_map_addLeft,
    Finset.card_map]
  have hinter : E ∩ (a +ᵥ (cubeWindow r n : Set (Fin r → ℤ))) =
      (· + a) '' (((cubeWindow r n).filter (fun x ↦ x + a ∈ E) : Finset (Fin r → ℤ)) :
        Set (Fin r → ℤ)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_vadd_set, Finset.mem_coe, vadd_eq_add, Set.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨hyE, x, hx, rfl⟩
      exact ⟨x, ⟨hx, by rwa [add_comm]⟩, add_comm x a⟩
    · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
      exact ⟨hxa, x, hx, add_comm a x⟩
  rw [hinter, Set.ncard_image_of_injective _ (add_left_injective a), Set.ncard_coe_finset]

lemma isBoundedUnder_folnerDensity {Λ : Type*} (E : Set Λ) (F : ℕ → Finset Λ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ folnerDensity E (F n)) :=
  Filter.isBoundedUnder_of ⟨1, fun n ↦ folnerDensity_le_one E (F n)⟩

lemma isCoboundedUnder_folnerDensity {Λ : Type*} (E : Set Λ) (F : ℕ → Finset Λ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ folnerDensity E (F n)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun n ↦ folnerDensity_nonneg E (F n)

/-- The upper density of $E \subseteq \Lambda$ along a sequence of finite windows
$F : \mathbb{N} \to \mathcal{P}_{\mathrm{fin}}(\Lambda)$, defined as
$\limsup_{n \to \infty} |E \cap F_n| / |F_n|$. -/
noncomputable def folnerUpperDensity {Λ : Type*} (E : Set Λ) (F : ℕ → Finset Λ) : ℝ :=
  Filter.limsup (fun n ↦ folnerDensity E (F n)) Filter.atTop

lemma folnerUpperDensity_def {Λ : Type*} (E : Set Λ) (F : ℕ → Finset Λ) :
    folnerUpperDensity E F = Filter.limsup (fun n ↦ folnerDensity E (F n)) Filter.atTop :=
  rfl

lemma folnerUpperDensity_nonneg {Λ : Type*} (E : Set Λ) (F : ℕ → Finset Λ) :
    0 ≤ folnerUpperDensity E F :=
  Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall fun n ↦ folnerDensity_nonneg E (F n))
    (isBoundedUnder_folnerDensity E F)

lemma folnerUpperDensity_le_one {Λ : Type*} (E : Set Λ) (F : ℕ → Finset Λ) :
    folnerUpperDensity E F ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_folnerDensity E F)
    (Filter.Eventually.of_forall fun n ↦ folnerDensity_le_one E (F n))

lemma folnerUpperDensity_mono {Λ : Type*} {E₁ E₂ : Set Λ} (h : E₁ ⊆ E₂) (F : ℕ → Finset Λ) :
    folnerUpperDensity E₁ F ≤ folnerUpperDensity E₂ F :=
  Filter.limsup_le_limsup
    (Filter.Eventually.of_forall fun n ↦ folnerDensity_mono h (F n))
    (isCoboundedUnder_folnerDensity E₁ F) (isBoundedUnder_folnerDensity E₂ F)

@[simp, grind =]
lemma folnerUpperDensity_empty {Λ : Type*} (F : ℕ → Finset Λ) :
    folnerUpperDensity (∅ : Set Λ) F = 0 := by
  simp [folnerUpperDensity_def]

@[simp, grind =]
lemma folnerUpperDensity_univ {Λ : Type*} {F : ℕ → Finset Λ} (hF : ∀ n, (F n).Nonempty) :
    folnerUpperDensity (Set.univ : Set Λ) F = 1 := by
  simp [folnerUpperDensity_def, folnerDensity_univ (hF _)]

private lemma folnerDensity_vadd_le_add_symmDiff {Λ : Type*} [AddGroup Λ]
    (E : Set Λ) (b : Λ) (F : Finset Λ) :
    folnerDensity (b +ᵥ E) F ≤
      folnerDensity E F +
        ((((-b) +ᵥ (F : Set Λ)) ∆ (F : Set Λ)).ncard : ℝ) / (F.card : ℝ) := by
  rw [folnerDensity_vadd, folnerDensity_def, folnerDensity_def, coe_map_addLeft,
    Finset.card_map, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : E ∩ ((-b) +ᵥ (F : Set Λ)) ⊆
      (E ∩ (F : Set Λ)) ∪ (((-b) +ᵥ (F : Set Λ)) ∆ (F : Set Λ)) := by
    rintro x ⟨hxE, hxF'⟩
    by_cases hxF : x ∈ (F : Set Λ)
    · exact Or.inl ⟨hxE, hxF⟩
    · exact Or.inr (Or.inl ⟨hxF', hxF⟩)
  have hfin_rhs : ((E ∩ (F : Set Λ)) ∪ (((-b) +ᵥ (F : Set Λ)) ∆ (F : Set Λ))).Finite :=
    (F.finite_toSet.subset Set.inter_subset_right).union
      ((F.finite_toSet.vadd_set.sdiff).union F.finite_toSet.sdiff)
  exact_mod_cast (Set.ncard_le_ncard hsub hfin_rhs).trans (Set.ncard_union_le _ _)

/-- Left-translation invariance of upper density along an additive Følner sequence. -/
theorem folnerUpperDensity_vadd {Λ : Type*} [AddGroup Λ] (E : Set Λ) (b : Λ)
    {F : ℕ → Finset Λ} (hF : IsAddFoelnerSeq F) :
    folnerUpperDensity (b +ᵥ E) F = folnerUpperDensity E F := by
  have hle : ∀ (A : Set Λ) (c : Λ), folnerUpperDensity (c +ᵥ A) F ≤ folnerUpperDensity A F :=
    fun A c ↦ limsup_le_limsup_of_le_add_tendsto_zero
      (fun n ↦ folnerDensity_vadd_le_add_symmDiff A c (F n))
      (isCoboundedUnder_folnerDensity (c +ᵥ A) F)
      (isBoundedUnder_folnerDensity A F)
      (hF.tendsto_symmDiff_ncard (-c))
  refine le_antisymm (hle E b) ?_
  simpa only [neg_vadd_vadd] using hle (b +ᵥ E) (-b)

/-- Difference-shift invariance of upper density along an additive Følner sequence in an additive
commutative group. -/
theorem folnerUpperDensity_sub_singleton {Λ : Type*} [AddCommGroup Λ] (E : Set Λ) (b : Λ)
    {F : ℕ → Finset Λ} (hF : IsAddFoelnerSeq F) :
    folnerUpperDensity (E - {b}) F = folnerUpperDensity E F := by
  rw [sub_singleton_eq_neg_vadd_group, folnerUpperDensity_vadd E (-b) hF]

/-- Upper density along a sequence of finite windows is preserved under additive group
isomorphisms. -/
theorem folnerUpperDensity_map_addEquiv {Λ Λ' : Type*} [AddGroup Λ] [AddGroup Λ']
    (e : Λ ≃+ Λ') (E : Set Λ) (F : ℕ → Finset Λ) :
    folnerUpperDensity (e '' E) (fun n ↦ (F n).map e.toEquiv.toEmbedding) =
      folnerUpperDensity E F := by
  simp only [folnerUpperDensity_def, folnerDensity_map_addEquiv]

/-- On $\mathbb{Z}^r$, upper density along shifted symmetric cubes $a_n + F_n$ coincides with
`Dynamics.seqUpperDensity`. -/
theorem folnerUpperDensity_vadd_cubeWindow_eq_seqUpperDensity {r : ℕ} (E : Set (Fin r → ℤ))
    (a : ℕ → Fin r → ℤ) :
    folnerUpperDensity E (fun n ↦ a n +ᵥ cubeWindow r n) = seqUpperDensity E a := by
  simp only [folnerUpperDensity_def, seqUpperDensity_def,
    folnerDensity_vadd_cubeWindow_eq_cubeDensity]

end FolnerDensity

section FolnerUpperBanachDensity

/-- The Følner upper Banach density of a subset $E \subseteq \Lambda$ of an additive group
$\Lambda$:
$$d_{\mathrm{F}}^*(E) = \sup \bigl\{ \overline{d}_F(E) \;\big|\;
  F : \mathbb{N} \to \mathcal{P}_{\mathrm{fin}}(\Lambda) \text{ Følner} \bigr\}.$$ -/
noncomputable def folnerUpperBanachDensity {Λ : Type*} [AddGroup Λ] (E : Set Λ) : ℝ :=
  sSup {d : ℝ | ∃ F : ℕ → Finset Λ, IsAddFoelnerSeq F ∧ d = folnerUpperDensity E F}

lemma folnerUpperBanachDensity_def {Λ : Type*} [AddGroup Λ] (E : Set Λ) :
    folnerUpperBanachDensity E =
      sSup {d : ℝ | ∃ F : ℕ → Finset Λ, IsAddFoelnerSeq F ∧ d = folnerUpperDensity E F} :=
  rfl

lemma bddAbove_folnerUpperDensity_set {Λ : Type*} [AddGroup Λ] (E : Set Λ) :
    BddAbove {d : ℝ | ∃ F : ℕ → Finset Λ, IsAddFoelnerSeq F ∧ d = folnerUpperDensity E F} :=
  ⟨1, by rintro d ⟨F, -, rfl⟩; exact folnerUpperDensity_le_one E F⟩

/-- Følner upper Banach density is nonnegative for every $E \subseteq \Lambda$. -/
theorem folnerUpperBanachDensity_nonneg {Λ : Type*} [AddGroup Λ] (E : Set Λ) :
    0 ≤ folnerUpperBanachDensity E :=
  Real.sSup_nonneg (by rintro d ⟨F, -, rfl⟩; exact folnerUpperDensity_nonneg E F)

/-- Følner upper Banach density is at most $1$ for every $E \subseteq \Lambda$. -/
theorem folnerUpperBanachDensity_le_one {Λ : Type*} [AddGroup Λ] (E : Set Λ) :
    folnerUpperBanachDensity E ≤ 1 :=
  Real.sSup_le (by rintro d ⟨F, -, rfl⟩; exact folnerUpperDensity_le_one E F) zero_le_one

/-- Upper density along any additive Følner sequence is bounded above by the Følner upper Banach
density. -/
theorem folnerUpperDensity_le_folnerUpperBanachDensity {Λ : Type*} [AddGroup Λ] (E : Set Λ)
    {F : ℕ → Finset Λ} (hF : IsAddFoelnerSeq F) :
    folnerUpperDensity E F ≤ folnerUpperBanachDensity E :=
  le_csSup (bddAbove_folnerUpperDensity_set E) ⟨F, hF, rfl⟩

/-- Upper-bound characterization of Følner upper Banach density for nonnegative thresholds
$c \ge 0$ (guarded against groups admitting no Følner sequences). -/
theorem folnerUpperBanachDensity_le_iff {Λ : Type*} [AddGroup Λ] (E : Set Λ) {c : ℝ}
    (hc : 0 ≤ c) :
    folnerUpperBanachDensity E ≤ c ↔
      ∀ F : ℕ → Finset Λ, IsAddFoelnerSeq F → folnerUpperDensity E F ≤ c :=
  ⟨fun h F hF ↦ (folnerUpperDensity_le_folnerUpperBanachDensity E hF).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨F, hF, rfl⟩; exact h F hF) hc⟩

/-- Monotonicity of Følner upper Banach density under set inclusion. -/
theorem folnerUpperBanachDensity_mono {Λ : Type*} [AddGroup Λ] {E₁ E₂ : Set Λ} (h : E₁ ⊆ E₂) :
    folnerUpperBanachDensity E₁ ≤ folnerUpperBanachDensity E₂ :=
  (folnerUpperBanachDensity_le_iff E₁ (folnerUpperBanachDensity_nonneg E₂)).mpr fun F hF ↦
    (folnerUpperDensity_mono h F).trans (folnerUpperDensity_le_folnerUpperBanachDensity E₂ hF)

/-- The empty subset of any additive group has Følner upper Banach density $0$. -/
@[simp, grind =]
theorem folnerUpperBanachDensity_empty {Λ : Type*} [AddGroup Λ] :
    folnerUpperBanachDensity (∅ : Set Λ) = 0 :=
  le_antisymm
    ((folnerUpperBanachDensity_le_iff (∅ : Set Λ) le_rfl).mpr fun F _ ↦ by simp)
    (folnerUpperBanachDensity_nonneg ∅)

/-- Whenever an additive group admits an additive Følner sequence, the full group has Følner upper
Banach density $1$. -/
theorem folnerUpperBanachDensity_univ_of_exists_isAddFoelnerSeq {Λ : Type*} [AddGroup Λ]
    (h : ∃ F : ℕ → Finset Λ, IsAddFoelnerSeq F) :
    folnerUpperBanachDensity (Set.univ : Set Λ) = 1 := by
  obtain ⟨F, hF⟩ := h
  refine le_antisymm (folnerUpperBanachDensity_le_one Set.univ) ?_
  simpa only [folnerUpperDensity_univ hF.nonempty] using
    folnerUpperDensity_le_folnerUpperBanachDensity (Set.univ : Set Λ) hF

/-- Left-translation invariance of Følner upper Banach density:
$d_{\mathrm{F}}^*(b + E) = d_{\mathrm{F}}^*(E)$ for every $b \in \Lambda$. -/
@[simp]
theorem folnerUpperBanachDensity_vadd {Λ : Type*} [AddGroup Λ] (E : Set Λ) (b : Λ) :
    folnerUpperBanachDensity (b +ᵥ E) = folnerUpperBanachDensity E := by
  rw [folnerUpperBanachDensity_def, folnerUpperBanachDensity_def]
  congr 1
  ext d
  exact exists_congr fun F ↦ and_congr_right fun hF ↦ by rw [folnerUpperDensity_vadd E b hF]

/-- Difference-shift invariance of Følner upper Banach density in an additive commutative group:
$d_{\mathrm{F}}^*(E - \{b\}) = d_{\mathrm{F}}^*(E)$ for every $b \in \Lambda$. -/
theorem folnerUpperBanachDensity_sub_singleton {Λ : Type*} [AddCommGroup Λ]
    (E : Set Λ) (b : Λ) :
    folnerUpperBanachDensity (E - {b}) = folnerUpperBanachDensity E := by
  rw [sub_singleton_eq_neg_vadd_group, folnerUpperBanachDensity_vadd]

private lemma folnerUpperBanachDensity_le_map_addEquiv {Λ Λ' : Type*} [AddGroup Λ] [AddGroup Λ']
    (e : Λ ≃+ Λ') (E : Set Λ) :
    folnerUpperBanachDensity E ≤ folnerUpperBanachDensity (e '' E) := by
  refine (folnerUpperBanachDensity_le_iff E (folnerUpperBanachDensity_nonneg _)).mpr fun F hF ↦ ?_
  rw [← folnerUpperDensity_map_addEquiv e E F]
  exact folnerUpperDensity_le_folnerUpperBanachDensity (e '' E) (hF.map_addEquiv e)

/-- Følner upper Banach density is invariant under image by an additive group isomorphism. -/
theorem folnerUpperBanachDensity_map_addEquiv {Λ Λ' : Type*} [AddGroup Λ] [AddGroup Λ']
    (e : Λ ≃+ Λ') (E : Set Λ) :
    folnerUpperBanachDensity (e '' E) = folnerUpperBanachDensity E := by
  refine le_antisymm ?_ (folnerUpperBanachDensity_le_map_addEquiv e E)
  have hback := folnerUpperBanachDensity_le_map_addEquiv e.symm (e '' E)
  rwa [← Set.image_comp, e.symm_comp_self, Set.image_id] at hback

/-- Følner upper Banach density is invariant under preimage by an additive group isomorphism. -/
theorem folnerUpperBanachDensity_preimage_addEquiv {Λ Λ' : Type*} [AddGroup Λ] [AddGroup Λ']
    (e : Λ ≃+ Λ') (E' : Set Λ') :
    folnerUpperBanachDensity (e ⁻¹' E') = folnerUpperBanachDensity E' := by
  rw [← folnerUpperBanachDensity_map_addEquiv e (e ⁻¹' E'), Set.image_preimage_eq E' e.surjective]

/-- Every subset of an additive group with strictly positive Følner upper Banach density is
nonempty. -/
theorem nonempty_of_folnerUpperBanachDensity_pos {Λ : Type*} [AddGroup Λ] {E : Set Λ}
    (hE : 0 < folnerUpperBanachDensity E) : E.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rw [h, folnerUpperBanachDensity_empty] at hE
  exact lt_irrefl 0 hE

end FolnerUpperBanachDensity

section CubeEquivalence

private lemma exists_max_cubeWindow_filter_card {r : ℕ} (E : Set (Fin r → ℤ)) (m : ℕ) :
    ∃ a : Fin r → ℤ, ∀ y : Fin r → ℤ,
      cubeDensity E m y ≤ cubeDensity E m a := by
  classical
  let count : (Fin r → ℤ) → ℕ := fun y ↦ ((cubeWindow r m).filter (fun x ↦ x + y ∈ E)).card
  let T : Finset ℕ := (Finset.range ((cubeWindow r m).card + 1)).filter fun k ↦ ∃ y, count y = k
  have hmem : ∀ y, count y ∈ T := fun y ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)), y, rfl⟩
  have hT_ne : T.Nonempty := ⟨count 0, hmem 0⟩
  obtain ⟨a, ha⟩ := (Finset.mem_filter.mp (T.max'_mem hT_ne)).2
  refine ⟨a, fun y ↦ ?_⟩
  rw [cubeDensity_def, cubeDensity_def]
  refine div_le_div_of_nonneg_right ?_ (card_cubeWindow_pos_real r m).le
  have hle_max : count y ≤ count a := by
    rw [ha]
    exact Finset.le_max' T (count y) (hmem y)
  exact Nat.cast_le.mpr hle_max

private lemma folnerDensity_le_cubeDensity_add_avg_symmDiff {r : ℕ} (E : Set (Fin r → ℤ))
    (m : ℕ) {a : Fin r → ℤ} (ha : ∀ y : Fin r → ℤ, cubeDensity E m y ≤ cubeDensity E m a)
    {K : Finset (Fin r → ℤ)} (hK : K.Nonempty) :
    folnerDensity E K ≤
      cubeDensity E m a +
        (∑ x ∈ cubeWindow r m,
          (((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard : ℝ) / (K.card : ℝ)) /
          ((cubeWindow r m).card : ℝ) := by
  classical
  set Q : Finset (Fin r → ℤ) := cubeWindow r m
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := card_cubeWindow_pos_real r m
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hK.card_pos
  have hmax_nat : ∀ y : Fin r → ℤ,
      (Q.filter (fun x ↦ x + y ∈ E)).card ≤ (Q.filter (fun x ↦ x + a ∈ E)).card := fun y ↦ by
    have hle := ha y
    rw [cubeDensity_def, cubeDensity_def,
      div_le_div_iff_of_pos_right hQ_pos] at hle
    exact Nat.cast_le.mp hle
  have hpt : ∀ x : Fin r → ℤ,
      (E ∩ (K : Set (Fin r → ℤ))).ncard ≤
        (K.filter (fun y ↦ x + y ∈ E)).card +
          ((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard := fun x ↦ by
    have hsub : E ∩ (K : Set (Fin r → ℤ)) ⊆
        (E ∩ (x +ᵥ (K : Set (Fin r → ℤ)))) ∪
          ((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))) := by
      rintro z ⟨hzE, hzK⟩
      by_cases hz' : z ∈ x +ᵥ (K : Set (Fin r → ℤ))
      · exact Or.inl ⟨hzE, hz'⟩
      · exact Or.inr (Or.inr ⟨hzK, hz'⟩)
    have hfin : ((E ∩ (x +ᵥ (K : Set (Fin r → ℤ)))) ∪
        ((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ)))).Finite :=
      ((K.finite_toSet.vadd_set).subset Set.inter_subset_right).union
        ((K.finite_toSet.vadd_set.sdiff).union K.finite_toSet.sdiff)
    have hcard_shift : (E ∩ (x +ᵥ (K : Set (Fin r → ℤ)))).ncard =
        (K.filter (fun y ↦ x + y ∈ E)).card := by
      have himg : E ∩ (x +ᵥ (K : Set (Fin r → ℤ))) =
          (x + ·) '' ((K.filter (fun y ↦ x + y ∈ E) : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_vadd_set, Finset.mem_coe, vadd_eq_add,
          Set.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨hzE, y, hy, hxy⟩ ↦ ⟨y, ⟨hy, hxy ▸ hzE⟩, hxy⟩,
          fun ⟨y, ⟨hy, hxyE⟩, hxy⟩ ↦ ⟨hxy ▸ hxyE, y, hy, hxy⟩⟩
      rw [himg, Set.ncard_image_of_injective _ (add_right_injective x), Set.ncard_coe_finset]
    simpa only [hcard_shift] using (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
  have hnat : Q.card * (E ∩ (K : Set (Fin r → ℤ))).ncard ≤
      K.card * (Q.filter (fun x ↦ x + a ∈ E)).card +
        ∑ x ∈ Q, ((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard := by
    calc Q.card * (E ∩ (K : Set (Fin r → ℤ))).ncard
        = ∑ _x ∈ Q, (E ∩ (K : Set (Fin r → ℤ))).ncard := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ Q, ((K.filter (fun y ↦ x + y ∈ E)).card +
            ((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (∑ x ∈ Q, (K.filter (fun y ↦ x + y ∈ E)).card) +
            ∑ x ∈ Q, ((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard :=
          Finset.sum_add_distrib
      _ = (∑ y ∈ K, (Q.filter (fun x ↦ x + y ∈ E)).card) +
            ∑ x ∈ Q, ((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard := by
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ (∑ _y ∈ K, (Q.filter (fun x ↦ x + a ∈ E)).card) +
            ∑ x ∈ Q, ((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard :=
          Nat.add_le_add_right (Finset.sum_le_sum fun y _ ↦ hmax_nat y) _
      _ = K.card * (Q.filter (fun x ↦ x + a ∈ E)).card +
            ∑ x ∈ Q, ((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard := by
          rw [Finset.sum_const, smul_eq_mul]
  have hreal : (Q.card : ℝ) * ((E ∩ (K : Set (Fin r → ℤ))).ncard : ℝ) ≤
      (K.card : ℝ) * ((Q.filter (fun x ↦ x + a ∈ E)).card : ℝ) +
        ∑ x ∈ Q, (((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard : ℝ) := by
    exact_mod_cast hnat
  have hdiv := div_le_div_of_nonneg_right hreal (mul_pos hQ_pos hK_pos).le
  have hlhs : ((Q.card : ℝ) * ((E ∩ (K : Set (Fin r → ℤ))).ncard : ℝ)) /
      ((Q.card : ℝ) * (K.card : ℝ)) = folnerDensity E K := by
    rw [folnerDensity_def, mul_div_mul_left _ _ hQ_pos.ne']
  have hrhs1 : ((K.card : ℝ) * ((Q.filter (fun x ↦ x + a ∈ E)).card : ℝ)) /
      ((Q.card : ℝ) * (K.card : ℝ)) = cubeDensity E m a := by
    rw [cubeDensity_def, mul_comm (Q.card : ℝ) (K.card : ℝ), mul_div_mul_left _ _ hK_pos.ne']
  have hrhs2 :
      (∑ x ∈ Q, (((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard : ℝ)) /
        ((Q.card : ℝ) * (K.card : ℝ)) =
      (∑ x ∈ Q,
        (((x +ᵥ (K : Set (Fin r → ℤ))) ∆ (K : Set (Fin r → ℤ))).ncard : ℝ) / (K.card : ℝ)) /
        (Q.card : ℝ) := by
    rw [mul_comm (Q.card : ℝ) (K.card : ℝ), ← div_div]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hlhs, add_div, hrhs1, hrhs2] at hdiv
  exact hdiv

/-- **Exact equivalence of Følner and cube-window upper Banach densities on $\mathbb{Z}^r$**:
for every dimension $r \in \mathbb{N}$ and every subset $E \subseteq \mathbb{Z}^r$,
$$d_{\mathrm{F}}^*(E) = d^*(E).$$ -/
theorem folnerUpperBanachDensity_eq_upperBanachDensityZN {r : ℕ} (E : Set (Fin r → ℤ)) :
    folnerUpperBanachDensity E = upperBanachDensityZN E := by
  refine le_antisymm ?_ ?_
  · refine (folnerUpperBanachDensity_le_iff E (upperBanachDensityZN_nonneg E)).mpr fun F hF ↦ ?_
    choose a ha using fun m ↦ exists_max_cubeWindow_filter_card E m
    have hle_m : ∀ m : ℕ, folnerUpperDensity E F ≤ cubeDensity E m (a m) := fun m ↦ by
      have havg_tendsto :
          Filter.Tendsto
            (fun N ↦ (∑ x ∈ cubeWindow r m,
              (((x +ᵥ (F N : Set (Fin r → ℤ))) ∆ (F N : Set (Fin r → ℤ))).ncard : ℝ) /
                ((F N).card : ℝ)) / ((cubeWindow r m).card : ℝ))
            Filter.atTop (𝓝 0) := by
        have hsum :
            Filter.Tendsto
              (fun N ↦ ∑ x ∈ cubeWindow r m,
                (((x +ᵥ (F N : Set (Fin r → ℤ))) ∆ (F N : Set (Fin r → ℤ))).ncard : ℝ) /
                  ((F N).card : ℝ))
              Filter.atTop (𝓝 0) :=
          tendsto_finset_sum_zero (cubeWindow r m) fun x _ ↦ hF.tendsto_symmDiff_ncard x
        simpa only [zero_div] using hsum.div_const ((cubeWindow r m).card : ℝ)
      have hconst : Filter.limsup (fun _ : ℕ ↦ cubeDensity E m (a m)) Filter.atTop =
          cubeDensity E m (a m) :=
        tendsto_const_nhds.limsup_eq
      rw [← hconst]
      exact limsup_le_limsup_of_le_add_tendsto_zero
        (fun N ↦ folnerDensity_le_cubeDensity_add_avg_symmDiff E m (ha m) (hF.nonempty N))
        (isCoboundedUnder_folnerDensity E F)
        tendsto_const_nhds.isBoundedUnder_le
        havg_tendsto
    have hseq : folnerUpperDensity E F ≤ seqUpperDensity E a :=
      Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall hle_m)
        (isBoundedUnder_cubeDensity E a)
    exact hseq.trans (seqUpperDensity_le_upperBanachDensityZN E a)
  · refine (upperBanachDensityZN_le_iff E).mpr fun a ↦ ?_
    rw [← folnerUpperDensity_vadd_cubeWindow_eq_seqUpperDensity E a]
    exact folnerUpperDensity_le_folnerUpperBanachDensity E (isAddFoelnerSeq_vadd_cubeWindow r a)

/-- Every finitely generated free abelian group admits an additive Følner sequence, obtained by
transporting symmetric integer cube windows along a $\mathbb{Z}$-basis. -/
theorem exists_isAddFoelnerSeq_of_free_finite {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    ∃ F : ℕ → Finset Λ, IsAddFoelnerSeq F := by
  let b := (Module.Free.chooseBasis ℤ Λ).reindex
    (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ Λ))
  let e : (Fin (Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ)) → ℤ) ≃+ Λ :=
    b.equivFun.symm.toAddEquiv
  exact ⟨fun n ↦ (cubeWindow _ n).map e.toEquiv.toEmbedding,
    (isAddFoelnerSeq_cubeWindow _).map_addEquiv e⟩

/-- The full lattice of every finitely generated free abelian group has Følner upper Banach
density $1$. -/
theorem folnerUpperBanachDensity_univ_of_free_finite {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    folnerUpperBanachDensity (Set.univ : Set Λ) = 1 :=
  folnerUpperBanachDensity_univ_of_exists_isAddFoelnerSeq exists_isAddFoelnerSeq_of_free_finite

end CubeEquivalence

section SeparationWitnesses

/-- Negative Følner witness: on any nontrivial additive group, the constant singleton sequence
$F_n = \{0\}$ fails to be an additive Følner sequence. -/
theorem not_isAddFoelnerSeq_singleton_zero {Λ : Type*} [AddGroup Λ] [Nontrivial Λ] :
    ¬ IsAddFoelnerSeq (fun _ : ℕ ↦ ({(0 : Λ)} : Finset Λ)) := by
  intro hF
  obtain ⟨g, hg⟩ := exists_ne (0 : Λ)
  have hlim := hF.tendsto_symmDiff_ncard g
  have hconst :
      (fun _ : ℕ ↦ (((g +ᵥ (({(0 : Λ)} : Finset Λ) : Set Λ)) ∆
          (({(0 : Λ)} : Finset Λ) : Set Λ)).ncard : ℝ) / (({(0 : Λ)} : Finset Λ).card : ℝ)) =
      fun _ : ℕ ↦ (2 : ℝ) := by
    funext _
    have hsd : (g +ᵥ ({(0 : Λ)} : Set Λ)) ∆ ({(0 : Λ)} : Set Λ) = ({g, 0} : Set Λ) := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_vadd_set, Set.mem_singleton_iff, vadd_eq_add,
        exists_eq_left, add_zero, Set.mem_insert_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, hg⟩
        · exact Or.inr ⟨rfl, hg⟩
    rw [Finset.coe_singleton, hsd, Set.ncard_pair hg, Finset.card_singleton]
    norm_num
  rw [hconst] at hlim
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h20

/-- Extremal zero-density witness: for $r \ge 1$, the singleton $\{0\} \subset \mathbb{Z}^r$ has
Følner upper Banach density $0$. -/
theorem folnerUpperBanachDensity_singleton_zero {r : ℕ} (hr : 0 < r) :
    folnerUpperBanachDensity ({(0 : Fin r → ℤ)} : Set (Fin r → ℤ)) = 0 := by
  rw [folnerUpperBanachDensity_eq_upperBanachDensityZN, upperBanachDensityZN_singleton_zero hr]

/-- Intermediate-density witness: for $r \ge 1$, the even-coordinate lattice
$(2\mathbb{Z})^r \subset \mathbb{Z}^r$ has strictly intermediate Følner upper Banach density
$0 < d_{\mathrm{F}}^*((2\mathbb{Z})^r) < 1$. -/
theorem folnerUpperBanachDensity_evenCoordSet_pos_and_lt_one {r : ℕ} (hr : 0 < r) :
    0 < folnerUpperBanachDensity (evenCoordSet r) ∧
      folnerUpperBanachDensity (evenCoordSet r) < 1 := by
  rw [folnerUpperBanachDensity_eq_upperBanachDensityZN]
  exact ⟨upperBanachDensityZN_evenCoordSet_pos r, upperBanachDensityZN_evenCoordSet_lt_one hr⟩

/-- Combined non-vacuity and separation witnesses on the nontrivial lattice $\mathbb{Z}^2$:
cube windows form a Følner sequence, constant singletons $\{0\}$ do not, and $\mathbb{Z}^2$,
$\{0\}$, and $(2\mathbb{Z})^2$ attain densities $1$, $0$, and strictly between $0$ and $1$. -/
theorem exists_folner_separation_witnesses_fin2 :
    Nontrivial (Fin 2 → ℤ) ∧
      IsAddFoelnerSeq (cubeWindow 2) ∧
      ¬ IsAddFoelnerSeq (fun _ : ℕ ↦ ({(0 : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ))) ∧
      folnerUpperBanachDensity (Set.univ : Set (Fin 2 → ℤ)) = 1 ∧
      folnerUpperBanachDensity ({(0 : Fin 2 → ℤ)} : Set (Fin 2 → ℤ)) = 0 ∧
      0 < folnerUpperBanachDensity (evenCoordSet 2) ∧
      folnerUpperBanachDensity (evenCoordSet 2) < 1 := by
  have heven := folnerUpperBanachDensity_evenCoordSet_pos_and_lt_one (r := 2) (by decide)
  exact ⟨inferInstance, isAddFoelnerSeq_cubeWindow 2,
    not_isAddFoelnerSeq_singleton_zero (Λ := Fin 2 → ℤ),
    folnerUpperBanachDensity_univ_of_free_finite,
    folnerUpperBanachDensity_singleton_zero (r := 2) (by decide),
    heven.1, heven.2⟩

end SeparationWitnesses

end Dynamics
