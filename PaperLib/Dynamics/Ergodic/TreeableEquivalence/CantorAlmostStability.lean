module

public import PaperLib.Dynamics.Ergodic.TreeableEquivalence.AlmostStability
public import Mathlib.Probability.ProductMeasure

import PaperLib.SetTheory.Descriptive.BorelGraph

/-!
# Cantor-Space Bernoulli Measures and Non-Smooth PMP Almost-Stability Witnesses

Constructs the uniform `(1/2, 1/2)`-Bernoulli probability measure
`PaperLib.Setoid.uniformCantorMeasure` on Cantor space `ℕ → Bool` and product measure
`PaperLib.Setoid.cantorBoolMeasure` on `(ℕ → Bool) × Bool`, proves measure preservation for
`TauCeti.eZero` and the finite-index pair `E₀ × Δ_Bool ≤ E₀ × ⊤_Bool`, proves treeability of
both relations, and proves that over non-smooth countable Borel equivalence relations the Cayley
finite-subset bundle fails vertex quasi-periodicity while admitting a Borel tree bundle with
quasi-periodic edge bundle, under standard Lean axioms.

## Main declarations

- `PaperLib.Setoid.uniformCantorMeasure`,
  `PaperLib.Setoid.isMeasurePreserving_eZero_uniformCantorMeasure`:
  uniform Bernoulli product probability measure on `ℕ → Bool` and `E₀`-invariance.
- `PaperLib.Setoid.cantorBoolMeasure`,
  `PaperLib.Setoid.isMeasurePreserving_eZero_prod_bot_cantorBoolMeasure`,
  `PaperLib.Setoid.isMeasurePreserving_eZero_prod_fst_cantorBoolMeasure`,
  `PaperLib.Setoid.isTreeableBorel_eZero_prod_bot`,
  `PaperLib.Setoid.isTreeableBorel_eZero_prod_fst`:
  non-smooth pmp index-2 treeable subrelation witnesses on `(ℕ → Bool) × Bool`.
- `PaperLib.Setoid.not_isQuasiPeriodic_finiteSubsets_cayleyBundle`,
  `PaperLib.Setoid.exists_treeBundle_quasiPeriodic_edge_finiteSubsets_cayleyBundle`:
  Cayley finite-subset almost-stability results (vertex non-quasi-periodicity vs.
  edge-quasi-periodic Borel tree bundle).

## References

- D. Gaboriau, "Coût des relations d'équivalence et des groupes", *Inventiones mathematicae*,
  2000, DOI `10.1007/s002229900019`.
- S. Jackson, A. S. Kechris, and A. Louveau, "Countable Borel equivalence relations",
  *Journal of Mathematical Logic*, 2002, DOI `10.1142/s0219061302000138`.
- A. S. Kechris and B. D. Miller, *Topics in Orbit Equivalence*, Springer, 2004,
  DOI `10.1007/b99421`.
- A. S. Kechris, *Global Aspects of Ergodic Group Actions*, American Mathematical Society, 2010,
  DOI `10.1090/surv/160`.
-/

public section

open Descriptive Filter Function MeasureTheory Set
open scoped ENNReal symmDiff

universe u

namespace PaperLib.Setoid

open _root_.Setoid

private noncomputable def halfBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance instIsProbabilityMeasureHalfBoolMeasure :
    IsProbabilityMeasure halfBoolMeasure where
  measure_univ := by
    rw [halfBoolMeasure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma map_perm_halfBoolMeasure (π : Equiv.Perm Bool) :
    halfBoolMeasure.map π = halfBoolMeasure := by
  ext s _
  rw [Measure.map_apply (measurable_of_countable π) MeasurableSet.of_discrete, halfBoolMeasure,
    smul_apply, smul_apply, add_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  cases hπf : π false <;> cases hπt : π true
  · exact (Bool.false_ne_true (π.injective (hπf.trans hπt.symm))).elim
  · by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
      simp [Set.mem_preimage, hπf, hπt, hf, ht]
  · by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
      simp [Set.mem_preimage, hπf, hπt, hf, ht, add_comm]
  · exact (Bool.false_ne_true (π.injective (hπf.trans hπt.symm))).elim

/-- Uniform `(1/2, 1/2)`-Bernoulli product probability measure on Cantor space `ℕ → Bool`. -/
noncomputable def uniformCantorMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

lemma uniformCantorMeasure_def :
    uniformCantorMeasure = Measure.infinitePi fun _ : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) := by rfl

/-- `PaperLib.Setoid.uniformCantorMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureUniformCantorMeasure :
    IsProbabilityMeasure uniformCantorMeasure := by
  change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ halfBoolMeasure); infer_instance

@[ext] private structure FinXorSeq where
  toFun : ℕ → Bool
  finite_support : {n : ℕ | toFun n = true}.Finite

private instance : Group FinXorSeq where
  mul a b := ⟨fun n ↦ Bool.xor (a.toFun n) (b.toFun n),
    (a.finite_support.union b.finite_support).subset fun n hn ↦ by
      change Bool.xor (a.toFun n) (b.toFun n) = true at hn
      cases ha : a.toFun n <;> cases hb : b.toFun n <;> simp_all⟩
  mul_assoc a b c := by ext n; exact Bool.xor_assoc (a.toFun n) (b.toFun n) (c.toFun n)
  one := ⟨fun _ ↦ false, by simp⟩
  one_mul a := by ext n; exact Bool.false_xor (a.toFun n)
  mul_one a := by ext n; exact Bool.xor_false (a.toFun n)
  inv a := a
  inv_mul_cancel a := by ext n; exact Bool.xor_self (a.toFun n)

private instance : Countable FinXorSeq := by
  classical
  refine Injective.countable (f := fun g : FinXorSeq ↦ g.finite_support.toFinset) fun a b hab ↦ ?_
  ext n
  have hn : n ∈ a.finite_support.toFinset ↔ n ∈ b.finite_support.toFinset :=
    iff_of_eq (congrArg (n ∈ ·) hab)
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
  cases ha : a.toFun n <;> cases hb : b.toFun n <;> simp_all

private instance : MulAction FinXorSeq (ℕ → Bool) where
  smul g x n := Bool.xor (g.toFun n) (x n)
  one_smul x := funext fun n ↦ Bool.false_xor (x n)
  mul_smul g₁ g₂ x := funext fun n ↦ Bool.xor_assoc (g₁.toFun n) (g₂.toFun n) (x n)

private instance : MeasurableConstSMul FinXorSeq (ℕ → Bool) where
  measurable_const_smul g := measurable_pi_iff.mpr fun n ↦
    (measurable_of_countable (fun b : Bool ↦ Bool.xor (g.toFun n) b)).comp (measurable_pi_apply n)

private lemma map_smul_uniformCantorMeasure (g : FinXorSeq) :
    uniformCantorMeasure.map (fun x : ℕ → Bool ↦ g • x) = uniformCantorMeasure := by
  let permAt : ℕ → Equiv.Perm Bool := fun n ↦
    if g.toFun n then Equiv.swap false true else Equiv.refl Bool
  have hfun : (fun (x : ℕ → Bool) (n : ℕ) ↦ Bool.xor (g.toFun n) (x n)) =
      fun x n ↦ permAt n (x n) := by
    funext x n; dsimp only [permAt]; cases g.toFun n <;> cases x n <;> rfl
  change (Measure.infinitePi fun _ : ℕ ↦ halfBoolMeasure).map
      (fun x n ↦ Bool.xor (g.toFun n) (x n)) = Measure.infinitePi fun _ : ℕ ↦ halfBoolMeasure
  rw [hfun, Measure.infinitePi_map_pi (fun _ : ℕ ↦ halfBoolMeasure)
    (fun n ↦ measurable_of_countable (permAt n))]
  simp_rw [map_perm_halfBoolMeasure]

private instance : SMulInvariantMeasure FinXorSeq (ℕ → Bool) uniformCantorMeasure where
  measure_preimage_smul g A hA := by
    rw [← Measure.map_apply (measurable_const_smul g) hA, map_smul_uniformCantorMeasure]

private lemma eZero_eq_orbitRel_finXorSeq :
    TauCeti.eZero = MulAction.orbitRel FinXorSeq (ℕ → Bool) := by
  ext x y; rw [TauCeti.eZero_iff_finite, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun hfin ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · refine ⟨⟨fun n ↦ Bool.xor (x n) (y n), hfin.subset fun n hn ↦ by
      change Bool.xor (x n) (y n) = true at hn
      cases hx : x n <;> cases hy : y n <;> simp_all⟩, funext fun n ↦ ?_⟩
    change Bool.xor (Bool.xor (x n) (y n)) (y n) = x n; cases x n <;> cases y n <;> rfl
  · subst hg; refine g.finite_support.subset fun n hn ↦ ?_
    change Bool.xor (g.toFun n) (y n) ≠ y n at hn
    cases hg : g.toFun n <;> cases hy : y n <;> simp_all

/-- Eventual equality `TauCeti.eZero` on `ℕ → Bool` preserves
`PaperLib.Setoid.uniformCantorMeasure`. -/
theorem isMeasurePreserving_eZero_uniformCantorMeasure :
    TauCeti.eZero.IsMeasurePreserving uniformCantorMeasure := by
  rw [eZero_eq_orbitRel_finXorSeq]
  exact _root_.Setoid.isMeasurePreserving_orbitRel uniformCantorMeasure

section PmpAndCayleyWitnesses
/-- Product probability measure `ν = μ ⊗ (1/2)(δ_false + δ_true)` on `(ℕ → Bool) × Bool`. -/
noncomputable def cantorBoolMeasure : Measure ((ℕ → Bool) × Bool) :=
  uniformCantorMeasure.prod ((2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true))

lemma cantorBoolMeasure_def :
    cantorBoolMeasure = uniformCantorMeasure.prod
      ((2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)) := by rfl

/-- `PaperLib.Setoid.cantorBoolMeasure` is a probability measure on `(ℕ → Bool) × Bool`. -/
instance instIsProbabilityMeasureCantorBoolMeasure :
    IsProbabilityMeasure cantorBoolMeasure := by
  change IsProbabilityMeasure (uniformCantorMeasure.prod halfBoolMeasure)
  infer_instance

private instance : MulAction (FinXorSeq × Equiv.Perm Bool) ((ℕ → Bool) × Bool) where
  smul g p := (g.1 • p.1, g.2 p.2)
  one_smul p := Prod.ext (one_smul _ p.1) rfl
  mul_smul g₁ g₂ p := Prod.ext (mul_smul g₁.1 g₂.1 p.1) rfl

private instance : MeasurableConstSMul (FinXorSeq × Equiv.Perm Bool)
    ((ℕ → Bool) × Bool) where
  measurable_const_smul g :=
    ((measurable_const_smul g.1).comp measurable_fst).prodMk
      ((measurable_of_countable (g.2 : Bool → Bool)).comp measurable_snd)

private instance : SMulInvariantMeasure (FinXorSeq × Equiv.Perm Bool)
    ((ℕ → Bool) × Bool) cantorBoolMeasure where
  measure_preimage_smul g A hA := by
    have hmp₁ : MeasurePreserving (fun x : ℕ → Bool ↦ g.1 • x)
        uniformCantorMeasure uniformCantorMeasure :=
      ⟨measurable_const_smul g.1, map_smul_uniformCantorMeasure g.1⟩
    have hmp₂ : MeasurePreserving (g.2 : Bool → Bool)
        halfBoolMeasure halfBoolMeasure :=
      ⟨measurable_of_countable g.2, map_perm_halfBoolMeasure g.2⟩
    exact (hmp₁.prod hmp₂).measure_preimage hA.nullMeasurableSet

/-- The index-2 extension `_root_.Setoid.comap Prod.fst TauCeti.eZero` on `(ℕ → Bool) × Bool`
preserves `PaperLib.Setoid.cantorBoolMeasure`. -/
theorem isMeasurePreserving_eZero_prod_fst_cantorBoolMeasure :
    (_root_.Setoid.comap Prod.fst TauCeti.eZero :
      Setoid ((ℕ → Bool) × Bool)).IsMeasurePreserving cantorBoolMeasure := by
  have heq : (_root_.Setoid.comap Prod.fst TauCeti.eZero : Setoid ((ℕ → Bool) × Bool)) =
      MulAction.orbitRel (FinXorSeq × Equiv.Perm Bool) ((ℕ → Bool) × Bool) := by
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; change TauCeti.eZero x₁ x₂ ↔ _
    rw [eZero_eq_orbitRel_finXorSeq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨(g, Equiv.swap b₂ b₁), Prod.ext hg (Equiv.swap_apply_left b₂ b₁)⟩,
      fun ⟨g, hg⟩ ↦ ⟨g.1, (Prod.ext_iff.mp hg).1⟩⟩
  rw [heq]; exact isMeasurePreserving_orbitRel cantorBoolMeasure

/-- The product relation `E₀ × Δ_Bool` on `(ℕ → Bool) × Bool` preserves
`PaperLib.Setoid.cantorBoolMeasure`. -/
theorem isMeasurePreserving_eZero_prod_bot_cantorBoolMeasure :
    (_root_.Setoid.comap Prod.fst TauCeti.eZero ⊓
      _root_.Setoid.comap Prod.snd (⊥ : Setoid Bool) :
      Setoid ((ℕ → Bool) × Bool)).IsMeasurePreserving cantorBoolMeasure :=
  IsMeasurePreserving.mono isMeasurePreserving_eZero_prod_fst_cantorBoolMeasure
    hasFiniteIndex_eZero_pair.le

/-- The index-2 extension `_root_.Setoid.comap Prod.fst TauCeti.eZero` on `(ℕ → Bool) × Bool` is
treeable Borel. -/
theorem isTreeableBorel_eZero_prod_fst :
    IsTreeableBorel (_root_.Setoid.comap Prod.fst TauCeti.eZero : Setoid ((ℕ → Bool) × Bool)) :=
  BorelReducible.isTreeableBorel isCountableBorel_eZero_prod_fst
    (borelReducible_comap measurable_fst TauCeti.eZero) isTreeableBorel_eZero

/-- The product relation `E₀ × Δ_Bool` on `(ℕ → Bool) × Bool` is treeable Borel. -/
theorem isTreeableBorel_eZero_prod_bot :
    IsTreeableBorel (_root_.Setoid.comap Prod.fst TauCeti.eZero ⊓
      _root_.Setoid.comap Prod.snd (⊥ : Setoid Bool) : Setoid ((ℕ → Bool) × Bool)) := by
  let interleave : (ℕ → Bool) × Bool → ℕ → Bool :=
    fun p n ↦ if n % 2 = 0 then p.2 else p.1 (n / 2)
  have hinter_meas : Measurable interleave := measurable_pi_iff.mpr fun n ↦ by
    dsimp only [interleave]; by_cases hn : n % 2 = 0 <;> simp only [hn, ↓reduceIte]
    exacts [measurable_snd, (measurable_pi_apply (n / 2)).comp measurable_fst]
  have hred : (_root_.Setoid.comap Prod.fst TauCeti.eZero ⊓
      _root_.Setoid.comap Prod.snd (⊥ : Setoid Bool)).BorelReducible TauCeti.eZero := by
    refine borelReducible_iff.mpr ⟨interleave, hinter_meas, fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ ↦ ?_⟩
    change (TauCeti.eZero x₁ x₂ ∧ b₁ = b₂) ↔
      TauCeti.eZero (interleave (x₁, b₁)) (interleave (x₂, b₂))
    rw [TauCeti.eZero_iff, TauCeti.eZero_iff, eventually_atTop, eventually_atTop]
    refine ⟨fun ⟨⟨N, hN⟩, hb⟩ ↦ ⟨2 * N, fun n hn ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ⟨⟨M, fun k hk ↦ ?_⟩, ?_⟩⟩
    · dsimp only [interleave]; split_ifs with hmod
      · exact hb
      · exact hN (n / 2) (by omega)
    · have hodd := hM (2 * k + 1) (by omega)
      simpa [interleave, show ¬ (2 * k + 1) % 2 = 0 by omega,
        show (2 * k + 1) / 2 = k by omega] using hodd
    · simpa [interleave, show (2 * M) % 2 = 0 by omega] using hM (2 * M) (by omega)
  exact BorelReducible.isTreeableBorel isCountableBorel_eZero_prod_bot hred isTreeableBorel_eZero

private lemma maxErase_isTree {Z : Type*} [LinearOrder Z] {P : Z → Prop} :
    let C := {s : Finset Z // ∀ z ∈ s, P z}
    let par : ∀ s : C, s.1.Nonempty → C := fun s hs ↦
      ⟨s.1.erase (s.1.max' hs), fun z hz ↦ s.2 z (Finset.mem_of_mem_erase hz)⟩
    (SimpleGraph.fromRel fun s t : C ↦
      (∃ hs : s.1.Nonempty, t = par s hs) ∨ (∃ ht : t.1.Nonempty, s = par t ht)).IsTree := by
  intro C par
  let H := SimpleGraph.fromRel fun s t : C ↦
    (∃ hs : s.1.Nonempty, t = par s hs) ∨ (∃ ht : t.1.Nonempty, s = par t ht)
  have hadj_iff : ∀ s t : C, H.Adj s t ↔
      (∃ hs : s.1.Nonempty, t = par s hs) ∨ (∃ ht : t.1.Nonempty, s = par t ht) := fun s t ↦ by
    simp only [H, SimpleGraph.fromRel_adj]
    refine ⟨fun ⟨_, h⟩ ↦ by rcases h with h | h; exacts [h, Or.symm h], fun h ↦ ⟨?_, Or.inl h⟩⟩
    rintro rfl
    have ⟨hs, hseq⟩ : ∃ hs : s.1.Nonempty, s = par s hs := by rcases h with h | h <;> exact h
    have hcard := congrArg (fun x : C ↦ x.1.card) hseq
    have hpos : 0 < s.1.card := Finset.card_pos.mpr hs
    dsimp only [par] at hcard
    rw [Finset.card_erase_of_mem (Finset.max'_mem s.1 hs)] at hcard; omega
  let root : C := ⟨∅, by simp⟩; have : Nonempty C := ⟨root⟩
  have hreach_root : ∀ s : C, H.Reachable s root := by
    suffices ∀ n : ℕ, ∀ s : C, s.1.card = n → H.Reachable s root from fun s ↦ this _ s rfl
    intro n; induction n with
    | zero =>
      intro s hs0; have hsr : s = root := Subtype.ext (Finset.card_eq_zero.mp hs0); rw [hsr]
    | succ n ih =>
      intro s hsn; have hs : s.1.Nonempty := Finset.card_pos.mp (by omega)
      have hp_card : (par s hs).1.card = n := by
        dsimp only [par]; rw [Finset.card_erase_of_mem (Finset.max'_mem s.1 hs), hsn]; rfl
      exact ((hadj_iff s (par s hs)).mpr (Or.inl ⟨hs, rfl⟩)).reachable.trans (ih (par s hs) hp_card)
  refine ⟨⟨fun s t ↦ (hreach_root s).trans (hreach_root t).symm⟩, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  have hbridge : ∀ (s : C) (hs : s.1.Nonempty), H.IsBridge s(s, par s hs) := by
    intro s hs; rw [SimpleGraph.isBridge_iff]; intro hreach; obtain ⟨w⟩ := hreach
    let z₀ : Z := s.1.max' hs
    let Sub : Set C := {c : C | s.1 ⊆ c.1 ∧ ∀ x ∈ c.1, x ∉ s.1 → z₀ < x}
    have hstep_sub : ∀ {a : C} (ha : a.1.Nonempty), a ≠ s → (a ∈ Sub ↔ par a ha ∈ Sub) := by
      intro a ha hne_as; let m : Z := a.1.max' ha
      refine ⟨fun ⟨hsub, hgt⟩ ↦ ?_, fun ⟨hsub, hgt⟩ ↦ ?_⟩
      · have hex : ∃ x₁ ∈ a.1, x₁ ∉ s.1 := by
          by_contra hno; push Not at hno
          exact hne_as (Subtype.ext (Finset.Subset.antisymm hno hsub))
        obtain ⟨x₁, hx₁a, hx₁s⟩ := hex
        have hz₀_lt_m : z₀ < m := lt_of_lt_of_le (hgt x₁ hx₁a hx₁s) (Finset.le_max' a.1 x₁ hx₁a)
        have hm_nots : m ∉ s.1 := fun hms ↦ not_lt_of_ge (Finset.le_max' s.1 m hms) hz₀_lt_m
        exact ⟨fun y hys ↦ Finset.mem_erase.mpr
            ⟨fun hym ↦ hm_nots (by change a.1.max' ha ∈ s.1; rwa [← hym]), hsub hys⟩,
          fun x hxp hxs ↦ hgt x (Finset.mem_of_mem_erase hxp) hxs⟩
      · have hz₀_p : z₀ ∈ (par a ha).1 := hsub (Finset.max'_mem s.1 hs)
        have hz₀_lt_m : z₀ < m := lt_of_le_of_ne
          (Finset.le_max' a.1 z₀ (Finset.mem_of_mem_erase hz₀_p)) (Finset.mem_erase.mp hz₀_p).1
        exact ⟨hsub.trans (Finset.erase_subset m a.1), fun x hxa hxs ↦
          if hxm : x = m then hxm ▸ hz₀_lt_m else hgt x (Finset.mem_erase.mpr ⟨hxm, hxa⟩) hxs⟩
    have hwalk_sub : ∀ {u v : C},
        (H.deleteEdges {s(s, par s hs)}).Walk u v → (u ∈ Sub ↔ v ∈ Sub) := by
      intro u v p; induction p with
      | nil => exact Iff.rfl
      | @cons a b _ hadj_del _ ih =>
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj_del
        refine (?_ : a ∈ Sub ↔ b ∈ Sub).trans ih
        rcases (hadj_iff a b).mp hadj_del.1 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
        · exact hstep_sub ha fun has ↦ hadj_del.2 (by subst has; congr)
        · exact (hstep_sub hb fun hbs ↦
            hadj_del.2 (by subst hbs; exact Sym2.eq_swap.trans (by congr))).symm
    have hp_mem : par s hs ∈ Sub :=
      (hwalk_sub w).mp ⟨Finset.Subset.rfl, fun _ hx hnot ↦ (hnot hx).elim⟩
    exact (Finset.mem_erase.mp (hp_mem.1 (Finset.max'_mem s.1 hs))).1 rfl
  intro u v huv; rcases (hadj_iff u v).mp huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact hbridge u hu
  · rw [Sym2.eq_swap]; exact hbridge v hv

private def cayleyFiniteBundle {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z]
    {Q : Setoid Z} (hQ : Q.IsCountableBorel) : BorelBundle.{u, u} Q :=
  (cayleyBundle hQ.isBorel).stableAlmostEqBundle hQ.isBorel (isCountable_cayleyBundle hQ)
    ((cayleyBundle hQ.isBorel).isStableAlmostEqClass_finiteSubsets hQ.isBorel
      (isCountable_cayleyBundle hQ))

/-- Over non-smooth countable Borel `Q`, the Cayley finite-subset bundle is not quasi-periodic. -/
theorem not_isQuasiPeriodic_finiteSubsets_cayleyBundle {Z : Type u} [MeasurableSpace Z]
    [StandardBorelSpace Z] {Q : Setoid Z} (hQ : Q.IsCountableBorel) (hns : ¬ Q.IsSmooth) :
    ¬ ((cayleyBundle hQ.isBorel).stableAlmostEqBundle hQ.isBorel (isCountable_cayleyBundle hQ)
        ((cayleyBundle hQ.isBorel).isStableAlmostEqClass_finiteSubsets hQ.isBorel
          (isCountable_cayleyBundle hQ))).IsQuasiPeriodic := by
  let E₁ := cayleyBundle hQ.isBorel; let V₁ := cayleyFiniteBundle hQ
  change ¬ V₁.IsQuasiPeriodic; intro hqp
  let empSec : Z → V₁.Carrier := fun z ↦ ⟨BorelBundle.PowerCarrier.mk z ∅, Set.finite_empty⟩
  have hred : Q.BorelReducible V₁.orbitSetoid := by
    refine borelReducible_iff.mpr ⟨empSec, E₁.measurable_mk_empty.subtype_mk, fun z₁ z₂ ↦
      ⟨fun h ↦ ⟨h, Subtype.ext ?_⟩, BorelBundle.rel_proj_of_orbitSetoid⟩⟩
    let p₀ : E₁.PowerCarrier := BorelBundle.PowerCarrier.mk z₂ ∅
    change E₁.powerAct p₀ h = BorelBundle.PowerCarrier.mk z₁ ∅
    rw [E₁.powerAct_eq_mk_image p₀ h]; simp [p₀]
  exact hns (hred.isSmooth ((V₁.isSmooth_orbitSetoid_iff_isQuasiPeriodic hQ).mpr hqp))

/-- Over any countable Borel `Q`, the Cayley finite-subset bundle is the vertex bundle of a Borel
`Q`-tree bundle with quasi-periodic edge bundle. -/
theorem exists_treeBundle_quasiPeriodic_edge_finiteSubsets_cayleyBundle {Z : Type u}
    [MeasurableSpace Z] [StandardBorelSpace Z] {Q : Setoid Z} (hQ : Q.IsCountableBorel) :
    let E₁ := cayleyBundle hQ.isBorel; let hE₁ := isCountable_cayleyBundle hQ
    let hA₁ := E₁.isStableAlmostEqClass_finiteSubsets hQ.isBorel hE₁
    ∃ T : BorelGraphBundle.{u, u} Q, T.vert = E₁.stableAlmostEqBundle hQ.isBorel hE₁ hA₁ ∧
      T.IsTreeBundle ∧ T.edge.IsQuasiPeriodic := by
  classical
  intro E₁ hE₁ hA₁; let V₁ : BorelBundle.{u, u} Q := cayleyFiniteBundle hQ
  change ∃ T : BorelGraphBundle.{u, u} Q, T.vert = V₁ ∧ T.IsTreeBundle ∧ T.edge.IsQuasiPeriodic
  obtain ⟨g, hg0, hg_meas, hg_iff⟩ := hQ.exists_measurable_generators_id
  let sndCoord : E₁.Carrier → Z := fun r ↦ r.1.2
  have hinj_fib : ∀ {y : Z}, Injective (fun e : E₁.Fiber y ↦ sndCoord e.1) :=
    fun {_} e₁ e₂ h ↦ Subtype.ext (Subtype.ext (Prod.ext (e₁.2.trans e₂.2.symm) h))
  let baseSet : V₁.Carrier → Set Z :=
    fun w ↦ (fun e : E₁.Fiber w.1.base ↦ sndCoord e.1) '' w.1.subset
  have hbaseSet_fin : ∀ w : V₁.Carrier, (baseSet w).Finite := fun w ↦ w.2.image _
  have hbaseSet_rel : ∀ (w : V₁.Carrier) {z : Z}, z ∈ baseSet w → Q (V₁.proj w) z := by
    rintro w _ ⟨e, _, rfl⟩; have hp : e.1.1.1 = V₁.proj w := e.2
    have hr : Q e.1.1.1 (sndCoord e.1) := e.1.2; exact hp ▸ hr
  have hbaseSet_act : ∀ {y : Z} (w : V₁.Carrier) (h : Q y (V₁.proj w)),
      baseSet (V₁.act w h) = baseSet w := by
    intro y w h; let pw : E₁.PowerCarrier := w.1
    have hp_eq : (V₁.act w h).1 = E₁.powerAct pw h := rfl
    change (fun e : E₁.Fiber (V₁.act w h).1.base ↦ sndCoord e.1) '' (V₁.act w h).1.subset =
      (fun e : E₁.Fiber pw.base ↦ sndCoord e.1) '' pw.subset
    rw [hp_eq, E₁.powerAct_eq_mk_image pw h]
    dsimp only [BorelBundle.PowerCarrier.base_mk, BorelBundle.PowerCarrier.subset_mk]
    rw [Set.image_image]; rfl
  have hbaseSet_inj : ∀ {w₁ w₂ : V₁.Carrier},
      V₁.proj w₁ = V₁.proj w₂ → baseSet w₁ = baseSet w₂ → w₁ = w₂ := by
    intro w₁ w₂ hp hset; apply Subtype.ext; refine BorelBundle.PowerCarrier.ext hp fun e ↦ ?_
    have h1 : e ∈ w₁.1.subset ↔ sndCoord e.1 ∈ baseSet w₁ := hinj_fib.mem_set_image.symm
    have h2 : (⟨e.1, e.2.trans hp⟩ : E₁.Fiber w₂.1.base) ∈ w₂.1.subset ↔
        sndCoord e.1 ∈ baseSet w₂ := hinj_fib.mem_set_image.symm
    exact h1.trans ((iff_of_eq (congrArg (sndCoord e.1 ∈ ·) hset)).trans h2.symm)
  let Δ : ℕ → Set E₁.Carrier := fun n ↦ {r : E₁.Carrier | sndCoord r = g n (E₁.proj r)}
  have hΔ_meas : ∀ n : ℕ, MeasurableSet (Δ n) := fun n ↦
    (measurable_snd.comp measurable_subtype_coe).measurableSet_eq_of_standardBorel
      ((hg_meas n).comp E₁.measurable_proj)
  have hmem_gn_iff : ∀ (n : ℕ) (w : V₁.Carrier),
      g n (V₁.proj w) ∈ baseSet w ↔ (w.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ n) :=
    fun n _ ↦ ⟨fun ⟨e, hew, hez⟩ ↦ ⟨e, hew, hez.trans (congrArg (g n) e.2.symm)⟩,
      fun ⟨e, hew, hez⟩ ↦ ⟨e, hew, hez.trans (congrArg (g n) e.2)⟩⟩
  let IsParent : V₁.Carrier → V₁.Carrier → Prop := fun w₁ w₂ ↦ V₁.proj w₁ = V₁.proj w₂ ∧
    ∃ z₀ ∈ baseSet w₁, (∀ z ∈ baseSet w₁, BorelLE z z₀) ∧ baseSet w₂ = baseSet w₁ \ {z₀}
  let FP := V₁.fiberProd V₁
  have hisParent_gen : ∀ p : FP.Carrier, IsParent p.1.1 p.1.2 ↔
      ∃ n : ℕ, (p.1.1.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ n) ∧
        (p.1.2.1 : E₁.PowerCarrier) ∉ E₁.incidenceSet (Δ n) ∧
        (∀ m : ℕ, (p.1.1.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ m) →
          BorelLE (g m (V₁.proj p.1.1)) (g n (V₁.proj p.1.1))) ∧
        (∀ m : ℕ, g m (V₁.proj p.1.1) ≠ g n (V₁.proj p.1.1) →
          ((p.1.2.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ m) ↔
            (p.1.1.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ m))) := by
    intro p; let y : Z := V₁.proj p.1.1; have hp_proj : V₁.proj p.1.2 = y := p.2.symm
    simp_rw [← hmem_gn_iff, hp_proj]; refine ⟨?_, ?_⟩
    · rintro ⟨_, z₀, hz₀_mem, hz₀_max, hset_eq⟩
      obtain ⟨n, rfl⟩ := (hg_iff y z₀).mp (hbaseSet_rel p.1.1 hz₀_mem)
      refine ⟨n, hz₀_mem, fun h ↦ (hset_eq ▸ h).2 rfl, fun m hm ↦ hz₀_max _ hm, fun m hne ↦ ?_⟩
      rw [hset_eq, Set.mem_sdiff, Set.mem_singleton_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hne⟩⟩
    · rintro ⟨n, hn1, hn2, hmax, hother⟩
      refine ⟨p.2, g n y, hn1, fun z hz ↦ ?_, Set.ext fun z ↦ ?_⟩
      · obtain ⟨m, rfl⟩ := (hg_iff y z).mp (hbaseSet_rel p.1.1 hz); exact hmax m hz
      · rw [Set.mem_sdiff, Set.mem_singleton_iff]; by_cases hQz : Q y z
        · obtain ⟨m, rfl⟩ := (hg_iff y z).mp hQz
          by_cases hmn : g m y = g n y
          · rw [hmn]; exact ⟨fun h ↦ (hn2 h).elim, fun h ↦ (h.2 rfl).elim⟩
          · exact ⟨fun h ↦ ⟨(hother m hmn).mp h, hmn⟩, fun h ↦ (hother m hmn).mpr h.1⟩
        · exact ⟨fun h ↦ (hQz (hp_proj ▸ hbaseSet_rel p.1.2 h)).elim,
            fun h ↦ (hQz (hbaseSet_rel p.1.1 h.1)).elim⟩
  have hmeas_inc_fst : ∀ n : ℕ,
      MeasurableSet {p : FP.Carrier | (p.1.1.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ n)} :=
    fun n ↦ (E₁.measurableSet_incidenceSet (hΔ_meas n)).preimage
      (measurable_subtype_coe.comp (V₁.fstHom V₁).measurable)
  have hmeas_inc_snd : ∀ n : ℕ,
      MeasurableSet {p : FP.Carrier | (p.1.2.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ n)} :=
    fun n ↦ (E₁.measurableSet_incidenceSet (hΔ_meas n)).preimage
      (measurable_subtype_coe.comp (V₁.sndHom V₁).measurable)
  have hpy_meas : Measurable (fun p : FP.Carrier ↦ V₁.proj p.1.1) :=
    V₁.measurable_proj.comp (V₁.fstHom V₁).measurable
  have hisParent_meas_fst : MeasurableSet {p : FP.Carrier | IsParent p.1.1 p.1.2} := by
    have heq : {p : FP.Carrier | IsParent p.1.1 p.1.2} =
        ⋃ n : ℕ, {p : FP.Carrier | (p.1.1.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ n)} ∩
          ({p : FP.Carrier | (p.1.2.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ n)}ᶜ ∩
            ((⋂ m : ℕ, {p : FP.Carrier | (p.1.1.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ m) →
              BorelLE (g m (V₁.proj p.1.1)) (g n (V₁.proj p.1.1))}) ∩
            (⋂ m : ℕ, {p : FP.Carrier | g m (V₁.proj p.1.1) ≠ g n (V₁.proj p.1.1) →
              ((p.1.2.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ m) ↔
                (p.1.1.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ m))}))) := by
      ext p; simp only [hisParent_gen p, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_iInter]
    rw [heq]
    refine MeasurableSet.iUnion fun n ↦ (hmeas_inc_fst n).inter ((hmeas_inc_snd n).compl.inter
      ((MeasurableSet.iInter fun m ↦ MeasurableSet.imp (hmeas_inc_fst m)
        (((hg_meas m).comp hpy_meas).measurableSet_borelLE ((hg_meas n).comp hpy_meas))).inter
      (MeasurableSet.iInter fun m ↦ MeasurableSet.imp
        (((hg_meas m).comp hpy_meas).measurableSet_eq_of_standardBorel
          ((hg_meas n).comp hpy_meas)).compl
        (((hmeas_inc_snd m).inter (hmeas_inc_fst m)).union
          ((hmeas_inc_snd m).compl.inter (hmeas_inc_fst m).compl) |>.congr (by
            ext p; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
              Set.mem_ofPred_eq]; tauto)))))
  let swapFP : FP.Carrier → FP.Carrier := fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩
  have hswapFP_meas : Measurable swapFP :=
    ((V₁.sndHom V₁).measurable.prodMk (V₁.fstHom V₁).measurable).subtype_mk
  let B_edge : Set FP.Carrier := {p : FP.Carrier | IsParent p.1.1 p.1.2 ∨ IsParent p.1.2 p.1.1}
  have hB_meas : MeasurableSet B_edge :=
    hisParent_meas_fst.union (hisParent_meas_fst.preimage hswapFP_meas)
  have hisParent_act : ∀ {y : Z} {w₁ w₂ : V₁.Carrier} (h₁ : Q y (V₁.proj w₁))
      (h₂ : Q y (V₁.proj w₂)), IsParent w₁ w₂ → IsParent (V₁.act w₁ h₁) (V₁.act w₂ h₂) := by
    rintro y w₁ w₂ h₁ h₂ ⟨_, z₀, hz₀, hmax, hset⟩
    refine ⟨by rw [V₁.proj_act, V₁.proj_act], z₀, ?_, ?_, ?_⟩ <;> simp only [hbaseSet_act]
    exacts [hz₀, hmax, hset]
  have hB_inv : FP.IsInvariant B_edge := fun {y} p h hp ↦
    hp.elim (fun h1 ↦ Or.inl (hisParent_act h (p.2 ▸ h) h1))
      (fun h2 ↦ Or.inr (hisParent_act (p.2 ▸ h) h h2))
  have hisParent_ne : ∀ {w₁ w₂ : V₁.Carrier}, IsParent w₁ w₂ → w₁ ≠ w₂ := by
    rintro w₁ w₂ ⟨_, z₀, hz₀, _, hset⟩ rfl; exact (hset ▸ hz₀).2 rfl
  let T := BorelGraphBundle.ofFiberProdSubbundle V₁ hB_meas hB_inv (fun _ hp ↦ hp.symm)
    (fun _ hp ↦ hp.elim hisParent_ne fun h2 heq ↦ hisParent_ne h2 heq.symm)
  let EB := FP.subbundle hB_meas hB_inv
  let inc : BorelBundleHom EB FP := FP.subbundleIncl hB_meas hB_inv
  refine ⟨T, rfl, ⟨E₁.isCountable_stableAlmostEqBundle hQ.isBorel hE₁ hA₁, fun y ↦ ?_⟩, ?_⟩
  · let _ : LinearOrder Z := borelLinearOrder Z
    let C_y := {F₀ : Finset Z // ∀ z ∈ F₀, Q y z}
    let par : ∀ s : C_y, s.1.Nonempty → C_y := fun s hs ↦
      ⟨s.1.erase (s.1.max' hs), fun z hz ↦ s.2 z (Finset.mem_of_mem_erase hz)⟩
    let eqv : V₁.Fiber y ≃ C_y :=
      { toFun := fun u ↦ ⟨(hbaseSet_fin u.1).toFinset, fun z hz ↦
          u.2 ▸ hbaseSet_rel u.1 ((hbaseSet_fin u.1).mem_toFinset.mp hz)⟩
        invFun := fun F₀ ↦
          ⟨⟨BorelBundle.PowerCarrier.mk y {e : E₁.Fiber y | sndCoord e.1 ∈ (F₀.1 : Set Z)},
            F₀.1.finite_toSet.preimage hinj_fib.injOn⟩, rfl⟩
        left_inv := fun u ↦ Subtype.ext <| hbaseSet_inj u.2.symm <| Set.ext fun z ↦ by
          rw [Set.mem_image]
          exact ⟨fun ⟨e, hz, hez⟩ ↦ hez ▸ (hbaseSet_fin u.1).mem_toFinset.mp
              (hz : sndCoord e.1 ∈ (hbaseSet_fin u.1).toFinset),
            fun hz ↦ ⟨⟨⟨(y, z), u.2 ▸ hbaseSet_rel u.1 hz⟩, rfl⟩,
              (hbaseSet_fin u.1).mem_toFinset.mpr hz, rfl⟩⟩
        right_inv := fun F₀ ↦ Subtype.ext <| Finset.ext fun z ↦ by
          rw [Set.Finite.mem_toFinset]
          exact ⟨fun ⟨_, heF, hez⟩ ↦ hez ▸ heF,
            fun hz ↦ ⟨⟨⟨(y, z), F₀.2 z hz⟩, rfl⟩, hz, rfl⟩⟩ }
    have hisParent_iff : ∀ u w : V₁.Fiber y, IsParent u.1 w.1 ↔
        ∃ hs : (eqv u).1.Nonempty, eqv w = par (eqv u) hs := by
      intro u w
      have hmem_eqv : ∀ (v : V₁.Fiber y) (z : Z), z ∈ (eqv v).1 ↔ z ∈ baseSet v.1 :=
        fun v z ↦ (hbaseSet_fin v.1).mem_toFinset
      refine ⟨?_, ?_⟩
      · rintro ⟨_, z₀, hz₀, hmax, hset⟩
        have hz₀_fin : z₀ ∈ (eqv u).1 := (hmem_eqv u z₀).mpr hz₀
        have hs : (eqv u).1.Nonempty := ⟨z₀, hz₀_fin⟩
        have hz₀_eq : z₀ = (eqv u).1.max' hs := le_antisymm (Finset.le_max' _ z₀ hz₀_fin)
          (hmax _ ((hmem_eqv u _).mp (Finset.max'_mem _ hs)))
        refine ⟨hs, Subtype.ext (Finset.ext fun z ↦ ?_)⟩
        change z ∈ (eqv w).1 ↔ z ∈ (eqv u).1.erase ((eqv u).1.max' hs)
        rw [Finset.mem_erase, ← hz₀_eq, hmem_eqv w z, hmem_eqv u z, hset, Set.mem_sdiff,
          Set.mem_singleton_iff, and_comm]
      · rintro ⟨hs, hw_eq⟩; let z₀ := (eqv u).1.max' hs
        refine ⟨u.2.trans w.2.symm, z₀, (hmem_eqv u z₀).mp (Finset.max'_mem _ hs),
          fun z hz ↦ Finset.le_max' _ z ((hmem_eqv u z).mpr hz), Set.ext fun z ↦ ?_⟩
        have hmem_w : z ∈ (eqv w).1 ↔ z ∈ (eqv u).1.erase z₀ :=
          iff_of_eq (congrArg (fun c : C_y ↦ z ∈ c.1) hw_eq)
        rw [← hmem_eqv w z, hmem_w, Finset.mem_erase, hmem_eqv u z, Set.mem_sdiff,
          Set.mem_singleton_iff, and_comm]
    let H := SimpleGraph.fromRel fun s t : C_y ↦
      (∃ hs : s.1.Nonempty, t = par s hs) ∨ (∃ ht : t.1.Nonempty, s = par t ht)
    let iso : T.fiberGraph y ≃g H :=
      { toEquiv := eqv
        map_rel_iff' := fun {u w} ↦ by
          let u' : V₁.Fiber y := u; let w' : V₁.Fiber y := w
          change H.Adj (eqv u') (eqv w') ↔ (T.fiberGraph y).Adj u w
          rw [SimpleGraph.fromRel_adj, show (T.fiberGraph y).Adj u w ↔ _ from
            BorelGraphBundle.ofFiberProdSubbundle_fiberGraph_adj V₁ hB_meas hB_inv _ _ y u' w']
          change (_ ∧ _) ↔ IsParent u'.1 w'.1 ∨ IsParent w'.1 u'.1
          rw [← hisParent_iff u' w', ← hisParent_iff w' u']
          refine ⟨fun ⟨_, hsym⟩ ↦ by rcases hsym with h | h; exacts [h, Or.symm h],
            fun hor ↦ ⟨fun heq ↦ ?_, Or.inl hor⟩⟩
          have huw : u' = w' := eqv.injective heq
          exact hor.elim (fun hp ↦ hisParent_ne hp (congrArg Subtype.val huw))
            (fun hp ↦ hisParent_ne hp (congrArg Subtype.val huw.symm)) }
    exact iso.isTree_iff.mpr maxErase_isTree
  · change EB.IsQuasiPeriodic; rw [BorelBundle.isQuasiPeriodic_iff_hasFundamentalDomain]
    let D_ET : Set EB.Carrier :=
      {e : EB.Carrier | (e.1.1.1.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ 0) ↔
        (e.1.1.2.1 : E₁.PowerCarrier) ∉ E₁.incidenceSet (Δ 0)}
    have hD_meas : MeasurableSet D_ET := by
      have h1 := (hmeas_inc_fst 0).preimage inc.measurable
      have h2 := (hmeas_inc_snd 0).preimage inc.measurable
      exact ((h1.inter h2.compl).union (h1.compl.inter h2)).congr (by
        ext e; simp only [D_ET, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_preimage, Set.mem_ofPred_eq]; tauto)
    have hmem_D_iff : ∀ e : EB.Carrier,
        e ∈ D_ET ↔ EB.proj e ∈ (baseSet e.1.1.1) ∆ (baseSet e.1.1.2) := fun e ↦ by
      have hy1 : g 0 (V₁.proj e.1.1.1) = EB.proj e := by rw [hg0]; rfl
      have hy2 : g 0 (V₁.proj e.1.1.2) = EB.proj e := by rw [hg0, ← e.1.2]; rfl
      have h1 := hmem_gn_iff 0 e.1.1.1; rw [hy1] at h1
      have h2 := hmem_gn_iff 0 e.1.1.2; rw [hy2] at h2
      change ((e.1.1.1.1 : E₁.PowerCarrier) ∈ E₁.incidenceSet (Δ 0) ↔
        (e.1.1.2.1 : E₁.PowerCarrier) ∉ E₁.incidenceSet (Δ 0)) ↔ _
      rw [← h1, ← h2, Set.mem_symmDiff]; tauto
    refine ⟨D_ET, hD_meas, fun e ↦ ?_⟩
    have hex_z₀ : ∃ z₀ : Z, Q (EB.proj e) z₀ ∧ (baseSet e.1.1.1) ∆ (baseSet e.1.1.2) = {z₀} := by
      rcases (e.2 : IsParent e.1.1.1 e.1.1.2 ∨ IsParent e.1.1.2 e.1.1.1) with
        ⟨_, z₀, hz₀, _, hset⟩ | ⟨_, z₀, hz₀, _, hset⟩
      · refine ⟨z₀, hbaseSet_rel e.1.1.1 hz₀, ?_⟩; rw [hset]; ext z
        simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
        by_cases hzz : z = z₀
        · subst hzz; simp [hz₀]
        · simp only [hzz, not_false_eq_true, and_true]; tauto
      · refine ⟨z₀, e.1.2.symm ▸ hbaseSet_rel e.1.1.2 hz₀, ?_⟩; rw [hset]; ext z
        simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
        by_cases hzz : z = z₀
        · subst hzz; simp [hz₀]
        · simp only [hzz, not_false_eq_true, and_true]; tauto
    obtain ⟨z₀, hz₀_rel, hsd_eq⟩ := hex_z₀
    have hact_sd : ∀ {y : Z} (hy : Q y (EB.proj e)),
        (baseSet (EB.act e hy).1.1.1) ∆ (baseSet (EB.act e hy).1.1.2) = {z₀} := fun {y} hy ↦ by
      change (baseSet (V₁.act e.1.1.1 hy)) ∆ (baseSet (V₁.act e.1.1.2 (e.1.2 ▸ hy))) = {z₀}
      rw [hbaseSet_act e.1.1.1 hy, hbaseSet_act e.1.1.2 (e.1.2 ▸ hy), hsd_eq]
    let d₀ : EB.Carrier := EB.act e (Q.symm hz₀_rel)
    have hd₀_mem : d₀ ∈ D_ET := by
      rw [hmem_D_iff, hact_sd (Q.symm hz₀_rel), EB.proj_act, Set.mem_singleton_iff]
    refine ⟨d₀, ⟨hd₀_mem, EB.orbitSetoid.symm (EB.orbitSetoid_act e (Q.symm hz₀_rel))⟩, ?_⟩
    rintro d' ⟨hd'_D, horb'⟩; obtain ⟨h', hd'_eq⟩ := EB.orbitSetoid.symm horb'
    rw [← hd'_eq] at hd'_D ⊢
    have hproj_eq : EB.proj (EB.act e h') = z₀ := by
      rwa [hmem_D_iff, hact_sd h', Set.mem_singleton_iff] at hd'_D
    rw [EB.proj_act] at hproj_eq; exact EB.act_congr hproj_eq rfl h' (Q.symm hz₀_rel)

-- Combined non-smooth PMP benchmark on `Y = (ℕ → Bool) × Bool` uniting all base-case and
-- non-quasi-periodic Cayley finite-subset examples.
example :
    let S : Setoid ((ℕ → Bool) × Bool) :=
      _root_.Setoid.comap Prod.fst TauCeti.eZero ⊓
        _root_.Setoid.comap Prod.snd (⊥ : Setoid Bool)
    let R : Setoid ((ℕ → Bool) × Bool) := _root_.Setoid.comap Prod.fst TauCeti.eZero
    let hR : R.IsCountableBorel := isCountableBorel_eZero_prod_fst
    let E₁ := cayleyBundle hR.isBorel; let hE₁ := isCountable_cayleyBundle hR
    let A₁ : Set (E₁.powerBundle hR.isBorel hE₁).Carrier := {p | p.subset.Finite}
    S.IsCountableBorel ∧ R.IsCountableBorel ∧ ¬ S.IsSmooth ∧ ¬ R.IsSmooth ∧
      S.IsMeasurePreserving cantorBoolMeasure ∧ R.IsMeasurePreserving cantorBoolMeasure ∧
      IsTreeableBorel S ∧ IsTreeableBorel R ∧ S.HasFiniteIndex R ∧ E₁.IsQuasiPeriodic ∧
      ∃ hA₁ : E₁.IsStableAlmostEqClass hR.isBorel hE₁ A₁,
        ¬ (E₁.stableAlmostEqBundle hR.isBorel hE₁ hA₁).IsQuasiPeriodic ∧
        ∃ T : BorelGraphBundle.{0, 0} R,
          T.vert = E₁.stableAlmostEqBundle hR.isBorel hE₁ hA₁ ∧
          T.IsTreeBundle ∧ T.edge.IsQuasiPeriodic :=
  ⟨isCountableBorel_eZero_prod_bot, isCountableBorel_eZero_prod_fst,
    not_isSmooth_eZero_prod_bot, not_isSmooth_eZero_prod_fst,
    isMeasurePreserving_eZero_prod_bot_cantorBoolMeasure,
    isMeasurePreserving_eZero_prod_fst_cantorBoolMeasure,
    isTreeableBorel_eZero_prod_bot, isTreeableBorel_eZero_prod_fst, hasFiniteIndex_eZero_pair,
    isQuasiPeriodic_cayleyBundle isCountableBorel_eZero_prod_fst.isBorel,
    (cayleyBundle
      isCountableBorel_eZero_prod_fst.isBorel).isStableAlmostEqClass_finiteSubsets
      isCountableBorel_eZero_prod_fst.isBorel
      (isCountable_cayleyBundle isCountableBorel_eZero_prod_fst),
    not_isQuasiPeriodic_finiteSubsets_cayleyBundle isCountableBorel_eZero_prod_fst
      not_isSmooth_eZero_prod_fst,
    exists_treeBundle_quasiPeriodic_edge_finiteSubsets_cayleyBundle
      isCountableBorel_eZero_prod_fst⟩
end PmpAndCayleyWitnesses
end PaperLib.Setoid
