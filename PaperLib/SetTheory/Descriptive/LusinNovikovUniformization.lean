module

public import PaperLib.SetTheory.Descriptive.EffectiveDescriptive.Coanalytic
public import PaperLib.SetTheory.Descriptive.JankovVonNeumann
public import PaperLib.SetTheory.Descriptive.LusinNovikov

import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import PaperLib.SetTheory.Descriptive.BorelGraph
import PaperLib.SetTheory.Descriptive.IllFoundedTree
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.List.Lex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Topology.Instances.CantorSpace
import TauCeti.Topology.MetricSpace.PiNat

/-!
# Lusin–Souslin, Lusin–Novikov, and Lightface $\Pi^0_1$ / Coanalytic Uniformization

Under standard Lean axioms, this module proves:
1. **Lusin–Souslin**: injective Borel images, `X ≃ᵐ Set.range f`, and sharpness counterexamples.
2. **Lusin–Novikov**: Borel projections, unconditional uniformization, selectors, disjoint covers.
3. **Kondo–Novikov & lightface $\Pi^0_1$**: $\boldsymbol{\Pi}^1_1$ uniformization, effective Cantor
   ($\Pi^0_1$ domain, $\Delta^0_2$ prefix graph) and Kleene-tree Baire $\Pi^0_1$ uniformization.
4. **Witnesses & sharpness**: Polish embeddings, `ℝ × ℕ` sections, non-uniformizable closed set.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace Topology

namespace PaperLib.Descriptive

universe u

/-! ### 1. Lusin–Souslin Borel Images and Sharpness -/

section LusinSouslin

/-- **Lusin–Souslin theorem (standard Borel to countably separated space)**. -/
theorem lusinSouslin_image_measurableSet_of_injOn
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {B : Set X} (hB : MeasurableSet B) {f : X → Y}
    (hf_meas : Measurable f) (hf_inj : Set.InjOn f B) :
    MeasurableSet (f '' B) :=
  hB.image_of_measurable_injOn hf_meas hf_inj

private lemma countablySeparated_of_secondCountable_t2
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] :
    MeasurableSpace.CountablySeparated Y := by
  have hsep : @MeasurableSpace.CountablySeparated Y (borel Y) := by
    let _ : MeasurableSpace Y := borel Y; have : BorelSpace Y := ⟨rfl⟩; infer_instance
  exact hsep.mono OpensMeasurableSpace.borel_le

/-- **Lusin–Souslin theorem (injective Borel maps, master theorem)**. -/
theorem lusinSouslin_injectiveBorel_hasBorelRange
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    MeasurableSet (Set.range f) ∧ MeasurableEmbedding f ∧
      (∀ {B : Set X}, MeasurableSet B → MeasurableSet (f '' B)) ∧
      ∃ e : X ≃ᵐ Set.range f, ∀ x : X, (e x : Y) = f x := by
  have : MeasurableSpace.CountablySeparated Y := countablySeparated_of_secondCountable_t2
  have himg : ∀ {B : Set X}, MeasurableSet B → MeasurableSet (f '' B) :=
    fun hB ↦ hB.image_of_measurable_injOn hf_meas hf_inj.injOn
  have hrange : MeasurableSet (Set.range f) := Set.image_univ ▸ himg MeasurableSet.univ
  let e₀ : X ≃ Set.range f := Equiv.ofInjective f hf_inj
  have he_inv : Measurable e₀.symm := fun s hs ↦ by
    have hpre : e₀.symm ⁻¹' s = ((↑) : Set.range f → Y) ⁻¹' (f '' s) := by
      ext ⟨_, x, rfl⟩
      simp only [Set.mem_preimage, Set.mem_image, show e₀.symm ⟨f x, x, rfl⟩ = x from
        e₀.symm_apply_apply x]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x', hx', hxx'⟩ ↦ hf_inj hxx' ▸ hx'⟩
    exact hpre ▸ (himg hs).preimage measurable_subtype_coe
  refine ⟨hrange, hf_meas.measurableEmbedding hf_inj, himg,
    ⟨e₀, hf_meas.subtype_mk (h := fun x ↦ ⟨x, rfl⟩), he_inv⟩, fun _ ↦ rfl⟩

/-- Borel equivalence `X ≃ᵐ Set.range f` and `StandardBorelSpace (Set.range f)`. -/
theorem lusinSouslin_borelEquiv_of_polish
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    MeasurableSet (Set.range f) ∧ StandardBorelSpace (Set.range f) ∧
      ∃ e : X ≃ᵐ Set.range f, ∀ x : X, (e x : Y) = f x := by
  obtain ⟨hrange, _, _, e, he⟩ := lusinSouslin_injectiveBorel_hasBorelRange hf_meas hf_inj
  exact ⟨hrange, hrange.standardBorel, e, he⟩

/-- **Negative sharpness witness via closed projection**. -/
theorem exists_isClosed_fst_image_not_measurableSet_baire :
    ∃ F : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed F ∧ ¬ MeasurableSet (Prod.fst '' F) := by
  obtain ⟨A, hA_an, hA_not⟩ := _root_.Descriptive.exists_analyticSet_not_measurableSet_baire
  obtain ⟨F, hF_closed, hFA⟩ := _root_.Descriptive.isProjectiveSigma_one_iff.mp
    (_root_.Descriptive.isProjectiveSigma_one_iff_analyticSet.mpr hA_an)
  exact ⟨F, hF_closed, hFA ▸ hA_not⟩

/-- **Negative sharpness witness for Lusin–Souslin**: non-injective continuous map with non-Borel
range. -/
theorem exists_continuous_not_measurableSet_range_baire :
    ∃ f : (ℕ → ℕ) → (ℕ → ℕ),
      Continuous f ∧ ¬ Function.Injective f ∧ ¬ MeasurableSet (Set.range f) := by
  obtain ⟨F, hF_closed, hF_not⟩ := exists_isClosed_fst_image_not_measurableSet_baire
  have hFne : Nonempty F := by
    obtain ⟨_, p, hp, _⟩ := (Set.nonempty_iff_ne_empty (s := Prod.fst '' F)).mpr
      fun h0 ↦ hF_not (h0 ▸ MeasurableSet.empty)
    exact ⟨⟨p, hp⟩⟩
  have : PolishSpace F := hF_closed.polishSpace
  obtain ⟨g, hg_cont, hg_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective F
  let f : (ℕ → ℕ) → (ℕ → ℕ) := fun z ↦ (g z).1.1
  have hf_cont : Continuous f := continuous_fst.comp (continuous_subtype_val.comp hg_cont)
  have hrange : Set.range f = Prod.fst '' F := by
    ext x; simp only [Set.mem_range, Set.mem_image, f]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨(g z).1, (g z).2, hz⟩, fun ⟨p, hp, hpx⟩ ↦ ?_⟩
    obtain ⟨z, hz⟩ := hg_surj ⟨p, hp⟩; exact ⟨z, (congrArg (fun q : F ↦ q.1.1) hz).trans hpx⟩
  refine ⟨f, hf_cont, fun hinj ↦ ?_, hrange ▸ hF_not⟩
  exact hF_not (hrange ▸ (lusinSouslin_injectiveBorel_hasBorelRange hf_cont.measurable hinj).1)

end LusinSouslin

/-! ### 2. Lusin–Novikov Countable-Section Borel Uniformization -/

section LusinNovikov

/-- **Lusin–Novikov domain measurability**. -/
theorem lusinNovikov_measurableSet_fst_image
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {R : Set (X × Y)} (hR : MeasurableSet R)
    (hcnt : ∀ x : X, (_root_.Descriptive.verticalSection R x).Countable) :
    MeasurableSet (Prod.fst '' R) :=
  hR.fst_image_of_countable_verticalSection hcnt

/-- **Lusin–Novikov Borel selector (`[Nonempty Y]`)**. -/
theorem lusinNovikov_exists_borelSelector
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {R : Set (X × Y)} (hR : MeasurableSet R)
    (hcnt : ∀ x : X, (_root_.Descriptive.verticalSection R x).Countable) :
    ∃ ψ : X → Y, Measurable ψ ∧ ∀ x ∈ Prod.fst '' R, (x, ψ x) ∈ R := by
  obtain ⟨R_n, hRm, hRsec, hRcov⟩ := hR.exists_countable_encard_verticalSection_le_one hcnt
  have hRsec' : ∀ (n : ℕ) (x : X), (_root_.Descriptive.verticalSection (R_n n) x).encard ≤
    (1 : ℕ) :=
    fun n x ↦ by exact_mod_cast hRsec n x
  refine ⟨_root_.Descriptive.countableUnionSelector R_n,
    _root_.Descriptive.measurable_countableUnionSelector hRm hRsec',
    fun x hx ↦ hRcov ▸ _root_.Descriptive.mem_iUnion_countableUnionSelector
      (fun n x' ↦ Set.finite_of_encard_le_coe (hRsec' n x')) (hRcov.symm ▸ hx)⟩

/-- **Lusin–Novikov Borel uniformization (general `Y`, without `[Nonempty Y]`)**. -/
theorem lusinNovikov_exists_borelUniformization
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {R : Set (X × Y)} (hR : MeasurableSet R)
    (hcnt : ∀ x : X, (_root_.Descriptive.verticalSection R x).Countable) :
    ∃ S : Set (X × Y), S ⊆ R ∧ MeasurableSet S ∧ _root_.Descriptive.IsUniformization S R := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hR_empty : R = ∅ := Set.eq_empty_of_forall_notMem fun p _ ↦ IsEmpty.false p.2
    rw [hR_empty]
    exact ⟨∅, Set.empty_subset _, MeasurableSet.empty, _root_.Descriptive.isUniformization_empty⟩
  · obtain ⟨ψ, hψ_meas, hψ_mem⟩ := lusinNovikov_exists_borelSelector hR hcnt
    let S : Set (X × Y) := {p : X × Y | p.1 ∈ Prod.fst '' R ∧ p.2 = ψ p.1}
    have hS_meas : MeasurableSet S :=
      ((hR.fst_image_of_countable_verticalSection hcnt).preimage measurable_fst).inter
        (measurable_snd.measurableSet_eq_of_standardBorel (hψ_meas.comp measurable_fst))
    have hS_sub : S ⊆ R := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by dsimp only at hx hy; exact hy ▸ hψ_mem x hx
    refine ⟨S, hS_sub, hS_meas, ?_⟩; rw [_root_.Descriptive.isUniformization_iff]
    exact ⟨hS_sub, fun x ⟨y, hy⟩ ↦ ⟨ψ x, ⟨⟨(x, y), hy, rfl⟩, rfl⟩⟩,
      fun _ _ _ h1 h2 ↦ h1.2.trans h2.2.symm⟩

/-- **Lusin–Novikov pairwise disjoint Borel partial-function graph cover (`[Nonempty Y]`)**. -/
theorem lusinNovikov_exists_disjoint_borelGraph_cover
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {R : Set (X × Y)} (hR : MeasurableSet R)
    (hcnt : ∀ x : X, (_root_.Descriptive.verticalSection R x).Countable) :
    ∃ (D : ℕ → Set X) (f : ℕ → X → Y), (∀ n : ℕ, MeasurableSet (D n) ∧ Measurable (f n)) ∧
      R = (⋃ n : ℕ, {p : X × Y | p.1 ∈ D n ∧ p.2 = f n p.1}) ∧
      Pairwise (fun m n ↦ Disjoint {p : X × Y | p.1 ∈ D m ∧ p.2 = f m p.1}
        {p : X × Y | p.1 ∈ D n ∧ p.2 = f n p.1}) := by
  obtain ⟨R_n, hRm, hRsec, hRcov⟩ := hR.exists_countable_encard_verticalSection_le_one hcnt
  let P : ℕ → Set (X × Y) := fun n ↦ R_n n \ ⋃ k : Fin n, R_n k.1
  have hPm : ∀ n : ℕ, MeasurableSet (P n) := fun n ↦
    (hRm n).diff (MeasurableSet.iUnion fun k ↦ hRm k.1)
  have hPsec : ∀ (n : ℕ) (x : X), (_root_.Descriptive.verticalSection (P n) x).encard ≤ (1 : ℕ) :=
    fun n x ↦ (Set.encard_le_encard fun y hy ↦ by
      rw [_root_.Descriptive.mem_verticalSection] at hy ⊢; exact hy.1).trans
      (by exact_mod_cast hRsec n x)
  have hPcov : (⋃ n : ℕ, P n) = R := by
    rw [← hRcov]
    refine Set.Subset.antisymm (Set.iUnion_mono fun _ ↦ Set.sdiff_subset) fun p hp ↦ ?_
    rw [Set.mem_iUnion] at hp; classical
    refine Set.mem_iUnion.mpr ⟨Nat.find hp, Nat.find_spec hp, ?_⟩
    rw [Set.mem_iUnion]; rintro ⟨k, hk⟩; exact Nat.find_min hp k.2 hk
  have hPdisj : Pairwise (Disjoint on P) := by
    intro m n hmn; wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    exact Set.disjoint_left.mpr fun p hpm hpn ↦ hpn.2 (Set.mem_iUnion.mpr ⟨⟨m, hlt⟩, hpm.1⟩)
  let D : ℕ → Set X := fun n ↦ Prod.fst '' P n
  let f : ℕ → X → Y := fun n ↦ _root_.Descriptive.borelSectionSelector (P n)
  have hgraph : ∀ n : ℕ, {p : X × Y | p.1 ∈ D n ∧ p.2 = f n p.1} = P n := fun n ↦ by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, D, f]; constructor
    · rintro ⟨hx, rfl⟩; exact _root_.Descriptive.mk_borelSectionSelector_mem (hPsec n) hx
    · intro hmem; have hx : x ∈ Prod.fst '' P n := ⟨(x, y), hmem, rfl⟩
      have hsub : (_root_.Descriptive.verticalSection (P n) x).Subsingleton :=
        Set.encard_le_one_iff_subsingleton.mp (by exact_mod_cast hPsec n x)
      exact ⟨hx, hsub (_root_.Descriptive.mem_verticalSection.mpr hmem)
        (_root_.Descriptive.mem_verticalSection.mpr
          (_root_.Descriptive.mk_borelSectionSelector_mem (hPsec n) hx))⟩
  exact ⟨D, f, fun n ↦ ⟨(hPm n).fst_image_of_encard_verticalSection_le (hPsec n),
    (hPm n).measurable_borelSectionSelector (hPsec n)⟩,
    by simpa only [hgraph] using hPcov.symm, fun _ _ hmn ↦ by simpa only [hgraph] using hPdisj hmn⟩

/-- **Full Lusin–Novikov countable-section uniformization theorem**. -/
theorem lusinNovikov_countableSections_borelUniform
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {R : Set (X × Y)} (hR : MeasurableSet R)
    (hcnt : ∀ x : X, (_root_.Descriptive.verticalSection R x).Countable) :
    MeasurableSet (Prod.fst '' R) ∧
      (∃ S : Set (X × Y), S ⊆ R ∧ MeasurableSet S ∧ _root_.Descriptive.IsUniformization S R) ∧
      (Nonempty Y →
        (∃ ψ : X → Y, Measurable ψ ∧ ∀ x ∈ Prod.fst '' R, (x, ψ x) ∈ R) ∧
        (∃ (D : ℕ → Set X) (f : ℕ → X → Y), (∀ n : ℕ, MeasurableSet (D n) ∧ Measurable (f n)) ∧
          R = (⋃ n : ℕ, {p : X × Y | p.1 ∈ D n ∧ p.2 = f n p.1}) ∧
          Pairwise (fun m n ↦ Disjoint {p : X × Y | p.1 ∈ D m ∧ p.2 = f m p.1}
            {p : X × Y | p.1 ∈ D n ∧ p.2 = f n p.1}))) := by
  refine ⟨lusinNovikov_measurableSet_fst_image hR hcnt,
    lusinNovikov_exists_borelUniformization hR hcnt, fun ⟨y₀⟩ ↦ ?_⟩
  have : Nonempty Y := ⟨y₀⟩
  exact ⟨lusinNovikov_exists_borelSelector hR hcnt,
    lusinNovikov_exists_disjoint_borelGraph_cover hR hcnt⟩

end LusinNovikov

/-! ### 3. Kondo–Novikov Coanalytic Uniformization & Lightface $\Pi^0_1$ Uniformization -/

section KondoNovikovPi01

/-- Length-`n` initial prefix of the canonical leftmost branch of `F : Set (X × (ℕ → Bool))`. -/
noncomputable def cantorLeftmostPrefix {X : Type*} (F : Set (X × (ℕ → Bool))) (x : X) :
    (n : ℕ) → Fin n → Bool
  | 0 => Fin.elim0
  | n + 1 =>
    let u := cantorLeftmostPrefix F x n
    let b₀ : Bool := by
      classical
      exact if ¬ (∃ α : ℕ → Bool, (x, α) ∈ F) then false
        else if ∃ α : ℕ → Bool, (x, α) ∈ F ∧ (∀ i : Fin n, α i.1 = u i) ∧ α n = false
          then false else true
    Fin.snoc (α := fun _ ↦ Bool) u b₀

/-- Canonical **leftmost-branch selector** on `ℕ → Bool` (`false` outside `Prod.fst '' F`). -/
noncomputable def cantorLeftmostSelector {X : Type*} (F : Set (X × (ℕ → Bool))) (x : X)
    (n : ℕ) : Bool := by
  classical
  exact if ¬ (∃ α : ℕ → Bool, (x, α) ∈ F) then false
    else if ∃ α : ℕ → Bool, (x, α) ∈ F ∧ (∀ i : Fin n, α i.1 = cantorLeftmostPrefix F x n i) ∧
        α n = false
      then false else true

theorem cantorLeftmostPrefix_zero {X : Type*} (F : Set (X × (ℕ → Bool))) (x : X) :
    cantorLeftmostPrefix F x 0 = Fin.elim0 := by rfl

theorem cantorLeftmostPrefix_succ {X : Type*} (F : Set (X × (ℕ → Bool))) (x : X) (n : ℕ) :
    cantorLeftmostPrefix F x (n + 1) =
      Fin.snoc (α := fun _ ↦ Bool) (cantorLeftmostPrefix F x n) (cantorLeftmostSelector F x n) :=
  by rfl

theorem cantorLeftmostSelector_def {X : Type*} (F : Set (X × (ℕ → Bool))) (x : X) (n : ℕ) :
    cantorLeftmostSelector F x n = (by
      classical
      exact if ¬ (∃ α : ℕ → Bool, (x, α) ∈ F) then false
        else if ∃ α : ℕ → Bool,
            (x, α) ∈ F ∧ (∀ i : Fin n, α i.1 = cantorLeftmostPrefix F x n i) ∧ α n = false
          then false else true) := by rfl

@[simp, grind =]
theorem cantorLeftmostPrefix_apply_eq {X : Type*} (F : Set (X × (ℕ → Bool))) (x : X) :
    ∀ (n : ℕ) (i : Fin n), cantorLeftmostPrefix F x n i = cantorLeftmostSelector F x i.1
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    rw [cantorLeftmostPrefix_succ]
    refine Fin.lastCases (by simp) (fun j ↦ ?_) i
    rw [Fin.snoc_castSucc, Fin.val_castSucc]; exact cantorLeftmostPrefix_apply_eq F x n j

private lemma forall_fin_eq_cantorLeftmostPrefix_iff {X : Type*} {F : Set (X × (ℕ → Bool))}
    {x : X} {α : ℕ → Bool} {n : ℕ} :
    (∀ i : Fin n, α i.1 = cantorLeftmostPrefix F x n i) ↔
      ∀ i < n, α i = cantorLeftmostSelector F x i :=
  ⟨fun h i hi ↦ cantorLeftmostPrefix_apply_eq F x n ⟨i, hi⟩ ▸ h ⟨i, hi⟩,
    fun h ⟨i, hi⟩ ↦ (cantorLeftmostPrefix_apply_eq F x n ⟨i, hi⟩).symm ▸ h i hi⟩

/-- Outside `Prod.fst '' F`, `cantorLeftmostSelector F x` is identically `false`. -/
@[simp, grind =]
theorem cantorLeftmostSelector_eq_false_of_not_exists {X : Type*} {F : Set (X × (ℕ → Bool))}
    {x : X} (hx : ¬ ∃ α : ℕ → Bool, (x, α) ∈ F) :
    cantorLeftmostSelector F x = fun _ ↦ false := by
  classical
  ext n; rw [cantorLeftmostSelector_def]; split_ifs; rfl

private lemma cantorLeftmostSelector_eq_ite {X : Type*} {F : Set (X × (ℕ → Bool))}
    {x : X} (hx : ∃ α : ℕ → Bool, (x, α) ∈ F) (n : ℕ) :
    cantorLeftmostSelector F x n = (by
      classical
      exact if ∃ α : ℕ → Bool,
          (x, α) ∈ F ∧ (∀ i < n, α i = cantorLeftmostSelector F x i) ∧ α n = false
        then false else true) := by
  classical
  rw [cantorLeftmostSelector_def]; simp only [forall_fin_eq_cantorLeftmostPrefix_iff]
  split_ifs <;> rfl

private lemma exists_prefix_and_le_cantorLeftmostSelector {X : Type*} {F : Set (X × (ℕ → Bool))}
    {x : X} (hx : ∃ α : ℕ → Bool, (x, α) ∈ F) :
    ∀ n : ℕ, (∃ α : ℕ → Bool, (x, α) ∈ F ∧ ∀ i < n, α i = cantorLeftmostSelector F x i) ∧
      ∀ β : ℕ → Bool, (x, β) ∈ F → (∀ i < n, β i = cantorLeftmostSelector F x i) →
        cantorLeftmostSelector F x n ≤ β n := by
  classical
  have hpref : ∀ n : ℕ,
      ∃ α : ℕ → Bool, (x, α) ∈ F ∧ ∀ i < n, α i = cantorLeftmostSelector F x i := fun n ↦ by
    induction n with
    | zero => exact let ⟨α, hα⟩ := hx; ⟨α, hα, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
    | succ n ih =>
      obtain ⟨α₀, hα₀F, hα₀pref⟩ := ih
      by_cases hex0 : ∃ α : ℕ → Bool,
          (x, α) ∈ F ∧ (∀ i < n, α i = cantorLeftmostSelector F x i) ∧ α n = false
      · obtain ⟨α₁, hα₁F, hα₁pref, hα₁n⟩ := hex0
        have hsel : cantorLeftmostSelector F x n = false :=
          (cantorLeftmostSelector_eq_ite hx n).trans
            (ite_eq_left_iff.mpr fun h ↦ absurd ⟨α₁, hα₁F, hα₁pref, hα₁n⟩ h)
        refine ⟨α₁, hα₁F, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl <;> simp [*]
      · have hα₀_true : α₀ n = true :=
          Bool.eq_true_of_not_eq_false fun h ↦ hex0 ⟨α₀, hα₀F, hα₀pref, h⟩
        have hsel : cantorLeftmostSelector F x n = true :=
          (cantorLeftmostSelector_eq_ite hx n).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hex0)
        refine ⟨α₀, hα₀F, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl <;> simp [*]
  refine fun n ↦ ⟨hpref n, fun β hβF hβpref ↦ ?_⟩
  cases hβn : β n
  · exact le_of_eq ((cantorLeftmostSelector_eq_ite hx n).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd ⟨β, hβF, hβpref, hβn⟩ h))
  · exact Bool.le_true _

/-- Closed `F` and `x ∈ Prod.fst '' F` yield `(x, cantorLeftmostSelector F x) ∈ F`. -/
theorem mem_cantorLeftmostSelector_of_isClosed {X : Type*} [TopologicalSpace X]
    {F : Set (X × (ℕ → Bool))} (hF : IsClosed F) {x : X} (hx : ∃ α : ℕ → Bool, (x, α) ∈ F) :
    (x, cantorLeftmostSelector F x) ∈ F := by
  choose α hαF hαpref using fun n ↦ (exists_prefix_and_le_cantorLeftmostSelector hx n).1
  have hlim : Tendsto α atTop (𝓝 (cantorLeftmostSelector F x)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_of_eventually_const (i₀ := i + 1)
      fun n hn ↦ hαpref n i (Nat.lt_of_succ_le hn)
  exact hF.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hlim) (Eventually.of_forall hαF)

/-- For closed `F ⊆ X × (ℕ → Bool)`, `cantorLeftmostSelector F x` is lexicographically least. -/
theorem isLeast_toLex_cantorLeftmostSelector_of_isClosed {X : Type*} [TopologicalSpace X]
    {F : Set (X × (ℕ → Bool))} (hF : IsClosed F) {x : X} (hx : ∃ α : ℕ → Bool, (x, α) ∈ F) :
    IsLeast (toLex '' {α : ℕ → Bool | (x, α) ∈ F}) (toLex (cantorLeftmostSelector F x)) := by
  have hmem := mem_cantorLeftmostSelector_of_isClosed hF hx
  rw [TauCeti.isLeast_image_toLex_iff hmem]
  refine fun n ↦ ⟨⟨cantorLeftmostSelector F x, ⟨hmem, PiNat.self_mem_cylinder _ n⟩, rfl⟩, ?_⟩
  rintro _ ⟨β, ⟨hβF, hβcyl⟩, rfl⟩
  exact (exists_prefix_and_le_cantorLeftmostSelector hx n).2 β hβF
    fun i hi ↦ PiNat.mem_cylinder_iff.mp hβcyl i hi

/-- For closed `F ⊆ X × (ℕ → Bool)`, `cantorLeftmostSelector F` uniformizes `F`. -/
theorem isUniformization_cantorLeftmostSelector_of_isClosed {X : Type*} [TopologicalSpace X]
    {F : Set (X × (ℕ → Bool))} (hF : IsClosed F) :
    _root_.Descriptive.IsUniformization
      {p : X × (ℕ → Bool) |
        (∃ α : ℕ → Bool, (p.1, α) ∈ F) ∧ p.2 = cantorLeftmostSelector F p.1} F := by
  rw [_root_.Descriptive.isUniformization_iff]
  refine ⟨fun ⟨x, β⟩ ⟨hx, hβ⟩ ↦ ?_, fun x hx ↦ ⟨cantorLeftmostSelector F x, hx, rfl⟩,
    fun _ _ _ h1 h2 ↦ h1.2.trans h2.2.symm⟩
  dsimp only at hx hβ; exact hβ ▸ mem_cantorLeftmostSelector_of_isClosed hF hx

/-- Effective $\Pi^0_1$ relation on `ℕ × (ℕ → Bool)` on finite initial segments. -/
def pi01CantorRelation (R : ℕ × List Bool → Bool) : Set (ℕ × (ℕ → Bool)) :=
  {p : ℕ × (ℕ → Bool) | ∀ m : ℕ, R (p.1, List.ofFn (fun i : Fin m ↦ p.2 i)) = false}

theorem pi01CantorRelation_def (R : ℕ × List Bool → Bool) : pi01CantorRelation R =
    {p : ℕ × (ℕ → Bool) | ∀ m : ℕ, R (p.1, List.ofFn (fun i : Fin m ↦ p.2 i)) = false} := by rfl

@[grind =]
theorem mem_pi01CantorRelation_iff {R : ℕ × List Bool → Bool} {p : ℕ × (ℕ → Bool)} :
    p ∈ pi01CantorRelation R ↔
      ∀ m : ℕ, R (p.1, List.ofFn (fun i : Fin m ↦ p.2 i)) = false := Iff.rfl

/-- Effective $\Pi^0_1$ relation on `ℕ × (ℕ → ℕ)` of branches of
`PaperLib.Descriptive.kleeneTree R p.1`. -/
def pi01BaireRelation (R : ℕ × List ℕ → Bool) : Set (ℕ × (ℕ → ℕ)) :=
  {p : ℕ × (ℕ → ℕ) |
    ∀ m : ℕ, List.ofFn (fun i : Fin m ↦ p.2 i) ∈ PaperLib.Descriptive.kleeneTree R p.1}

theorem pi01BaireRelation_def (R : ℕ × List ℕ → Bool) : pi01BaireRelation R = {p : ℕ × (ℕ → ℕ) |
    ∀ m : ℕ, List.ofFn (fun i : Fin m ↦ p.2 i) ∈ PaperLib.Descriptive.kleeneTree R p.1} := by rfl

@[grind =]
theorem mem_pi01BaireRelation_iff {R : ℕ × List ℕ → Bool} {p : ℕ × (ℕ → ℕ)} :
    p ∈ pi01BaireRelation R ↔
      ∀ m : ℕ, List.ofFn (fun i : Fin m ↦ p.2 i) ∈ PaperLib.Descriptive.kleeneTree R p.1 :=
  Iff.rfl

private lemma take_ofFn_eq {α : Type*} (f : ℕ → α) {k m : ℕ} (hkm : k ≤ m) :
    (List.ofFn (fun i : Fin m ↦ f i)).take k = List.ofFn (fun i : Fin k ↦ f i) := by
  rw [← Fin.ofFn_take_eq_take_ofFn hkm]; rfl

theorem mem_pi01BaireRelation_iff_forall_false {R : ℕ × List ℕ → Bool} {p : ℕ × (ℕ → ℕ)} :
    p ∈ pi01BaireRelation R ↔
      ∀ m : ℕ, R (p.1, List.ofFn (fun i : Fin m ↦ p.2 i)) = false := by
  simp only [mem_pi01BaireRelation_iff, PaperLib.Descriptive.mem_kleeneTree_iff, List.length_ofFn]
  refine ⟨fun h m ↦ ?_, fun h m k hkm ↦ ?_⟩
  · simpa only [take_ofFn_eq p.2 le_rfl] using h m m le_rfl
  · rw [take_ofFn_eq p.2 hkm]; exact h k

/-- Finite-prefix graph of the leftmost selector on `pi01CantorRelation R`. -/
def cantorLeftmostPrefixSet (R : ℕ × List Bool → Bool) : Set (ℕ × List Bool) :=
  {q : ℕ × List Bool | (∃ α : ℕ → Bool, (q.1, α) ∈ pi01CantorRelation R) ∧
    List.ofFn (fun i : Fin q.2.length ↦
      cantorLeftmostSelector (pi01CantorRelation R) q.1 i) = q.2}

theorem cantorLeftmostPrefixSet_def (R : ℕ × List Bool → Bool) : cantorLeftmostPrefixSet R =
    {q : ℕ × List Bool | (∃ α : ℕ → Bool, (q.1, α) ∈ pi01CantorRelation R) ∧ List.ofFn
      (fun i : Fin q.2.length ↦ cantorLeftmostSelector (pi01CantorRelation R) q.1 i) = q.2} := by
  rfl

@[grind =]
theorem mem_cantorLeftmostPrefixSet_iff {R : ℕ × List Bool → Bool} {q : ℕ × List Bool} :
    q ∈ cantorLeftmostPrefixSet R ↔ (∃ α : ℕ → Bool, (q.1, α) ∈ pi01CantorRelation R) ∧
      List.ofFn (fun i : Fin q.2.length ↦
        cantorLeftmostSelector (pi01CantorRelation R) q.1 i) = q.2 := Iff.rfl

/-- Well-foundedness certificate to the left of `q.2` in
`PaperLib.Descriptive.kleeneTree R q.1`. -/
def baireNoLeftSmallerBranch (R : ℕ × List ℕ → Bool) : Set (ℕ × List ℕ) :=
  {q : ℕ × List ℕ | ∀ v : List ℕ, v.length = q.2.length → List.Lex (· < ·) v q.2 →
    _root_.Descriptive.Tree.IsWellFounded
      (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) v)}

theorem baireNoLeftSmallerBranch_def (R : ℕ × List ℕ → Bool) : baireNoLeftSmallerBranch R =
    {q : ℕ × List ℕ | ∀ v : List ℕ, v.length = q.2.length → List.Lex (· < ·) v q.2 →
      _root_.Descriptive.Tree.IsWellFounded
        (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) v)} := by rfl

@[grind =]
theorem mem_baireNoLeftSmallerBranch_iff {R : ℕ × List ℕ → Bool} {q : ℕ × List ℕ} :
    q ∈ baireNoLeftSmallerBranch R ↔ ∀ v : List ℕ, v.length = q.2.length →
      List.Lex (· < ·) v q.2 → _root_.Descriptive.Tree.IsWellFounded
        (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) v) := Iff.rfl

/-- Finite-prefix graph of `_root_.Descriptive.baireLeftmostSelector (pi01BaireRelation R)`. -/
def baireLeftmostPrefixSet (R : ℕ × List ℕ → Bool) : Set (ℕ × List ℕ) :=
  {q : ℕ × List ℕ | q.1 ∈ Prod.fst '' pi01BaireRelation R ∧
    List.ofFn (fun i : Fin q.2.length ↦
      _root_.Descriptive.baireLeftmostSelector (pi01BaireRelation R) q.1 i) = q.2}

theorem baireLeftmostPrefixSet_def (R : ℕ × List ℕ → Bool) : baireLeftmostPrefixSet R =
    {q : ℕ × List ℕ | q.1 ∈ Prod.fst '' pi01BaireRelation R ∧ List.ofFn (fun i : Fin q.2.length ↦
      _root_.Descriptive.baireLeftmostSelector (pi01BaireRelation R) q.1 i) = q.2} := by rfl

@[simp, grind =]
theorem mem_baireLeftmostPrefixSet_iff {R : ℕ × List ℕ → Bool} {q : ℕ × List ℕ} :
    q ∈ baireLeftmostPrefixSet R ↔ q.1 ∈ Prod.fst '' pi01BaireRelation R ∧ List.ofFn
      (fun i : Fin q.2.length ↦
        _root_.Descriptive.baireLeftmostSelector (pi01BaireRelation R) q.1 i) = q.2 := Iff.rfl

private lemma isUniformization_eq_fst_image {X Y : Type*} {F : Set (X × Y)} (f : X → Y)
    (h : _root_.Descriptive.IsUniformization {p : X × Y | (∃ y : Y, (p.1, y) ∈ F) ∧
      p.2 = f p.1} F) :
    _root_.Descriptive.IsUniformization {p : X × Y | p.1 ∈ Prod.fst '' F ∧ p.2 = f p.1} F := by
  have heq : {p : X × Y | p.1 ∈ Prod.fst '' F ∧ p.2 = f p.1} =
      {p : X × Y | (∃ y : Y, (p.1, y) ∈ F) ∧ p.2 = f p.1} := by ext p; simp [Set.mem_image]
  exact heq ▸ h

/-- **Classical Kondo–Novikov coanalytic uniformization**. -/
theorem kondosNovikov_closed_coanalytic_uniformization
    {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {F : Set (X × (ℕ → ℕ))} (hF : IsClosed F) :
    let F_star : Set (X × (ℕ → ℕ)) :=
      {p : X × (ℕ → ℕ) | p.1 ∈ Prod.fst '' F ∧ p.2 = _root_.Descriptive.baireLeftmostSelector F p.1}
    _root_.Descriptive.IsUniformization F_star F ∧
      _root_.Descriptive.IsProjectiveSigma 1 (Prod.fst '' F) ∧
      Measurable[_root_.Descriptive.sigmaAlgebraGeneratedByProjectiveSigma 1 X]
        (_root_.Descriptive.baireLeftmostSelector F) ∧
          _root_.Descriptive.IsProjectivePi 1 F_star := by
  intro F_star
  let E : Set (X × (ℕ → ℕ)) :=
    {p : X × (ℕ → ℕ) | ∃ β : ℕ → ℕ, (p.1, β) ∈ F ∧ toLex β < toLex p.2}
  have hF_star_eq : F_star = F ∩ Eᶜ := by
    ext ⟨x, α⟩; simp only [F_star, E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      not_exists, not_and]; constructor
    · rintro ⟨hx, rfl⟩
      have hx' : ∃ β : ℕ → ℕ, (x, β) ∈ F := let ⟨⟨_, β⟩, h, heq⟩ := hx; ⟨β, heq ▸ h⟩
      exact ⟨_root_.Descriptive.mem_baireLeftmostSelector_of_isClosed hF hx', fun β hβ ↦ not_lt.mpr
        ((_root_.Descriptive.isLeast_toLex_baireLeftmostSelector_of_isClosed hF hx').2 ⟨β, hβ,
          rfl⟩)⟩
    · rintro ⟨hmem, hmin⟩
      exact ⟨⟨(x, α), hmem, rfl⟩, toLex.injective (le_antisymm
        (not_lt.mp (hmin _ (_root_.Descriptive.mem_baireLeftmostSelector_of_isClosed hF ⟨α, hmem⟩)))
        ((_root_.Descriptive.isLeast_toLex_baireLeftmostSelector_of_isClosed hF ⟨α, hmem⟩).2
          ⟨α, hmem, rfl⟩))⟩
  have hE_sig : _root_.Descriptive.IsProjectiveSigma 1 E := by
    let K : ℕ → Set ((X × (ℕ → ℕ)) × (ℕ → ℕ)) := fun k ↦ {q : (X × (ℕ → ℕ)) × (ℕ → ℕ) |
      (q.1.1, q.2) ∈ F ∧ (∀ i : Fin k, q.2 i.1 = q.1.2 i.1) ∧ q.2 k < q.1.2 k}
    have hK_closed : ∀ k : ℕ, IsClosed (K k) := fun k ↦ by
      have hF' : IsClosed {q : (X × (ℕ → ℕ)) × (ℕ → ℕ) | (q.1.1, q.2) ∈ F} :=
        hF.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have hpref' :
          IsClosed {q : (X × (ℕ → ℕ)) × (ℕ → ℕ) | ∀ i : Fin k, q.2 i.1 = q.1.2 i.1} := by
        rw [show {q : (X × (ℕ → ℕ)) × (ℕ → ℕ) | ∀ i : Fin k, q.2 i.1 = q.1.2 i.1} =
          ⋂ i : Fin k, {q : (X × (ℕ → ℕ)) × (ℕ → ℕ) | q.2 i.1 = q.1.2 i.1} by ext q; simp]
        exact isClosed_iInter fun i ↦ isClosed_eq ((continuous_apply i.1).comp continuous_snd)
          ((continuous_apply i.1).comp (continuous_snd.comp continuous_fst))
      have hc2 : Continuous (fun q : (X × (ℕ → ℕ)) × (ℕ → ℕ) ↦ (q.2 k, q.1.2 k)) :=
        ((continuous_apply k).comp continuous_snd).prodMk
          ((continuous_apply k).comp (continuous_snd.comp continuous_fst))
      exact hF'.inter (hpref'.inter ((isClosed_discrete {p : ℕ × ℕ | p.1 < p.2}).preimage hc2))
    have hE_eq : E = ⋃ k : ℕ, Prod.fst '' K k := by
      ext ⟨x, α⟩; simp only [E, K, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Prod.exists,
        exists_and_right, exists_eq_right]
      refine ⟨fun ⟨β, hβF, hlt⟩ ↦ ?_, fun ⟨k, β, hβF, hkpref, hklt⟩ ↦ ⟨β, hβF, ?_⟩⟩
      · change Pi.Lex (· < ·) (· < ·) β α at hlt
        obtain ⟨k, hkpref, hklt⟩ := hlt; exact ⟨k, β, hβF, fun i ↦ hkpref i.1 i.2, hklt⟩
      · change Pi.Lex (· < ·) (· < ·) β α; exact ⟨k, fun i hi ↦ hkpref ⟨i, hi⟩, hklt⟩
    rw [hE_eq]; exact _root_.Descriptive.IsProjectiveSigma.iUnion_nat fun k ↦
      _root_.Descriptive.isProjectiveSigma_one_iff.mpr ⟨K k, hK_closed k, rfl⟩
  exact ⟨isUniformization_eq_fst_image _
      (_root_.Descriptive.isUniformization_baireLeftmostSelector_of_isClosed hF),
    _root_.Descriptive.isProjectiveSigma_one_iff.mpr ⟨F, hF, rfl⟩,
    _root_.Descriptive.measurable_baireLeftmostSelector_of_isClosed hF,
    hF_star_eq ▸ hF.isProjectivePi_one.inter hE_sig.isProjectivePi_compl⟩

private lemma isClosed_pi01_pred {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (R : ℕ × List α → Bool) :
    IsClosed {p : ℕ × (ℕ → α) | ∀ m : ℕ, R (p.1, List.ofFn (fun i : Fin m ↦ p.2 i)) = false} := by
  rw [show {p : ℕ × (ℕ → α) | ∀ m : ℕ, R (p.1, List.ofFn (fun i : Fin m ↦ p.2 i)) = false} =
    ⋂ m : ℕ, {p : ℕ × (ℕ → α) | R (p.1, List.ofFn (fun i : Fin m ↦ p.2 i)) = false} by ext p; simp]
  refine isClosed_iInter fun m ↦ isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun ⟨x,
    α₀⟩ hx ↦ ?_)
  let U : Set (ℕ × (ℕ → α)) := {x} ×ˢ ⋂ i : Fin m, (fun γ : ℕ → α ↦ γ i.1) ⁻¹' {α₀ i.1}
  refine ⟨U, fun ⟨x', α'⟩ hmem ↦ ?_, (isOpen_discrete {x}).prod (isOpen_iInter_of_finite fun i ↦
      (isOpen_discrete {α₀ i.1}).preimage (continuous_apply i.1)), by simp [U]⟩
  simp only [U, Set.mem_prod, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage] at hmem
  rcases hmem with ⟨rfl, hα'⟩; simpa [congrArg List.ofFn (funext fun i ↦ hα' i)] using hx

private lemma computablePred_eq_true {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : ComputablePred (fun a ↦ f a = true) :=
  Computable.computablePred (hf.of_eq fun a ↦ by cases f a <;> rfl)

private lemma computablePred_exists_le {α : Type*} [Primcodable α] {p : α → ℕ → Prop}
    (hp : ComputablePred fun x : α × ℕ ↦ p x.1 x.2) {b : α → ℕ} (hb : Computable b) :
    ComputablePred fun a : α ↦ ∃ y ≤ b a, p a y := by
  refine (ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk _ (Computable.id.pair (Computable.succ.comp hb)))
    (ComputablePred.exists_lt (p := p) hp)).of_eq fun a ↦ ?_
  dsimp only [id_eq, Nat.succ_eq_add_one]; simp only [Nat.lt_succ_iff]

private lemma list_prefix_iff_take_eq {α : Type*} (u w : List α) : u <+: w ↔ w.take u.length = u :=
  ⟨fun ⟨t, h⟩ ↦ h ▸ by simp,
    fun h ↦ ⟨w.drop u.length, by simpa [h] using List.take_append_drop u.length w⟩⟩

private lemma ofFn_eq_of_length_eq {α : Type*} (f : ℕ → α) {m n : ℕ} (h : m = n) :
    List.ofFn (fun i : Fin n ↦ f i) = List.ofFn (fun i : Fin m ↦ f i) := by subst h; rfl

private lemma ofFn_prependWord_take {α : Type*} (w : List α) (f : ℕ → α) {k : ℕ}
    (hk : k ≤ w.length) : List.ofFn (fun i : Fin k ↦ PiNat.prependWord w f i) = w.take k :=
  List.ext_getElem (by simp [hk]) fun i hi _ ↦ by
    have hik : i < k := by simpa using hi
    simp [PiNat.prependWord_apply_of_lt (hik.trans_le hk)]

private lemma list_lex_trichotomous {α : Type*} [LinearOrder α] :
    ∀ {w u : List α}, w.length = u.length →
      List.Lex (· < ·) w u ∨ w = u ∨ List.Lex (· < ·) u w
  | [], [], _ => Or.inr (Or.inl rfl)
  | a :: w, b :: u, hlen => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (List.Lex.rel hab)
    · rcases list_lex_trichotomous (Nat.succ.inj hlen) with hwu | rfl | huw
      · exact Or.inl (List.Lex.cons hwu)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.Lex.cons huw))
    · exact Or.inr (Or.inr (List.Lex.rel hba))

private lemma computablePred_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} (hL : Computable L) {p : α × β → Prop}
    (hp : ComputablePred fun z : α × β ↦ p z) :
    ComputablePred (fun a : α ↦ ∃ b ∈ L a, p (a, b)) := by
  have hget : Computable (fun q : α × ℕ ↦ (L q.1)[q.2]?) :=
    Primrec.list_getElem?.to_comp.comp (hL.comp Computable.fst) Computable.snd
  have hq : ComputablePred (fun z : (α × ℕ) × β ↦ p (z.1.1, z.2)) :=
    hp.computable_of_manyOneReducible ⟨fun z ↦ (z.1.1, z.2),
      (Computable.fst.comp Computable.fst).pair Computable.snd, fun _ ↦ Iff.rfl⟩
  have hex_k := ComputablePred.exists_lt (p := fun a k ↦ ∃ b : β, (L a)[k]? = some b ∧ p (a, b))
    (ComputablePred.exists_eq_some_and (q := fun (x : α × ℕ) (b : β) ↦ p (x.1, b)) hget hq)
  refine (hex_k.computable_of_manyOneReducible ⟨fun a : α ↦ (a, (L a).length),
    Computable.id.pair (Computable.list_length.comp hL), fun _ ↦ Iff.rfl⟩).of_eq fun a ↦
    ⟨fun ⟨k, _, b, hkb, hpb⟩ ↦ ⟨b, List.mem_of_getElem? hkb, hpb⟩, fun ⟨b, hb, hpb⟩ ↦
      let ⟨k, hkb⟩ := List.mem_iff_getElem?.mp hb
      ⟨k, (List.getElem?_eq_some_iff.mp hkb).1, b, hkb, hpb⟩⟩

private lemma list_lex_eq_length_iff_exists_getElem? {α : Type*} [LT α] {u v : List α}
    (hlen : u.length = v.length) :
    List.Lex (· < ·) u v ↔ ∃ i < v.length, (∀ j < i, u[j]? = v[j]?) ∧
      ∃ a b : α, u[i]? = some a ∧ v[i]? = some b ∧ a < b := by
  induction u generalizing v with
  | nil => cases v with
    | nil => exact ⟨(fun h ↦ by cases h), fun ⟨i, hi, _⟩ ↦ False.elim (Nat.not_lt_zero _ hi)⟩
    | cons _ _ => simp at hlen
  | cons a u ih => cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; constructor
      · intro h; cases h with
        | rel hab =>
          exact ⟨0, by simp, fun _ hj ↦ False.elim (Nat.not_lt_zero _ hj), a, b, rfl, rfl, hab⟩
        | cons ht =>
          obtain ⟨i, hi, hp, x, y, hx, hy, hxy⟩ := (ih hlen).mp ht
          refine ⟨i + 1, by simp [hi], fun j hj ↦ ?_, x, y, hx, hy, hxy⟩
          cases j with | zero => rfl | succ j => exact hp j (Nat.succ_lt_succ_iff.mp hj)
      · rintro ⟨i, hi, hp, x, y, hx, hy, hxy⟩; cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy; subst hx hy
          exact List.Lex.rel hxy
        | succ i =>
          have hab : a = b := by simpa using hp 0 (Nat.zero_lt_succ i)
          subst hab; exact List.Lex.cons ((ih hlen).mpr ⟨i, Nat.lt_of_succ_lt_succ hi,
            fun j hj ↦ hp (j + 1) (Nat.succ_lt_succ hj), x, y, hx, hy, hxy⟩)

private lemma toLex_lt_of_list_lex {α : Type*} [LT α] {γ δ : ℕ → α} {n : ℕ}
    (hlex : List.Lex (· < ·) (List.ofFn (fun i : Fin n ↦ γ i))
      (List.ofFn (fun i : Fin n ↦ δ i))) : toLex γ < toLex δ := by
  obtain ⟨k, hk, hp, a, b, ha, hb, hab⟩ :=
    (list_lex_eq_length_iff_exists_getElem? (by simp)).mp hlex
  have hkn : k < n := by simpa using hk
  change Pi.Lex (· < ·) (· < ·) γ δ; refine ⟨k, fun j hj ↦ ?_, ?_⟩
  · have hq := hp j hj
    rw [List.getElem?_eq_getElem (by simpa using hj.trans hkn),
      List.getElem?_eq_getElem (by simpa using hj.trans hkn)] at hq
    simpa [List.getElem_ofFn] using hq
  · rw [List.getElem?_eq_getElem (by simpa using hkn), List.getElem_ofFn] at ha hb
    cases ha; cases hb; exact hab

private lemma toLex_lt_of_prefix_lex {α : Type*} [LT α] {γ δ : ℕ → α} {u v : List α}
    (hv : v.length = u.length) (hγ : List.ofFn (fun i : Fin v.length ↦ γ i) = v)
    (hδ : List.ofFn (fun i : Fin u.length ↦ δ i) = u) (hlex : List.Lex (· < ·) v u) :
    toLex γ < toLex δ := by
  have hγ' : List.ofFn (fun i : Fin u.length ↦ γ i) = v := (ofFn_eq_of_length_eq γ hv).trans hγ
  generalize _hn : u.length = n at hγ' hδ; exact toLex_lt_of_list_lex (hγ'.symm ▸ hδ.symm ▸ hlex)

private def listLexPred {α : Type*} [Inhabited α] [LT α] (q : List α × List α) : Prop :=
  q.1.length = q.2.length ∧ ∃ i < q.2.length, (∀ j < i, q.1[j]? = q.2[j]?) ∧
    q.1.getD i default < q.2.getD i default

private lemma computablePred_listLexPred {α : Type*} [Primcodable α] [Inhabited α] [LT α]
    (hlt : ComputablePred fun p : α × α ↦ p.1 < p.2) : ComputablePred (listLexPred (α := α)) := by
  have hlen : ComputablePred (fun q : List α × List α ↦ q.1.length = q.2.length) :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)).computablePred
  have hget : ComputablePred (fun w : (List α × List α) × ℕ ↦ w.1.1[w.2]? ≠ w.1.2[w.2]?) :=
    (Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).computablePred.not
  have hpref : ComputablePred (fun w : (List α × List α) × ℕ ↦ ∀ j < w.2, w.1.1[j]? = w.1.2[j]?) :=
    (ComputablePred.exists_lt (p := fun (q : List α × List α) j ↦ q.1[j]? ≠ q.2[j]?)
      hget).not.of_eq fun w ↦ by simp
  have hcmp : ComputablePred (fun w : (List α × List α) × ℕ ↦
      w.1.1.getD w.2 default < w.1.2.getD w.2 default) :=
    hlt.computable_of_manyOneReducible ⟨fun w ↦ (w.1.1.getD w.2 default, w.1.2.getD w.2 default),
      ((Primrec.list_getD (default : α)).to_comp.comp (Computable.fst.comp Computable.fst)
        Computable.snd).pair ((Primrec.list_getD (default : α)).to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd), fun _ ↦ Iff.rfl⟩
  have hex := ComputablePred.exists_lt (p := fun (q : List α × List α) i ↦
      (∀ j < i, q.1[j]? = q.2[j]?) ∧ q.1.getD i default < q.2.getD i default) (hpref.and hcmp)
  exact hlen.and (hex.computable_of_manyOneReducible ⟨fun q ↦ (q, q.2.length),
    Computable.id.pair (Computable.list_length.comp Computable.snd), fun _ ↦ Iff.rfl⟩)

private lemma listLexPred_iff {α : Type*} [Inhabited α] [LT α] {v u : List α}
    (hlen : v.length = u.length) : listLexPred (v, u) ↔ List.Lex (· < ·) v u := by
  rw [list_lex_eq_length_iff_exists_getElem? hlen]; simp only [listLexPred, hlen, true_and]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ and_congr_right fun _ ↦ ?_
  have hiv : i < v.length := hlen.symm ▸ hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiv,
    List.getElem?_eq_getElem hi, Option.getD_some, Option.some.injEq]
  exact ⟨fun h ↦ ⟨v[i], u[i], rfl, rfl, h⟩,
    fun ⟨a, b, ha, hb, hab⟩ ↦ by cases ha; cases hb; exact hab⟩

/-- For any Boolean predicate `R : ℕ × List Bool → Bool`, `pi01CantorRelation R` is closed. -/
theorem isClosed_pi01CantorRelation (R : ℕ × List Bool → Bool) :
    IsClosed (pi01CantorRelation R) := isClosed_pi01_pred R

private def cantorExtPred (R : ℕ × List Bool → Bool) (p : (ℕ × List Bool) × ℕ) : Prop :=
  ∃ w ∈ Computability.wordsOfLength (p.1.2.length + p.2),
    w.take p.1.2.length = p.1.2 ∧ ∀ k ≤ w.length, R (p.1.1, w.take k) = false

private lemma cantorExtPred_iff (R : ℕ × List Bool → Bool) (x : ℕ) (u : List Bool) (m : ℕ) :
    cantorExtPred R ((x, u), m) ↔ ∃ w : List Bool, w.length = u.length + m ∧ u <+: w ∧
      ∀ k ≤ w.length, R (x, w.take k) = false := by
  simp only [cantorExtPred, Computability.mem_wordsOfLength, list_prefix_iff_take_eq]

private lemma cantorExtPred_anti (R : ℕ × List Bool → Bool) (x : ℕ) (u : List Bool)
    {m n : ℕ} (hmn : m ≤ n) (hEn : cantorExtPred R ((x, u), n)) :
    cantorExtPred R ((x, u), m) := by
  obtain ⟨w, hwlen, hwu, hwval⟩ := (cantorExtPred_iff R x u n).mp hEn
  have hle : u.length + m ≤ w.length := by rw [hwlen]; exact Nat.add_le_add_left hmn _
  refine (cantorExtPred_iff R x u m).mpr ⟨w.take (u.length + m), by simp [hle], ?_, fun k hk ↦ ?_⟩
  · rw [list_prefix_iff_take_eq, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    exact (list_prefix_iff_take_eq u w).mp hwu
  · have hk' : k ≤ u.length + m := by simpa [hle] using hk
    rw [List.take_take, Nat.min_eq_left hk']; exact hwval k (hk'.trans hle)

private lemma computablePred_cantorExtPred {R : ℕ × List Bool → Bool} (hR : Computable R) :
    ComputablePred (cantorExtPred R) := by
  have hL : Computable (fun p : (ℕ × List Bool) × ℕ ↦
      Computability.wordsOfLength (p.1.2.length + p.2)) :=
    Computability.primrec_wordsOfLength.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Computable.list_length.comp (Computable.snd.comp Computable.fst)) Computable.snd)
  have htake : ComputablePred (fun z : ((ℕ × List Bool) × ℕ) × List Bool ↦
      z.2.take z.1.1.2.length = z.1.1.2) := (Primrec.eq.comp (Primrec.list_take.comp
    (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).computablePred
  have hstep : Computable (fun w : (((ℕ × List Bool) × ℕ) × List Bool) × ℕ ↦
      R (w.1.1.1.1, w.1.2.take w.2)) := hR.comp ((Computable.fst.comp
    (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
    (Primrec.list_take.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst)))
  have hval : ComputablePred (fun z : ((ℕ × List Bool) × ℕ) × List Bool ↦
      ∀ k ≤ z.2.length, R (z.1.1.1, z.2.take k) = false) := (computablePred_exists_le
    (p := fun (z : ((ℕ × List Bool) × ℕ) × List Bool) k ↦ R (z.1.1.1, z.2.take k) = true)
    (computablePred_eq_true hstep)
      (Computable.list_length.comp Computable.snd)).not.of_eq fun z ↦ by
    simp only [not_exists, not_and, Bool.not_eq_true]
  exact computablePred_list_any hL (htake.and hval)

private def cantorLeftSmallOk (R : ℕ × List Bool → Bool) (p : (ℕ × List Bool) × ℕ) : Prop :=
  ∀ v ∈ Computability.wordsOfLength p.1.2.length,
    listLexPred (v, p.1.2) → ¬ cantorExtPred R ((p.1.1, v), p.2)

private lemma computablePred_cantorLeftSmallOk {R : ℕ × List Bool → Bool} (hR : Computable R) :
    ComputablePred (cantorLeftSmallOk R) := by
  have hbool : ComputablePred (fun p : Bool × Bool ↦ p.1 < p.2) := (computablePred_eq_true
    (Primrec.and.comp (Primrec.not.comp Primrec.fst) Primrec.snd).to_comp).of_eq fun ⟨a, b⟩ ↦ by
    cases a <;> cases b <;> decide
  have hL : Computable (fun p : (ℕ × List Bool) × ℕ ↦ Computability.wordsOfLength p.1.2.length) :=
    Computability.primrec_wordsOfLength.to_comp.comp
      (Computable.list_length.comp (Computable.snd.comp Computable.fst))
  have h1 : ComputablePred (fun z : ((ℕ × List Bool) × ℕ) × List Bool ↦ listLexPred (z.2,
    z.1.1.2)) :=
    (computablePred_listLexPred hbool).computable_of_manyOneReducible ⟨fun z ↦ (z.2, z.1.1.2),
      Computable.snd.pair (Computable.snd.comp (Computable.fst.comp Computable.fst)),
        fun _ ↦ Iff.rfl⟩
  have h2 : ComputablePred (fun z : ((ℕ × List Bool) × ℕ) × List Bool ↦
      cantorExtPred R ((z.1.1.1, z.2), z.1.2)) :=
        (computablePred_cantorExtPred hR).computable_of_manyOneReducible
    ⟨fun z ↦ ((z.1.1.1, z.2), z.1.2), ((Computable.fst.comp
      (Computable.fst.comp Computable.fst)).pair Computable.snd).pair
      (Computable.snd.comp Computable.fst), fun _ ↦ Iff.rfl⟩
  exact (computablePred_list_any hL (h1.and h2)).not.of_eq fun p ↦ by simp [cantorLeftSmallOk]

private lemma exists_cantor_branch_iff_forall_extend {R : ℕ × List Bool → Bool}
    (x : ℕ) (u : List Bool) :
    (∃ α : ℕ → Bool, (x, α) ∈ pi01CantorRelation R ∧
        List.ofFn (fun i : Fin u.length ↦ α i) = u) ↔
      ∀ m : ℕ, cantorExtPred R ((x, u), m) := by
  simp_rw [cantorExtPred_iff]; constructor
  · rintro ⟨α, hαF, hαu⟩ m
    refine ⟨List.ofFn (fun i : Fin (u.length + m) ↦ α i), List.length_ofFn, ?_, fun k hk ↦ ?_⟩
    · rw [list_prefix_iff_take_eq, take_ofFn_eq α (Nat.le_add_right u.length m), hαu]
    · have hkm : k ≤ u.length + m := by simpa using hk
      rw [take_ofFn_eq α hkm]; exact (mem_pi01CantorRelation_iff.mp hαF) k
  · intro hall
    let C : ℕ → Set (ℕ → Bool) :=
      fun m ↦ {α : ℕ → Bool | List.ofFn (fun i : Fin u.length ↦ α i) = u ∧
      ∀ k ≤ u.length + m, R (x, List.ofFn (fun i : Fin k ↦ α i)) = false}
    have hC_closed : ∀ m : ℕ, IsClosed (C m) := fun m ↦ isOpen_compl_iff.mp
      (isOpen_iff_forall_mem_open.mpr fun α₀ hα₀ ↦ by
        let U : Set (ℕ → Bool) := ⋂ i : Fin (u.length + m), (fun γ : ℕ → Bool ↦ γ i.1) ⁻¹' {α₀ i.1}
        refine ⟨U, fun α' hmem hC' ↦ ?_, isOpen_iInter_of_finite fun i ↦
            (isOpen_discrete {α₀ i.1}).preimage (continuous_apply i.1), by simp [U]⟩
        simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hmem
        have heq_k : ∀ k ≤ u.length + m,
            List.ofFn (fun i : Fin k ↦ α' i) = List.ofFn (fun i : Fin k ↦ α₀ i) := fun k hk ↦
          congrArg List.ofFn (funext fun i ↦ hmem ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
        exact hα₀ ⟨(heq_k u.length (Nat.le_add_right _ _)).symm.trans hC'.1,
          fun k hk ↦ (congrArg (fun l ↦ R (x, l)) (heq_k k hk)).symm.trans (hC'.2 k hk)⟩)
    have hC_ne : ∀ m : ℕ, (C m).Nonempty := fun m ↦ by
      obtain ⟨w, hwlen, hwu, hwval⟩ := hall m
      have hule : u.length ≤ w.length := by rw [hwlen]; exact Nat.le_add_right _ _
      refine ⟨PiNat.prependWord w (fun _ ↦ false),
        (ofFn_prependWord_take w _ hule).trans ((list_prefix_iff_take_eq u w).mp hwu),
          fun k hk ↦ ?_⟩
      have hkw : k ≤ w.length := by simpa [hwlen] using hk
      exact (ofFn_prependWord_take w _ hkw).symm ▸ hwval k hkw
    obtain ⟨α, hα⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun m α ⟨hp, hv⟩ ↦ ⟨hp, fun k hk ↦ hv k (hk.trans (Nat.le_succ _))⟩)
      hC_ne (hC_closed 0).isCompact hC_closed
    exact ⟨α, fun m ↦ (Set.mem_iInter.mp hα m).2 m (Nat.le_add_left m u.length),
      (Set.mem_iInter.mp hα 0).1⟩

private lemma exists_max_nat_forall_list {α : Type*} (L : List α) (P : α → Prop)
    (Q : α → ℕ → Prop) (hQ_anti : ∀ a m n, m ≤ n → Q a n → Q a m)
    (h : ∀ a ∈ L, P a → ∃ m : ℕ, ¬ Q a m) : ∃ M : ℕ, ∀ a ∈ L, P a → ¬ Q a M := by
  induction L with
  | nil => exact ⟨0, fun _ ha ↦ False.elim (by simp at ha)⟩
  | cons a L ih =>
    obtain ⟨M₂, hM₂⟩ := ih fun b hb ↦ h b (by simp [hb])
    by_cases hPa : P a
    · obtain ⟨m₁, hm₁⟩ := h a (by simp) hPa
      refine ⟨max m₁ M₂, fun b hb hPb hQ ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbL
      · exact hm₁ (hQ_anti _ m₁ _ (le_max_left _ _) hQ)
      · exact hM₂ b hbL hPb (hQ_anti _ M₂ _ (le_max_right _ _) hQ)
    · refine ⟨M₂, fun b hb hPb hQ ↦ ?_⟩
      exact (List.mem_cons.mp hb).elim (fun h ↦ absurd (h ▸ hPb) hPa)
        (fun hbL ↦ hM₂ b hbL hPb hQ)

private lemma mem_cantorLeftmostPrefixSet_iff_ext (R : ℕ × List Bool → Bool) (q : ℕ × List Bool) :
    q ∈ cantorLeftmostPrefixSet R ↔
      (∀ m : ℕ, cantorExtPred R (q, m)) ∧ ∃ M : ℕ, cantorLeftSmallOk R (q, M) := by
  rcases q with ⟨x, u⟩; have hF_closed := isClosed_pi01CantorRelation R
  rw [mem_cantorLeftmostPrefixSet_iff]; constructor
  · rintro ⟨hx, hu⟩; dsimp only at hx hu
    refine ⟨(exists_cantor_branch_iff_forall_extend x u).mp
      ⟨_, mem_cantorLeftmostSelector_of_isClosed hF_closed hx, hu⟩, ?_⟩
    refine exists_max_nat_forall_list (Computability.wordsOfLength u.length)
      (fun v ↦ listLexPred (v, u)) (fun v m ↦ cantorExtPred R ((x, v), m))
      (fun v _ _ hmn ↦ cantorExtPred_anti R x v hmn) fun v hv hlex ↦ ?_
    have hvlen : v.length = u.length := Computability.mem_wordsOfLength.mp hv
    by_contra hforall; push Not at hforall
    obtain ⟨β, hβF, hβv⟩ := (exists_cantor_branch_iff_forall_extend x v).mpr hforall
    exact not_lt.mpr ((isLeast_toLex_cantorLeftmostSelector_of_isClosed hF_closed hx).2
      ⟨β, hβF, rfl⟩) (toLex_lt_of_prefix_lex hvlen hβv hu ((listLexPred_iff hvlen).mp hlex))
  · rintro ⟨hext, M, hM⟩; dsimp only
    obtain ⟨α, hαF, hαu⟩ := (exists_cantor_branch_iff_forall_extend x u).mpr hext
    have hx : ∃ α' : ℕ → Bool, (x, α') ∈ pi01CantorRelation R := ⟨α, hαF⟩
    refine ⟨hx, ?_⟩
    let w : List Bool := List.ofFn (fun i : Fin u.length ↦
      cantorLeftmostSelector (pi01CantorRelation R) x i)
    have hwlen : w.length = u.length := List.length_ofFn
    rcases list_lex_trichotomous hwlen with hwu | hw_eq | huw
    · exact False.elim (hM w (Computability.mem_wordsOfLength.mpr hwlen)
        ((listLexPred_iff hwlen).mpr hwu) ((exists_cantor_branch_iff_forall_extend x w).mp
        ⟨_, mem_cantorLeftmostSelector_of_isClosed hF_closed hx, by simp [w]⟩ M))
    · exact hw_eq
    · exact False.elim (not_lt.mpr ((isLeast_toLex_cantorLeftmostSelector_of_isClosed
        hF_closed hx).2 ⟨α, hαF, rfl⟩) (toLex_lt_of_prefix_lex hwlen.symm hαu (by simp [w]) huw))

private lemma computablePred_cantorCombA {R : ℕ × List Bool → Bool} (hR : Computable R) :
    ComputablePred (fun z : ((ℕ × List Bool) × ℕ) × ℕ ↦
      cantorExtPred R (z.1.1, z.2) ∧ cantorLeftSmallOk R (z.1.1, z.1.2)) :=
  ((computablePred_cantorExtPred hR).computable_of_manyOneReducible
    ⟨fun z : ((ℕ × List Bool) × ℕ) × ℕ ↦ (z.1.1, z.2),
      (Computable.fst.comp Computable.fst).pair Computable.snd, fun _ ↦ Iff.rfl⟩).and
    ((computablePred_cantorLeftSmallOk hR).computable_of_manyOneReducible
      ⟨fun z : ((ℕ × List Bool) × ℕ) × ℕ ↦ z.1, Computable.fst, fun _ ↦ Iff.rfl⟩)

private lemma computablePred_cantorCombB {R : ℕ × List Bool → Bool} (hR : Computable R) :
    ComputablePred (fun z : ((ℕ × List Bool) × ℕ) × ℕ ↦
      cantorExtPred R (z.1.1, z.1.2) ∧ cantorLeftSmallOk R (z.1.1, z.2)) :=
  ((computablePred_cantorExtPred hR).computable_of_manyOneReducible
    ⟨fun z : ((ℕ × List Bool) × ℕ) × ℕ ↦ z.1, Computable.fst, fun _ ↦ Iff.rfl⟩).and
    ((computablePred_cantorLeftSmallOk hR).computable_of_manyOneReducible
      ⟨fun z : ((ℕ × List Bool) × ℕ) × ℕ ↦ (z.1.1, z.2),
        (Computable.fst.comp Computable.fst).pair Computable.snd, fun _ ↦ Iff.rfl⟩)

private lemma isDelta_two_cantorLeftmostPrefixSet {R : ℕ × List Bool → Bool} (hR : Computable R) :
    TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ cantorLeftmostPrefixSet R) := by
  have hsig2 : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 2 (· ∈ cantorLeftmostPrefixSet R) := by
    rw [TauCeti.ArithmeticalHierarchy.isSigma_succ_iff]
    obtain ⟨b, hb_comp, hb_iff⟩ := ComputablePred.computable_iff.mp (computablePred_cantorCombA hR)
    refine ⟨fun p : (ℕ × List Bool) × ℕ ↦
        ∀ m : ℕ, cantorExtPred R (p.1, m) ∧ cantorLeftSmallOk R (p.1, p.2), ?_, fun q ↦ ?_⟩
    · rw [TauCeti.ArithmeticalHierarchy.isPi_succ_iff]
      refine ⟨fun z : ((ℕ × List Bool) × ℕ) × ℕ ↦
          cantorExtPred R (z.1.1, z.2) ∧ cantorLeftSmallOk R (z.1.1, z.1.2), ?_, fun _ ↦ Iff.rfl⟩
      rw [TauCeti.ArithmeticalHierarchy.isSigma_zero_iff]
      exact ⟨b, hb_comp.computableIn, fun z ↦ Iff.of_eq (congrFun hb_iff z).symm⟩
    · rw [mem_cantorLeftmostPrefixSet_iff_ext]
      exact ⟨fun ⟨hm, M, hM⟩ ↦ ⟨M, fun m ↦ ⟨hm m, hM⟩⟩, fun ⟨M, h⟩ ↦ ⟨fun m ↦ (h m).1, M, (h 0).2⟩⟩
  have hpi2 : TauCeti.ArithmeticalHierarchy.IsPi ∅ 2 (· ∈ cantorLeftmostPrefixSet R) := by
    rw [TauCeti.ArithmeticalHierarchy.isPi_succ_iff]
    obtain ⟨b, hb_comp, hb_iff⟩ := ComputablePred.computable_iff.mp (computablePred_cantorCombB hR)
    refine ⟨fun p : (ℕ × List Bool) × ℕ ↦
        ∃ M : ℕ, cantorExtPred R (p.1, p.2) ∧ cantorLeftSmallOk R (p.1, M), ?_, fun q ↦ ?_⟩
    · rw [TauCeti.ArithmeticalHierarchy.isSigma_succ_iff]
      refine ⟨fun z : ((ℕ × List Bool) × ℕ) × ℕ ↦
          cantorExtPred R (z.1.1, z.1.2) ∧ cantorLeftSmallOk R (z.1.1, z.2), ?_, fun _ ↦ Iff.rfl⟩
      rw [TauCeti.ArithmeticalHierarchy.isPi_zero_iff,
        TauCeti.ArithmeticalHierarchy.isSigma_zero_iff]
      exact ⟨b, hb_comp.computableIn, fun z ↦ Iff.of_eq (congrFun hb_iff z).symm⟩
    · rw [mem_cantorLeftmostPrefixSet_iff_ext]
      exact ⟨fun ⟨hm, M, hM⟩ m ↦ ⟨M, hm m, hM⟩,
        fun h ↦ ⟨fun m ↦ let ⟨_, hM, _⟩ := h m; hM, let ⟨M, _, hM⟩ := h 0; ⟨M, hM⟩⟩⟩
  exact TauCeti.ArithmeticalHierarchy.isDelta_iff.mpr ⟨hsig2, hpi2⟩

private lemma mem_fst_pi01CantorRelation_iff_ext (R : ℕ × List Bool → Bool) (x : ℕ) :
    x ∈ Prod.fst '' pi01CantorRelation R ↔ ∀ m : ℕ, cantorExtPred R ((x, []), m) := by
  have hex : x ∈ Prod.fst '' pi01CantorRelation R ↔ ∃ α : ℕ → Bool, (x, α) ∈ pi01CantorRelation R ∧
      List.ofFn (fun i : Fin ([] : List Bool).length ↦ α i) = [] := by simp [Set.mem_image]
  exact hex.trans (exists_cantor_branch_iff_forall_extend x [])

private lemma cantorExtPred_nil_iff (R : ℕ × List Bool → Bool) (x m : ℕ) :
    cantorExtPred R ((x, []), m) ↔
      ∃ u : List Bool, u.length = m ∧ ∀ k ≤ m, R (x, u.take k) = false := by
  rw [cantorExtPred_iff]; refine exists_congr fun u ↦ ?_
  simp only [List.length_nil, zero_add, List.nil_prefix, true_and]
  exact and_congr_right fun hu ↦ forall_congr' fun k ↦ imp_congr_left (by rw [hu])

/-- **Effective $\Pi^0_1$ uniformization on binary Cantor space (`ℕ × (ℕ → Bool)`)**. -/
theorem effectivePi01Cantor_uniformization {R : ℕ × List Bool → Bool} (hR : Computable R) :
    let F := pi01CantorRelation R; let α_star := cantorLeftmostSelector F
    IsClosed F ∧ _root_.Descriptive.IsUniformization
        {p : ℕ × (ℕ → Bool) | p.1 ∈ Prod.fst '' F ∧ p.2 = α_star p.1} F ∧
      (∀ x ∈ Prod.fst '' F, IsLeast (toLex '' {α : ℕ → Bool | (x, α) ∈ F}) (toLex (α_star x))) ∧
      (∀ x : ℕ, x ∈ Prod.fst '' F ↔
        ∀ m : ℕ, ∃ u : List Bool, u.length = m ∧ ∀ k ≤ m, R (x, u.take k) = false) ∧
      TauCeti.ArithmeticalHierarchy.IsPi ∅ 1 (· ∈ Prod.fst '' F) ∧
      PaperLib.Descriptive.IsLightfaceDelta11 (Prod.fst '' F) ∧
      TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ cantorLeftmostPrefixSet R) ∧
      PaperLib.Descriptive.IsLightfaceDelta11 (cantorLeftmostPrefixSet R) := by
  intro F α_star
  have hF_closed := isClosed_pi01CantorRelation R
  have hdom_iff : ∀ x : ℕ, x ∈ Prod.fst '' F ↔
      ∀ m : ℕ, ∃ u : List Bool, u.length = m ∧ ∀ k ≤ m, R (x, u.take k) = false := fun x ↦
    (mem_fst_pi01CantorRelation_iff_ext R x).trans
      (forall_congr' fun m ↦ cantorExtPred_nil_iff R x m)
  have hdom_pi : TauCeti.ArithmeticalHierarchy.IsPi ∅ 1 (· ∈ Prod.fst '' F) := by
    rw [TauCeti.ArithmeticalHierarchy.isPi_succ_iff]
    have hq_comp : ComputablePred (fun p : ℕ × ℕ ↦ cantorExtPred R ((p.1, []), p.2)) :=
      (computablePred_cantorExtPred hR).computable_of_manyOneReducible ⟨fun p ↦ ((p.1, []), p.2),
        (Computable.fst.pair (Computable.const [])).pair Computable.snd, fun _ ↦ Iff.rfl⟩
    obtain ⟨b, hb_comp, hb_iff⟩ := ComputablePred.computable_iff.mp hq_comp
    refine ⟨fun p ↦ cantorExtPred R ((p.1, []), p.2), ?_,
      fun x ↦ mem_fst_pi01CantorRelation_iff_ext R x⟩
    rw [TauCeti.ArithmeticalHierarchy.isSigma_zero_iff]
    exact ⟨b, hb_comp.computableIn, fun p ↦ Iff.of_eq (congrFun hb_iff p).symm⟩
  have hdelta2 := isDelta_two_cantorLeftmostPrefixSet hR
  exact ⟨hF_closed, isUniformization_eq_fst_image _
    (isUniformization_cantorLeftmostSelector_of_isClosed hF_closed),
    fun x hx ↦ isLeast_toLex_cantorLeftmostSelector_of_isClosed hF_closed
      (let ⟨⟨_, α⟩, h, heq⟩ := hx; ⟨α, heq ▸ h⟩),
    hdom_iff, hdom_pi, PaperLib.Descriptive.isLightfaceDelta11_of_arithmeticalPi hdom_pi, hdelta2,
    PaperLib.Descriptive.isLightfaceDelta11_of_arithmeticalDelta hdelta2⟩

/-- For any Boolean predicate `R : ℕ × List ℕ → Bool`, `pi01BaireRelation R` is closed. -/
theorem isClosed_pi01BaireRelation (R : ℕ × List ℕ → Bool) :
    IsClosed (pi01BaireRelation R) := by
  rw [show pi01BaireRelation R =
    {p : ℕ × (ℕ → ℕ) | ∀ m : ℕ, R (p.1, List.ofFn (fun i : Fin m ↦ p.2 i)) = false} from
      Set.ext fun _ ↦ mem_pi01BaireRelation_iff_forall_false]
  exact isClosed_pi01_pred R

/-- The projection `Prod.fst '' pi01BaireRelation R` equals the ill-foundedness locus of
`PaperLib.Descriptive.kleeneTree R`. -/
theorem fst_image_pi01BaireRelation_eq (R : ℕ × List ℕ → Bool) :
    Prod.fst '' pi01BaireRelation R =
      {x : ℕ | ¬ _root_.Descriptive.Tree.IsWellFounded (PaperLib.Descriptive.kleeneTree R x)} := by
  ext x; simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
    mem_pi01BaireRelation_iff, Set.mem_ofPred_eq, _root_.Descriptive.Tree.not_isWellFounded_iff]

private lemma isLightfacePi11_wellFounded_kleeneTree_subAt {R : ℕ × List ℕ → Bool}
    (hR : Computable R) :
    PaperLib.Descriptive.IsLightfacePi11 {q : ℕ × List ℕ | _root_.Descriptive.Tree.IsWellFounded
      (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) q.2)} := by
  have happend : Computable (fun z : (ℕ × List ℕ) × List ℕ ↦ z.1.2 ++ z.2) :=
    Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
  have hstep : Computable (fun w : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
      R (w.1.1.1, (w.1.1.2 ++ w.1.2).take w.2)) :=
    hR.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      (Primrec.list_take.to_comp.comp Computable.snd (happend.comp Computable.fst)))
  have hPsub : ComputablePred (fun z : (ℕ × List ℕ) × List ℕ ↦
      ∃ k ≤ (z.1.2 ++ z.2).length, R (z.1.1, (z.1.2 ++ z.2).take k) = true) :=
    computablePred_exists_le (p := fun (z : (ℕ × List ℕ) × List ℕ) k ↦
      R (z.1.1, (z.1.2 ++ z.2).take k) = true) (computablePred_eq_true hstep)
      (Computable.list_length.comp happend)
  obtain ⟨R_sub, hR_sub_comp, hR_sub_iff⟩ := ComputablePred.computable_iff.mp hPsub
  refine ⟨R_sub, hR_sub_comp, fun ⟨x, u⟩ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, _root_.Descriptive.Tree.isWellFounded_iff_forall_exists_notMem,
    _root_.Descriptive.Tree.mem_subAt, PaperLib.Descriptive.mem_kleeneTree_iff,
    not_forall, Bool.not_eq_false]
  refine forall_congr' fun α ↦ exists_congr fun m ↦ ?_
  simpa using Iff.of_eq (congrFun hR_sub_iff ((x, u), List.ofFn (fun i : Fin m ↦ α i)))

private def decListNat (k : ℕ) : List ℕ := Option.casesOn (Encodable.decode k) [] fun l ↦ l

private lemma computable_decListNat : Computable decListNat := by
  have hg : Primrec₂ (fun (_ : ℕ) (l : List ℕ) ↦ l) := Primrec.snd
  exact (Primrec.option_casesOn Primrec.decode (Primrec.const []) hg).to_comp

private def baireCondPred (p : (ℕ × List ℕ) × ℕ) : Prop := listLexPred (decListNat p.2, p.1.2)

private lemma computablePred_baireCondPred : ComputablePred baireCondPred :=
  (computablePred_listLexPred Primrec.nat_lt.computablePred).computable_of_manyOneReducible
    ⟨fun p ↦ (decListNat p.2, p.1.2),
      (computable_decListNat.comp Computable.snd).pair (Computable.snd.comp Computable.fst),
      fun _ ↦ Iff.rfl⟩

/-- For computable `R`, `baireNoLeftSmallerBranch R` is lightface $\Pi^1_1$. -/
theorem isLightfacePi11_baireNoLeftSmallerBranch
    {R : ℕ × List ℕ → Bool} (hR : Computable R) :
    PaperLib.Descriptive.IsLightfacePi11 (baireNoLeftSmallerBranch R) := by
  let WFSub : Set (ℕ × List ℕ) := {q : ℕ × List ℕ |
    _root_.Descriptive.Tree.IsWellFounded
      (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) q.2)}
  let Cond : Set ((ℕ × List ℕ) × ℕ) := {p : (ℕ × List ℕ) × ℕ | baireCondPred p}
  have hCond_compl_pi11 : PaperLib.Descriptive.IsLightfacePi11 Condᶜ :=
    PaperLib.Descriptive.IsLightfacePi11.of_computablePred computablePred_baireCondPred.not
  have hWF_pull_pi11 : PaperLib.Descriptive.IsLightfacePi11
      ((fun p : (ℕ × List ℕ) × ℕ ↦ (p.1.1, decListNat p.2)) ⁻¹' WFSub) :=
    (isLightfacePi11_wellFounded_kleeneTree_subAt hR).preimage_of_computable
      ((Computable.fst.comp Computable.fst).pair (computable_decListNat.comp Computable.snd))
  have hEq : baireNoLeftSmallerBranch R = {q : ℕ × List ℕ | ∀ k : ℕ,
      (q, k) ∈ Condᶜ ∪ (fun p : (ℕ × List ℕ) × ℕ ↦ (p.1.1, decListNat p.2)) ⁻¹' WFSub} := by
    ext ⟨x, u⟩; simp only [mem_baireNoLeftSmallerBranch_iff, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_compl_iff, Set.mem_preimage, Cond, baireCondPred, WFSub]
    constructor
    · intro h k; by_cases hcond : listLexPred (decListNat k, u)
      · exact Or.inr (h _ hcond.1 ((listLexPred_iff hcond.1).mp hcond))
      · exact Or.inl hcond
    · intro h v hv hlex
      rcases by simpa [decListNat, Encodable.encodek] using h (Encodable.encode v) with
          hnot | hwf
      · exact False.elim (hnot ((listLexPred_iff hv).mpr hlex))
      · exact hwf
  rw [hEq]; exact (hCond_compl_pi11.union hWF_pull_pi11).forall_nat

private lemma mem_kleeneTree_subAt_illFounded_iff (R : ℕ × List ℕ → Bool) (x : ℕ) (u : List ℕ) :
    ¬ _root_.Descriptive.Tree.IsWellFounded
        (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R x) u) ↔
      ∃ α : ℕ → ℕ, (x, α) ∈ pi01BaireRelation R ∧
        List.ofFn (fun i : Fin u.length ↦ α i) = u := by
  simp only [_root_.Descriptive.Tree.not_isWellFounded_iff, _root_.Descriptive.Tree.mem_subAt,
    mem_pi01BaireRelation_iff]; constructor
  · rintro ⟨β, hβ⟩
    refine ⟨PiNat.prependWord u β, fun m ↦ ?_,
      (ofFn_prependWord_take u β le_rfl).trans List.take_length⟩
    rcases le_or_gt m u.length with hle | hlt
    · exact _root_.Descriptive.Tree.mem_of_prefix
        ((ofFn_prependWord_take u β hle).symm ▸ List.take_prefix m u) (by simpa using hβ 0)
    · have happ : List.ofFn (fun i : Fin m ↦ PiNat.prependWord u β i) =
          u ++ List.ofFn (fun i : Fin (m - u.length) ↦ β i) :=
        List.ext_getElem (by simp; omega) fun i hi₁ _ ↦ by
          by_cases hiu : i < u.length
          · simp [List.getElem_append_left hiu, PiNat.prependWord_apply_of_lt hiu]
          · simp [List.getElem_append_right (Nat.not_lt.mp hiu),
              PiNat.prependWord_apply_of_le (Nat.not_lt.mp hiu)]
      exact happ ▸ hβ (m - u.length)
  · rintro ⟨α, hαF, hαu⟩; refine ⟨fun k ↦ α (u.length + k), fun m ↦ ?_⟩
    have happ : u ++ List.ofFn (fun i : Fin m ↦ α (u.length + i)) =
        List.ofFn (fun i : Fin (u.length + m) ↦ α i) :=
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by
        by_cases hiu : i < u.length
        · have hαi : u[i] = α i := by
            simpa [hiu] using (congrArg (fun l : List ℕ ↦ l[i]?) hαu).symm
          simp [List.getElem_append_left hiu, hαi]
        · simp [List.getElem_append_right (Nat.not_lt.mp hiu)]; congr 1; omega
    exact happ ▸ hαF (u.length + m)

/-- `baireLeftmostPrefixSet R` equals extendable prefixes `∩` `baireNoLeftSmallerBranch R`. -/
theorem baireLeftmostPrefixSet_eq_inter (R : ℕ × List ℕ → Bool) :
    baireLeftmostPrefixSet R =
      {q : ℕ × List ℕ | ¬ _root_.Descriptive.Tree.IsWellFounded
        (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) q.2)} ∩
        baireNoLeftSmallerBranch R := by
  let F := pi01BaireRelation R; let α_star := _root_.Descriptive.baireLeftmostSelector F
  have hF_closed := isClosed_pi01BaireRelation R; ext ⟨x, u⟩
  simp only [mem_baireLeftmostPrefixSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_baireNoLeftSmallerBranch_iff]; constructor
  · rintro ⟨hx, hu⟩
    have hx' : ∃ α : ℕ → ℕ, (x, α) ∈ F := let ⟨⟨_, α⟩, h, heq⟩ := hx; ⟨α, heq ▸ h⟩
    have hmem := _root_.Descriptive.mem_baireLeftmostSelector_of_isClosed hF_closed hx'
    have hleast := _root_.Descriptive.isLeast_toLex_baireLeftmostSelector_of_isClosed hF_closed hx'
    refine ⟨(mem_kleeneTree_subAt_illFounded_iff R x u).mpr ⟨α_star x, hmem, hu⟩,
      fun v hv hlex ↦ ?_⟩
    by_contra hwf; obtain ⟨β, hβF, hβv⟩ := (mem_kleeneTree_subAt_illFounded_iff R x v).mp hwf
    exact not_lt.mpr (hleast.2 ⟨β, hβF, rfl⟩) (toLex_lt_of_prefix_lex hv hβv hu hlex)
  · rintro ⟨hext, hno⟩
    obtain ⟨α, hαF, hαu⟩ := (mem_kleeneTree_subAt_illFounded_iff R x u).mp hext
    have hx' : ∃ α' : ℕ → ℕ, (x, α') ∈ F := ⟨α, hαF⟩
    refine ⟨⟨(x, α), hαF, rfl⟩, ?_⟩
    let w : List ℕ := List.ofFn (fun i : Fin u.length ↦ α_star x i)
    have hwlen : w.length = u.length := List.length_ofFn
    rcases list_lex_trichotomous hwlen with hwu | hw_eq | huw
    · exact False.elim ((mem_kleeneTree_subAt_illFounded_iff R x w).mpr
        ⟨α_star x, _root_.Descriptive.mem_baireLeftmostSelector_of_isClosed hF_closed hx',
          by simp [w]⟩
        (hno w hwlen hwu))
    · exact hw_eq
    · exact False.elim (not_lt.mpr
        ((_root_.Descriptive.isLeast_toLex_baireLeftmostSelector_of_isClosed
          hF_closed hx').2 ⟨α, hαF, rfl⟩) (toLex_lt_of_prefix_lex hwlen.symm hαu
        (by simp [w, α_star, F]) huw))

/-- **Lightface $\Pi^0_1$ uniformization on Baire space (`ℕ × (ℕ → ℕ)`)**. -/
theorem effectivePi01Baire_uniformization {R : ℕ × List ℕ → Bool} (hR : Computable R) :
    let F := pi01BaireRelation R; let α_star := _root_.Descriptive.baireLeftmostSelector F
    IsClosed F ∧ _root_.Descriptive.IsUniformization
        {p : ℕ × (ℕ → ℕ) | p.1 ∈ Prod.fst '' F ∧ p.2 = α_star p.1} F ∧
      (∀ x ∈ Prod.fst '' F, IsLeast (toLex '' {α : ℕ → ℕ | (x, α) ∈ F}) (toLex (α_star x))) ∧
      Prod.fst '' F =
        {x : ℕ | ¬ _root_.Descriptive.Tree.IsWellFounded (PaperLib.Descriptive.kleeneTree R x)} ∧
      PaperLib.Descriptive.IsLightfaceSigma11 (Prod.fst '' F) ∧
      PaperLib.Descriptive.IsLightfaceSigma11 {q : ℕ × List ℕ |
        ¬ _root_.Descriptive.Tree.IsWellFounded
          (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) q.2)} ∧
      PaperLib.Descriptive.IsLightfacePi11 (baireNoLeftSmallerBranch R) ∧
      baireLeftmostPrefixSet R = {q : ℕ × List ℕ | ¬ _root_.Descriptive.Tree.IsWellFounded
        (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) q.2)} ∩
        baireNoLeftSmallerBranch R := by
  intro F α_star
  have hF_closed := isClosed_pi01BaireRelation R
  have hfst_sig11 : PaperLib.Descriptive.IsLightfaceSigma11 (Prod.fst '' F) := by
    rw [PaperLib.Descriptive.isLightfaceSigma11_iff_exists_computable]
    refine ⟨fun p ↦ !(R p), Primrec.not.to_comp.comp hR, fun x ↦ ?_⟩
    simp only [F, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
      mem_pi01BaireRelation_iff_forall_false, Bool.not_eq_true']
  have hExtSub_sig11 : PaperLib.Descriptive.IsLightfaceSigma11 {q : ℕ × List ℕ |
      ¬ _root_.Descriptive.Tree.IsWellFounded
        (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) q.2)} := by
    rw [PaperLib.Descriptive.isLightfaceSigma11_iff]
    exact (isLightfacePi11_wellFounded_kleeneTree_subAt hR).of_manyOneReducible
      ⟨id, Computable.id, fun _ ↦ by simp⟩
  exact ⟨hF_closed, isUniformization_eq_fst_image _
      (_root_.Descriptive.isUniformization_baireLeftmostSelector_of_isClosed hF_closed),
    fun x hx ↦ _root_.Descriptive.isLeast_toLex_baireLeftmostSelector_of_isClosed hF_closed
      (let ⟨⟨_, α⟩, h, heq⟩ := hx; ⟨α, heq ▸ h⟩),
    fst_image_pi01BaireRelation_eq R, hfst_sig11, hExtSub_sig11,
    isLightfacePi11_baireNoLeftSmallerBranch hR, baireLeftmostPrefixSet_eq_inter R⟩

/-- **Unified Kondo–Novikov and lightface $\Pi^0_1$ uniformization theorem**. -/
theorem kondosNovikov_pi01Lightface_uniformization
    {X : Type u} [TopologicalSpace X] [PolishSpace X] :
    (∀ {F : Set (X × (ℕ → ℕ))}, IsClosed F →
      let F_star : Set (X × (ℕ → ℕ)) :=
        {p : X × (ℕ → ℕ) | p.1 ∈ Prod.fst '' F ∧
          p.2 = _root_.Descriptive.baireLeftmostSelector F p.1}
      _root_.Descriptive.IsUniformization F_star F ∧
        _root_.Descriptive.IsProjectiveSigma 1 (Prod.fst '' F) ∧
        Measurable[_root_.Descriptive.sigmaAlgebraGeneratedByProjectiveSigma 1 X]
          (_root_.Descriptive.baireLeftmostSelector F) ∧
            _root_.Descriptive.IsProjectivePi 1 F_star) ∧
    (∀ {R : ℕ × List Bool → Bool}, Computable R →
      let F := pi01CantorRelation R; let α_star := cantorLeftmostSelector F
      IsClosed F ∧ _root_.Descriptive.IsUniformization
          {p : ℕ × (ℕ → Bool) | p.1 ∈ Prod.fst '' F ∧ p.2 = α_star p.1} F ∧
        (∀ x ∈ Prod.fst '' F, IsLeast (toLex '' {α : ℕ → Bool | (x, α) ∈ F}) (toLex (α_star x))) ∧
        (∀ x : ℕ, x ∈ Prod.fst '' F ↔
          ∀ m : ℕ, ∃ u : List Bool, u.length = m ∧ ∀ k ≤ m, R (x, u.take k) = false) ∧
        TauCeti.ArithmeticalHierarchy.IsPi ∅ 1 (· ∈ Prod.fst '' F) ∧
        PaperLib.Descriptive.IsLightfaceDelta11 (Prod.fst '' F) ∧
        TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (· ∈ cantorLeftmostPrefixSet R) ∧
        PaperLib.Descriptive.IsLightfaceDelta11 (cantorLeftmostPrefixSet R)) ∧
    (∀ {R : ℕ × List ℕ → Bool}, Computable R →
      let F := pi01BaireRelation R; let α_star := _root_.Descriptive.baireLeftmostSelector F
      IsClosed F ∧ _root_.Descriptive.IsUniformization
          {p : ℕ × (ℕ → ℕ) | p.1 ∈ Prod.fst '' F ∧ p.2 = α_star p.1} F ∧
        (∀ x ∈ Prod.fst '' F, IsLeast (toLex '' {α : ℕ → ℕ | (x, α) ∈ F}) (toLex (α_star x))) ∧
        Prod.fst '' F =
          {x : ℕ | ¬ _root_.Descriptive.Tree.IsWellFounded (PaperLib.Descriptive.kleeneTree R x)} ∧
        PaperLib.Descriptive.IsLightfaceSigma11 (Prod.fst '' F) ∧
        PaperLib.Descriptive.IsLightfaceSigma11 {q : ℕ × List ℕ |
          ¬ _root_.Descriptive.Tree.IsWellFounded
            (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) q.2)} ∧
        PaperLib.Descriptive.IsLightfacePi11 (baireNoLeftSmallerBranch R) ∧
        baireLeftmostPrefixSet R = {q : ℕ × List ℕ | ¬ _root_.Descriptive.Tree.IsWellFounded
          (_root_.Descriptive.Tree.subAt (PaperLib.Descriptive.kleeneTree R q.1) q.2)} ∩
          baireNoLeftSmallerBranch R) :=
  ⟨fun hF ↦ kondosNovikov_closed_coanalytic_uniformization hF,
    fun hR ↦ effectivePi01Cantor_uniformization hR,
    fun hR ↦ effectivePi01Baire_uniformization hR⟩

end KondoNovikovPi01

/-! ### 4. Non-Degenerate Witnesses & Sharpness -/

section WitnessesAndSharpness

/-- Positive Polish Borel-injection witness via the Cantor-to-Baire embedding. -/
private theorem lusinSouslin_cantorToBaire_witness :
    let f : (ℕ → Bool) → (ℕ → ℕ) := fun α n ↦ if α n then 1 else 0
    MeasurableSet (Set.range f) ∧ Set.range f = {β : ℕ → ℕ | ∀ n : ℕ, β n = 0 ∨ β n = 1} ∧
      ∃ e : (ℕ → Bool) ≃ᵐ Set.range f, ∀ α : ℕ → Bool, (e α : ℕ → ℕ) = f α := by
  let f : (ℕ → Bool) → (ℕ → ℕ) := fun α n ↦ if α n then 1 else 0
  let g0 : Bool → ℕ := fun b ↦ if b then 1 else 0
  have hf_cont : Continuous f :=
    continuous_pi fun n ↦ (continuous_of_discreteTopology (f := g0)).comp (continuous_apply n)
  have hf_inj : Function.Injective f := fun α β h ↦ funext fun n ↦ by
    have hn := congrFun h n; cases hα : α n <;> cases hβ : β n <;> simp [f, hα, hβ] at hn ⊢
  have hrange : Set.range f = {β : ℕ → ℕ | ∀ n : ℕ, β n = 0 ∨ β n = 1} := by
    ext β; simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    refine ⟨fun ⟨α, hα⟩ n ↦ hα ▸ by cases α n <;> simp,
      fun hβ ↦ ⟨fun n ↦ decide (β n = 1), funext fun n ↦ by rcases hβ n with h | h <;> simp [h]⟩⟩
  obtain ⟨hmeas, _, _, e, he⟩ :=
    lusinSouslin_injectiveBorel_hasBorelRange hf_cont.measurable hf_inj
  exact ⟨hmeas, hrange, e, he⟩

/-- Discontinuous Borel-injection witness on `ℝ` swapping `0` and `1`. -/
private theorem lusinSouslin_swapZeroOne_real_witness :
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else if x = 1 then 0 else x
    Measurable f ∧ Function.Injective f ∧ ¬ Continuous f ∧
      MeasurableSet (f '' Set.Icc (0 : ℝ) 2) := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else if x = 1 then 0 else x
  have hf_eq : f = Set.piecewise {0} (fun _ ↦ (1 : ℝ))
      (Set.piecewise {1} (fun _ ↦ (0 : ℝ)) id) := by
    ext x; simp only [f, Set.piecewise, Set.mem_singleton_iff]; split_ifs <;> rfl
  have hf_meas : Measurable f := hf_eq ▸ Measurable.piecewise (measurableSet_singleton 0)
    measurable_const
    (Measurable.piecewise (measurableSet_singleton 1) measurable_const measurable_id)
  have hf_inj : Function.Injective f := fun x y h ↦ by
    dsimp only [f] at h; by_cases hx0 : x = 0 <;> by_cases hx1 : x = 1 <;>
      by_cases hy0 : y = 0 <;> by_cases hy1 : y = 1 <;> simp_all
  have hf_ncont : ¬ Continuous f := fun hcont ↦ by
    let s : ℕ → ℝ := fun n ↦ (n + 2 : ℝ)⁻¹
    have hs_tend : Tendsto s atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfs : ∀ n : ℕ, f (s n) = s n := fun n ↦ by
      have hlt1 : s n < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ n from by positivity])
      simp [f, ne_of_gt (show (0 : ℝ) < s n by positivity), ne_of_lt hlt1]
    have h01 : f 0 = 0 :=
      tendsto_nhds_unique ((hcont.tendsto 0).comp hs_tend) (hs_tend.congr fun n ↦ (hfs n).symm)
    simp [f] at h01
  exact ⟨hf_meas, hf_inj, hf_ncont,
    (lusinSouslin_injectiveBorel_hasBorelRange hf_meas hf_inj).2.2.1 measurableSet_Icc⟩

/-- Non-single-valued countable-section relation witness on `ℝ × ℕ`. -/
private theorem lusinNovikov_aboveRealNat_witness :
    let R : Set (ℝ × ℕ) := {p : ℝ × ℕ | 0 ≤ p.1 ∧ p.1 ≤ (p.2 : ℝ)}
    let D : ℕ → Set ℝ := fun n ↦ Set.Icc (0 : ℝ) n
    let f : ℕ → ℝ → ℕ := fun n _ ↦ n
    MeasurableSet R ∧ Prod.fst '' R = Set.Ici (0 : ℝ) ∧
      (∀ x : ℝ, (_root_.Descriptive.verticalSection R x).Countable) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), (_root_.Descriptive.verticalSection R x).Infinite) ∧
      Measurable (Nat.ceil : ℝ → ℕ) ∧ (∀ x ∈ Prod.fst '' R, (x, Nat.ceil x) ∈ R) ∧
      (∀ n : ℕ, MeasurableSet (D n) ∧ Measurable (f n)) ∧
      R = (⋃ n : ℕ, {p : ℝ × ℕ | p.1 ∈ D n ∧ p.2 = f n p.1}) ∧
      Pairwise (fun m n ↦ Disjoint {p : ℝ × ℕ | p.1 ∈ D m ∧ p.2 = f m p.1}
        {p : ℝ × ℕ | p.1 ∈ D n ∧ p.2 = f n p.1}) := by
  intro R D f
  have hR_closed : IsClosed R := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst (continuous_of_discreteTopology.comp continuous_snd))
  have hfst : Prod.fst '' R = Set.Ici (0 : ℝ) := by
    ext x; simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, R,
      Set.mem_ofPred_eq, Set.mem_Ici]
    exact ⟨fun ⟨_, h0, _⟩ ↦ h0, fun h0 ↦ ⟨Nat.ceil x, h0, Nat.le_ceil x⟩⟩
  have hinf : ∀ x ∈ Set.Ici (0 : ℝ), (_root_.Descriptive.verticalSection R x).Infinite := fun x hx ↦
    Set.infinite_of_forall_exists_gt fun n ↦ by
      obtain ⟨m, hm⟩ := exists_nat_gt (max x n)
      exact ⟨m, ⟨hx, (le_max_left x n).trans hm.le⟩,
        by exact_mod_cast (le_max_right x (n : ℝ)).trans_lt hm⟩
  have hceil_meas : Measurable (Nat.ceil : ℝ → ℕ) := measurable_to_countable' fun n ↦ by
    cases n with
    | zero => exact (show (Nat.ceil : ℝ → ℕ) ⁻¹' {0} = Set.Iic 0 by ext x; simp) ▸
        measurableSet_Iic
    | succ n =>
      exact (show (Nat.ceil : ℝ → ℕ) ⁻¹' {n + 1} = Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ) by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc,
          Nat.ceil_eq_iff (Nat.succ_ne_zero n), Nat.succ_eq_add_one, Nat.add_sub_cancel_right,
          Nat.cast_add, Nat.cast_one]) ▸ measurableSet_Ioc
  have hcov : R = ⋃ n : ℕ, {p : ℝ × ℕ | p.1 ∈ D n ∧ p.2 = f n p.1} := by
    ext ⟨x, n⟩; simp only [R, D, f, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Icc]
    exact ⟨fun ⟨h0, hxn⟩ ↦ ⟨n, ⟨h0, hxn⟩, rfl⟩, fun ⟨m, ⟨h0, hxm⟩, hnm⟩ ↦ hnm ▸ ⟨h0, hxm⟩⟩
  exact ⟨hR_closed.measurableSet, hfst, fun _ ↦ Set.to_countable _, hinf, hceil_meas,
    fun x hx ↦ ⟨by rw [hfst] at hx; exact hx, Nat.le_ceil x⟩,
    fun _ ↦ ⟨measurableSet_Icc, measurable_const⟩, hcov,
    fun _ _ hmn ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ hm hn ↦ hmn (hm.2.symm.trans hn.2)⟩

/-- Concrete closed lightface $\Pi^0_1$ witness on `ℕ × (ℕ → ℕ)`. -/
private theorem kondosNovikov_thresholdBaire_witness :
    let R : ℕ × List ℕ → Bool := fun p ↦
      (p.1 == 0) || (decide (0 < p.2.length) && decide (p.2.getD 0 0 < p.1))
    let F := pi01BaireRelation R
    Computable R ∧ IsClosed F ∧ Prod.fst '' F = {x : ℕ | 0 < x} ∧
      ∀ x : ℕ, 0 < x →
        _root_.Descriptive.baireLeftmostSelector F x = fun n ↦ if n = 0 then x else 0 := by
  intro R F
  have hR_comp : Computable R := by
    have hp : PrimrecPred
        (fun p : ℕ × List ℕ ↦ p.1 = 0 ∨ (0 < p.2.length ∧ p.2.getD 0 0 < p.1)) :=
      (Primrec.eq.comp Primrec.fst (Primrec.const 0)).or
        ((Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.snd)).and
          (Primrec.nat_lt.comp ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0))
            Primrec.fst))
    exact (Primrec.ite hp (Primrec.const true) (Primrec.const false)).to_comp.of_eq fun p ↦ by
      dsimp only [R]; by_cases h1 : p.1 = 0 <;> by_cases h2 : 0 < p.2.length <;> simp [h1, h2]
  have hF_closed := isClosed_pi01BaireRelation R
  have hF_iff : ∀ (x : ℕ) (α : ℕ → ℕ), (x, α) ∈ F ↔ 0 < x ∧ x ≤ α 0 := fun x α ↦ by
    rw [mem_pi01BaireRelation_iff_forall_false]; constructor
    · intro h; have h1 : ¬ x = 0 ∧ x ≤ α 0 := by simpa [R] using h 1
      exact ⟨Nat.pos_of_ne_zero h1.1, h1.2⟩
    · rintro ⟨hxpos, hxle⟩ m; cases m with
      | zero => simp [R, Nat.ne_of_gt hxpos] | succ _ => simpa [R, Nat.ne_of_gt hxpos] using hxle
  have hfst : Prod.fst '' F = {x : ℕ | 0 < x} := by
    ext x; simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, hF_iff,
      Set.mem_ofPred_eq]; exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨fun _ ↦ x, hx, le_rfl⟩⟩
  have hsel : ∀ x : ℕ, 0 < x →
      _root_.Descriptive.baireLeftmostSelector F x = fun n ↦ if n = 0 then x else 0 := fun x hx ↦ by
    let α₀ : ℕ → ℕ := fun n ↦ if n = 0 then x else 0
    have hx_ex : ∃ α : ℕ → ℕ, (x, α) ∈ F := ⟨α₀, (hF_iff x α₀).mpr ⟨hx, le_rfl⟩⟩
    have hmem := _root_.Descriptive.mem_baireLeftmostSelector_of_isClosed hF_closed hx_ex
    have hle_lex : toLex (_root_.Descriptive.baireLeftmostSelector F x) ≤ toLex α₀ :=
      (_root_.Descriptive.isLeast_toLex_baireLeftmostSelector_of_isClosed hF_closed hx_ex).2
        ⟨α₀, (hF_iff x α₀).mpr ⟨hx, le_rfl⟩, rfl⟩
    have hval : ∀ n : ℕ, _root_.Descriptive.baireLeftmostSelector F x n = α₀ n := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hnpos
        · refine le_antisymm ?_ ((hF_iff x _).mp hmem).2
          by_contra! hlt
          exact not_lt.mpr hle_lex (show Pi.Lex (· < ·) (· < ·) α₀ _ from
            ⟨0, fun _ hj ↦ False.elim (Nat.not_lt_zero _ hj), hlt⟩)
        · by_contra hne
          have hne0 : _root_.Descriptive.baireLeftmostSelector F x n ≠ 0 := by
            simpa [α₀, hnpos.ne'] using hne
          refine not_lt.mpr hle_lex (show Pi.Lex (· < ·) (· < ·) α₀ _ from
            ⟨n, fun j hj ↦ (ih j hj).symm,
              by simpa [α₀, hnpos.ne'] using Nat.pos_of_ne_zero hne0⟩)
    exact funext hval
  exact ⟨hR_comp, hF_closed, hfst, hsel⟩

/-- **Negative sharpness witness for Lusin–Novikov and Kondo–Novikov**: a closed relation on Baire
space with an uncountable section and no Borel uniformization. -/
theorem exists_isClosed_not_borelUniformizable_baire :
    ∃ E : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed E ∧ ¬ MeasurableSet (Prod.fst '' E) ∧
      (¬ ∃ S : Set ((ℕ → ℕ) × (ℕ → ℕ)), MeasurableSet S ∧ _root_.Descriptive.IsUniformization S E) ∧
      (∃ x : ℕ → ℕ, ¬ (_root_.Descriptive.verticalSection E x).Countable) := by
  obtain ⟨E, hE_closed, hE_not_meas⟩ := exists_isClosed_fst_image_not_measurableSet_baire
  have hno_unif : ¬ ∃ S : Set ((ℕ → ℕ) × (ℕ → ℕ)),
      MeasurableSet S ∧ _root_.Descriptive.IsUniformization S E := by
    rintro ⟨S, hS_meas, hS_unif⟩
    have hfst_S := lusinNovikov_measurableSet_fst_image hS_meas fun x ↦
      Set.Subsingleton.countable fun _ hy₁ _ hy₂ ↦ hS_unif.eq_of_mem hy₁ hy₂
    rw [hS_unif.image_fst_eq] at hfst_S; exact hE_not_meas hfst_S
  have hunc : ∃ x : ℕ → ℕ, ¬ (_root_.Descriptive.verticalSection E x).Countable := by
    by_contra hcnt; push Not at hcnt
    exact hE_not_meas (lusinNovikov_measurableSet_fst_image hE_closed.measurableSet hcnt)
  exact ⟨E, hE_closed, hE_not_meas, hno_unif, hunc⟩

/-- **Master witness and sharpness bundle** across all uniformization theorems. -/
private theorem lusinUniformization_witness :
    (let f : (ℕ → Bool) → (ℕ → ℕ) := fun α n ↦ if α n then 1 else 0;
      MeasurableSet (Set.range f) ∧
        ∃ e : (ℕ → Bool) ≃ᵐ Set.range f, ∀ α : ℕ → Bool, (e α : ℕ → ℕ) = f α) ∧
    (∃ R : Set (ℝ × ℕ), MeasurableSet R ∧ Prod.fst '' R = Set.Ici (0 : ℝ) ∧
      (∀ x : ℝ, (_root_.Descriptive.verticalSection R x).Countable) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), (_root_.Descriptive.verticalSection R x).Infinite) ∧
      ∃ (D : ℕ → Set ℝ) (f : ℕ → ℝ → ℕ), (∀ n : ℕ, MeasurableSet (D n) ∧ Measurable (f n)) ∧
        R = (⋃ n : ℕ, {p : ℝ × ℕ | p.1 ∈ D n ∧ p.2 = f n p.1}) ∧
        Pairwise (fun m n ↦ Disjoint {p : ℝ × ℕ | p.1 ∈ D m ∧ p.2 = f m p.1}
          {p : ℝ × ℕ | p.1 ∈ D n ∧ p.2 = f n p.1})) ∧
    (∃ R : ℕ × List ℕ → Bool, Computable R ∧ IsClosed (pi01BaireRelation R) ∧
      Prod.fst '' pi01BaireRelation R = {x : ℕ | 0 < x} ∧ ∀ x : ℕ, 0 < x →
        _root_.Descriptive.baireLeftmostSelector (pi01BaireRelation R) x =
          fun n ↦ if n = 0 then x else 0) ∧
    (∃ f : (ℕ → ℕ) → (ℕ → ℕ),
      Continuous f ∧ ¬ Function.Injective f ∧ ¬ MeasurableSet (Set.range f)) ∧
    (∃ E : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed E ∧ ¬ MeasurableSet (Prod.fst '' E) ∧
      (¬ ∃ S : Set ((ℕ → ℕ) × (ℕ → ℕ)), MeasurableSet S ∧ _root_.Descriptive.IsUniformization S E) ∧
      (∃ x : ℕ → ℕ, ¬ (_root_.Descriptive.verticalSection E x).Countable)) := by
  rcases lusinSouslin_cantorToBaire_witness with ⟨hA, _, hE⟩
  rcases lusinNovikov_aboveRealNat_witness with ⟨h1, h2, h3, h4, _, _, h7, h8, h9⟩
  rcases kondosNovikov_thresholdBaire_witness with ⟨k1, k2, k3, k4⟩
  exact ⟨⟨hA, hE⟩, ⟨{p : ℝ × ℕ | 0 ≤ p.1 ∧ p.1 ≤ (p.2 : ℝ)},
      h1, h2, h3, h4, fun n ↦ Set.Icc (0 : ℝ) n, fun n _ ↦ n, h7, h8, h9⟩,
    ⟨_, k1, k2, k3, k4⟩, exists_continuous_not_measurableSet_range_baire,
    exists_isClosed_not_borelUniformizable_baire⟩

end WitnessesAndSharpness

end PaperLib.Descriptive

end
