module

public import PaperLib.Dynamics.OrbitEquivalence.FiniteSubset
public import PaperLib.Dynamics.Ergodic.TreeableEquivalence.BundleTransport

import PaperLib.SetTheory.Descriptive.BorelGraph

/-!
# Fiberwise Power Bundles, Almost-Equality Classes, and the Almost-Stability Conjecture

Develops fiberwise power bundles (`PaperLib.Setoid.BorelBundle.PowerCarrier`,
`PaperLib.Setoid.BorelBundle.powerBundle`), fiberwise almost equality
(`PaperLib.Setoid.BorelBundle.AlmostEqual`), stable almost-equality class bundles
(`PaperLib.Setoid.BorelBundle.IsStableAlmostEqClass`,
`PaperLib.Setoid.BorelBundle.stableAlmostEqBundle`), and equivariant power/vertex-transport lemmas,
states the pmp almost-stability and finite-index treeability conjectures
(`PaperLib.Setoid.PmpAlmostStabilityConjecture`, `PaperLib.Setoid.FiniteIndexTreeabilityConjecture`)
with universe-polymorphic elimination theorems, and proves unconditional smooth base cases under
standard Lean axioms. (Universe and orbit-equivalence bundle transport live in
`PaperLib.Dynamics.Ergodic.TreeableEquivalence.BundleTransport`; non-smooth pmp witnesses on
Cantor space live in `PaperLib.Dynamics.Ergodic.TreeableEquivalence.CantorAlmostStability`.)

## Main declarations

- `PaperLib.Setoid.BorelBundle.PowerCarrier`, `PaperLib.Setoid.BorelBundle.incidenceSet`,
  `PaperLib.Setoid.BorelBundle.instMeasurableSpacePowerCarrier`,
  `PaperLib.Setoid.BorelBundle.powerAct`, `PaperLib.Setoid.BorelBundle.powerBundle`: fiberwise
  power σ-algebra, Lusin–Novikov binary coding, and standard Borel `R`-bundle packaging.
- `PaperLib.Setoid.BorelBundle.AlmostEqual`,
  `PaperLib.Setoid.BorelBundle.measurableSet_almostEqual_fiberProd`,
  `PaperLib.Setoid.BorelBundle.IsStableAlmostEqClass`,
  `PaperLib.Setoid.BorelBundle.stableAlmostEqBundle`,
  `PaperLib.Setoid.BorelBundle.isCountable_stableAlmostEqBundle`,
  `PaperLib.Setoid.BorelBundleEquiv.powerBundleEquiv`,
  `PaperLib.Setoid.BorelBundle.comapOrbitPowerEquiv`: almost equality and functoriality of stable
  classes.
- `PaperLib.Setoid.BorelGraphBundle.transportVert`,
  `PaperLib.Setoid.BorelGraphBundle.ofFiberProdSubbundle`: vertex transport and fibered-product
  subbundle graph packaging.
- `PaperLib.Setoid.IsPmpTreeable`, `PaperLib.Setoid.PmpAlmostStabilityConjecture`,
  `PaperLib.Setoid.FiniteIndexTreeabilityConjecture`,
  `PaperLib.Setoid.PmpAlmostStabilityConjecture.elim`,
  `PaperLib.Setoid.FiniteIndexTreeabilityConjecture.isPmpTreeable`: pmp treeability and
  universe-polymorphic conjecture eliminators.
- `PaperLib.Setoid.IsSmooth.exists_isQuasiPeriodicTree_stableAlmostEqBundle`,
  `PaperLib.Setoid.IsSmooth.of_hasFiniteIndex`,
  `PaperLib.Setoid.IsSmooth.isTreeableBorel_of_hasFiniteIndex`: unconditional smooth base cases.

## References

- W. Dicks and M. J. Dunwoody, *Groups Acting on Graphs*, Cambridge University Press, 1989.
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

universe u v w

namespace PaperLib.Setoid

open _root_.Setoid

namespace BorelBundle
section PowerCarrierAndSigmaAlgebra
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}

/-- Fiberwise power-set total space `E.PowerCarrier = Σ x : X, Set (E.Fiber x)` of `E`. -/
@[expose] def PowerCarrier (E : BorelBundle.{u, v} R) : Type (max u v) :=
  Σ x : X, Set (E.Fiber x)

/-- Constructor pairing a base point `x : X` with a subset `u : Set (E.Fiber x)`. -/
@[expose] def PowerCarrier.mk {E : BorelBundle.{u, v} R} (x : X) (u : Set (E.Fiber x)) :
    E.PowerCarrier :=
  ⟨x, u⟩

/-- Base projection `E.PowerCarrier → X` sending `⟨x, u⟩` to `x`. -/
@[expose] def PowerCarrier.base {E : BorelBundle.{u, v} R} (p : E.PowerCarrier) : X := p.1

/-- Fiber subset `Set (E.Fiber p.base)` carried by `p : E.PowerCarrier`. -/
@[expose] def PowerCarrier.subset {E : BorelBundle.{u, v} R} (p : E.PowerCarrier) :
    Set (E.Fiber p.base) :=
  p.2

lemma PowerCarrier.mk_def {E : BorelBundle.{u, v} R} (x : X) (u : Set (E.Fiber x)) :
    (PowerCarrier.mk x u : E.PowerCarrier) = ⟨x, u⟩ := rfl

lemma PowerCarrier.base_def {E : BorelBundle.{u, v} R} (p : E.PowerCarrier) : p.base = p.1 := rfl

lemma PowerCarrier.subset_def {E : BorelBundle.{u, v} R} (p : E.PowerCarrier) :
    p.subset = p.2 := rfl

@[simp, grind =] lemma PowerCarrier.base_mk {E : BorelBundle.{u, v} R} (x : X)
    (u : Set (E.Fiber x)) : (PowerCarrier.mk x u : E.PowerCarrier).base = x := rfl

@[simp, grind =] lemma PowerCarrier.subset_mk {E : BorelBundle.{u, v} R} (x : X)
    (u : Set (E.Fiber x)) : (PowerCarrier.mk x u : E.PowerCarrier).subset = u := rfl

@[simp, grind =] lemma PowerCarrier.mk_base_subset {E : BorelBundle.{u, v} R} (p : E.PowerCarrier) :
    PowerCarrier.mk p.base p.subset = p := by cases p; rfl

@[simp, grind =] lemma PowerCarrier.mk_eq_mk_iff {E : BorelBundle.{u, v} R} {x : X}
    {u v : Set (E.Fiber x)} :
    (PowerCarrier.mk x u : E.PowerCarrier) = PowerCarrier.mk x v ↔ u = v :=
  ⟨fun h ↦ eq_of_heq (Sigma.ext_iff.mp h).2, congrArg (PowerCarrier.mk x)⟩

/-- Extensionality for `E.PowerCarrier`. -/
@[ext (iff := false)] lemma PowerCarrier.ext {E : BorelBundle.{u, v} R} {p q : E.PowerCarrier}
    (hb : p.base = q.base)
    (hs : ∀ e : E.Fiber p.base, e ∈ p.subset ↔ ⟨e.1, e.2.trans hb⟩ ∈ q.subset) : p = q := by
  rcases p with ⟨x, u⟩; rcases q with ⟨y, v⟩
  change x = y at hb; subst hb; congr; ext e; exact hs e

/-- The **incidence set** `E.incidenceSet S = {p : E.PowerCarrier | ∃ e ∈ p.subset, e.1 ∈ S}`. -/
@[expose] def incidenceSet (E : BorelBundle.{u, v} R) (S : Set E.Carrier) : Set E.PowerCarrier :=
  {p : E.PowerCarrier | ∃ e ∈ p.subset, e.1 ∈ S}

lemma incidenceSet_def (E : BorelBundle.{u, v} R) (S : Set E.Carrier) :
    E.incidenceSet S = {p : E.PowerCarrier | ∃ e ∈ p.subset, e.1 ∈ S} := rfl

@[simp, grind =] lemma mem_incidenceSet {E : BorelBundle.{u, v} R} {S : Set E.Carrier}
    {p : E.PowerCarrier} : p ∈ E.incidenceSet S ↔ ∃ e ∈ p.subset, e.1 ∈ S := Iff.rfl

/-- Canonical choice-free σ-algebra on `E.PowerCarrier` generated by `base` and `incidenceSet`. -/
instance instMeasurableSpacePowerCarrier (E : BorelBundle.{u, v} R) :
    MeasurableSpace E.PowerCarrier :=
  MeasurableSpace.comap PowerCarrier.base ‹MeasurableSpace X› ⊔
    ⨆ (S : Set E.Carrier) (_ : MeasurableSet S), MeasurableSpace.generateFrom {E.incidenceSet S}

/-- The base projection `PowerCarrier.base : E.PowerCarrier → X` is measurable. -/
theorem measurable_base (E : BorelBundle.{u, v} R) : Measurable (PowerCarrier.base (E := E)) :=
  Measurable.of_comap_le le_sup_left

/-- Measurable subsets `S : Set E.Carrier` induce measurable incidence sets `E.incidenceSet S`. -/
theorem measurableSet_incidenceSet (E : BorelBundle.{u, v} R) {S : Set E.Carrier}
    (hS : MeasurableSet S) : MeasurableSet (E.incidenceSet S) := by
  have hle : MeasurableSpace.generateFrom {E.incidenceSet S} ≤ instMeasurableSpacePowerCarrier E :=
    (le_iSup₂ (f := fun (T : Set E.Carrier) (_ : MeasurableSet T) ↦
      MeasurableSpace.generateFrom {E.incidenceSet T}) S hS).trans le_sup_right
  exact hle _ (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))

/-- Universal measurability criterion for maps `Z → E.PowerCarrier`. -/
theorem measurable_into_powerCarrier_iff {E : BorelBundle.{u, v} R} {Z : Type*}
    [MeasurableSpace Z] {f : Z → E.PowerCarrier} :
    Measurable f ↔ Measurable (fun z ↦ (f z).base) ∧
      ∀ S : Set E.Carrier, MeasurableSet S →
        MeasurableSet {z : Z | ∃ e ∈ (f z).subset, e.1 ∈ S} := by
  refine ⟨fun hf ↦ ⟨E.measurable_base.comp hf, fun S hS ↦
    (E.measurableSet_incidenceSet hS).preimage hf⟩, fun ⟨hbase, hinc⟩ ↦ ?_⟩
  refine Measurable.of_le_map (sup_le ?_ (iSup₂_le fun S hS ↦ MeasurableSpace.generateFrom_le ?_))
  · rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]; exact hbase
  · rintro _ rfl; exact hinc S hS

/-- The empty-subset section `x ↦ PowerCarrier.mk x ∅` of `E.PowerCarrier` is measurable. -/
theorem measurable_mk_empty (E : BorelBundle.{u, v} R) :
    Measurable (fun x : X ↦ (PowerCarrier.mk x ∅ : E.PowerCarrier)) :=
  measurable_into_powerCarrier_iff.mpr ⟨measurable_id, fun S _ ↦ by
    have hemp : {z : X | ∃ e ∈ (PowerCarrier.mk z ∅ : E.PowerCarrier).subset, e.1 ∈ S} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, he, _⟩ ↦ Set.notMem_empty _ he
    rw [hemp]; exact MeasurableSet.empty⟩

/-- Fiberwise direct-image `R`-action on `E.PowerCarrier`: for `(x, p.base) ∈ R`, `E.powerAct p h`
transports `p.subset ⊆ E.Fiber p.base` into `E.Fiber x` along `E.fiberEquiv h`. -/
@[expose] def powerAct (E : BorelBundle.{u, v} R) {x : X} (p : E.PowerCarrier) (h : R x p.base) :
    E.PowerCarrier :=
  PowerCarrier.mk x {e : E.Fiber x | (E.fiberEquiv h).symm e ∈ p.subset}

lemma powerAct_def (E : BorelBundle.{u, v} R) {x : X} (p : E.PowerCarrier) (h : R x p.base) :
    E.powerAct p h = PowerCarrier.mk x {e : E.Fiber x | (E.fiberEquiv h).symm e ∈ p.subset} := rfl

@[simp, grind =] lemma powerAct_base (E : BorelBundle.{u, v} R) {x : X} (p : E.PowerCarrier)
    (h : R x p.base) : (E.powerAct p h).base = x := rfl

lemma powerAct_subset (E : BorelBundle.{u, v} R) {x : X} (p : E.PowerCarrier) (h : R x p.base) :
    (E.powerAct p h).subset = {e : E.Fiber x | (E.fiberEquiv h).symm e ∈ p.subset} := rfl

@[simp, grind =] lemma mem_powerAct_subset_iff {E : BorelBundle.{u, v} R} {x : X}
    {p : E.PowerCarrier} {h : R x p.base} {e : E.Fiber x} :
    e ∈ (E.powerAct p h).subset ↔ (E.fiberEquiv h).symm e ∈ p.subset := Iff.rfl

/-- Direct-image characterization of `(E.powerAct p h).subset` via `E.fiberEquiv h '' p.subset`. -/
theorem powerAct_subset_eq_image (E : BorelBundle.{u, v} R) {x : X} (p : E.PowerCarrier)
    (h : R x p.base) : (E.powerAct p h).subset = E.fiberEquiv h '' p.subset :=
  (Equiv.image_eq_preimage_symm (E.fiberEquiv h) p.subset).symm

/-- Direct-image characterization of `E.powerAct p h`. -/
theorem powerAct_eq_mk_image (E : BorelBundle.{u, v} R) {x : X} (p : E.PowerCarrier)
    (h : R x p.base) : E.powerAct p h = PowerCarrier.mk x (E.fiberEquiv h '' p.subset) := by
  rw [← E.powerAct_subset_eq_image p h]; rfl

@[simp, grind =] theorem powerAct_refl (E : BorelBundle.{u, v} R) (p : E.PowerCarrier) :
    E.powerAct p (R.refl p.base) = p := by
  rw [powerAct_def]
  have hset : {e : E.Fiber p.base | (E.fiberEquiv (R.refl p.base)).symm e ∈ p.subset} =
      p.subset := by
    ext e
    have heq : (E.fiberEquiv (R.refl p.base)).symm e = e :=
      Subtype.ext (E.act_eq_self_of_proj_eq e.1 _ e.2)
    rw [Set.mem_ofPred_eq, heq]
  rw [hset, PowerCarrier.mk_base_subset]

theorem powerAct_trans (E : BorelBundle.{u, v} R) {x y : X} (p : E.PowerCarrier)
    (hxy : R x y) (hyp : R y p.base) :
    E.powerAct (E.powerAct p hyp) hxy = E.powerAct p (R.trans hxy hyp) := by
  change PowerCarrier.mk x
      {e : E.Fiber x | (E.fiberEquiv hxy).symm e ∈ {e' : E.Fiber y |
        (E.fiberEquiv hyp).symm e' ∈ p.subset}} =
    PowerCarrier.mk x {e : E.Fiber x | (E.fiberEquiv (R.trans hxy hyp)).symm e ∈ p.subset}
  rw [PowerCarrier.mk_eq_mk_iff]; ext e
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  have heq : (E.fiberEquiv hyp).symm ((E.fiberEquiv hxy).symm e) =
      (E.fiberEquiv (R.trans hxy hyp)).symm e := Subtype.ext (E.act_act e.1 _ _)
  rw [heq]; rfl
end PowerCarrierAndSigmaAlgebra

section LusinNovikovCodingAndPowerBundle
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {R : Setoid X}

/-- Lusin–Novikov pairwise-disjoint measurable partition `G : ℕ → Set E.Carrier` of a countable
Borel `R`-bundle `E`, meeting every fiber `E.fiber x` in at most one point. -/
theorem exists_lusinNovikov_partition (E : BorelBundle.{u, v} R) (hE : E.IsCountable) :
    ∃ G : ℕ → Set E.Carrier,
      (∀ n : ℕ, MeasurableSet (G n)) ∧ Pairwise (Disjoint on G) ∧
      (⋃ n : ℕ, G n) = Set.univ ∧ ∀ (n : ℕ) (x : X), (G n ∩ E.proj ⁻¹' {x}).encard ≤ 1 := by
  have hΓ_cnt : ∀ x : X, (verticalSection (fiberGraph E.proj Set.univ) x).Countable := fun x ↦ by
    rw [verticalSection_fiberGraph, Set.univ_inter]; exact hE x
  obtain ⟨P, hP_meas, hP_sec, hP_cov⟩ :=
    (E.measurable_proj.measurableSet_fiberGraph MeasurableSet.univ)
      |>.exists_countable_encard_verticalSection_le_one hΓ_cnt
  let G₀ : ℕ → Set E.Carrier := fun n ↦ {e : E.Carrier | (E.proj e, e) ∈ P n}
  have hG₀_meas : ∀ n : ℕ, MeasurableSet (G₀ n) := fun n ↦
    (E.measurable_proj.prodMk measurable_id) (hP_meas n)
  have hG₀_cov : ∀ e : E.Carrier, ∃ n : ℕ, e ∈ G₀ n := fun e ↦ by
    have hmem : (E.proj e, e) ∈ fiberGraph E.proj Set.univ := ⟨Set.mem_univ e, rfl⟩
    rw [← hP_cov] at hmem; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem; exact ⟨n, hn⟩
  let G : ℕ → Set E.Carrier := fun n ↦ G₀ n \ ⋃ m < n, G₀ m
  have hG_meas : ∀ n : ℕ, MeasurableSet (G n) := fun n ↦
    (hG₀_meas n).diff (MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hG₀_meas m)
  have hG_disj : Pairwise (Disjoint on G) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro e hei hej
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hej.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hei.1⟩)
    · exact hei.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hej.1⟩)
  have hG_cov : (⋃ n : ℕ, G n) = Set.univ := by
    classical
    refine Set.eq_univ_of_forall fun e ↦ Set.mem_iUnion.mpr ⟨Nat.find (hG₀_cov e),
      Nat.find_spec (hG₀_cov e), fun h ↦ ?_⟩
    obtain ⟨m, hm, hem⟩ := Set.mem_iUnion₂.mp h; exact Nat.find_min (hG₀_cov e) hm hem
  have hG_sec : ∀ (n : ℕ) (x : X), (G n ∩ E.proj ⁻¹' {x}).encard ≤ 1 := fun n x ↦ by
    refine (Set.encard_le_encard ?_).trans (hP_sec n x)
    rintro e ⟨heG, rfl : E.proj e = x⟩; exact heG.1
  exact ⟨G, hG_meas, hG_disj, hG_cov, hG_sec⟩

omit [StandardBorelSpace X] in
private noncomputable def powerCode (E : BorelBundle.{u, v} R) (G : ℕ → Set E.Carrier)
    (p : E.PowerCarrier) : X × (ℕ → Bool) :=
  (p.base, fun n ↦ @ite Bool (p ∈ E.incidenceSet (G n)) (Classical.propDecidable _) true false)

omit [StandardBorelSpace X] in
private lemma powerCode_snd_eq_true_iff (E : BorelBundle.{u, v} R) (G : ℕ → Set E.Carrier)
    (p : E.PowerCarrier) (n : ℕ) :
    (powerCode E G p).2 n = true ↔ p ∈ E.incidenceSet (G n) := by
  dsimp only [powerCode]; split_ifs with hp <;> simp [hp]

private lemma measurableEmbedding_powerCode (E : BorelBundle.{u, v} R) {G : ℕ → Set E.Carrier}
    (hG_meas : ∀ n : ℕ, MeasurableSet (G n)) (hG_disj : Pairwise (Disjoint on G))
    (hG_cov : (⋃ n : ℕ, G n) = Set.univ)
    (hG_sec : ∀ (n : ℕ) (x : X), (G n ∩ E.proj ⁻¹' {x}).encard ≤ 1) :
    MeasurableEmbedding (powerCode E G) := by
  classical
  have hfib_uniq : ∀ {n : ℕ} {x : X} {v₁ v₂ : E.Carrier},
      v₁ ∈ G n → E.proj v₁ = x → v₂ ∈ G n → E.proj v₂ = x → v₁ = v₂ := fun hv₁ hx₁ hv₂ hx₂ ↦
    (Set.encard_le_one_iff_subsingleton.mp (hG_sec _ _)) ⟨hv₁, hx₁⟩ ⟨hv₂, hx₂⟩
  have hΨ_meas : Measurable (powerCode E G) := E.measurable_base.prodMk <|
    measurable_pi_iff.mpr fun n ↦ by
      have hite : (fun p : E.PowerCarrier ↦
          @ite Bool (p ∈ E.incidenceSet (G n)) (Classical.propDecidable _) true false) =
          fun p ↦ if p ∈ E.incidenceSet (G n) then true else false := funext fun _ ↦ by congr
      change Measurable fun p : E.PowerCarrier ↦
        @ite Bool (p ∈ E.incidenceSet (G n)) (Classical.propDecidable _) true false
      rw [hite]; exact Measurable.ite (E.measurableSet_incidenceSet (hG_meas n))
        measurable_const measurable_const
  have hΨ_inj : Injective (powerCode E G) := fun p q hpq ↦ by
    obtain ⟨hb, hω⟩ := Prod.ext_iff.mp hpq; refine PowerCarrier.ext hb fun e ↦ ?_
    obtain ⟨n, hen⟩ := Set.mem_iUnion.mp (hG_cov ▸ Set.mem_univ e.1)
    have hp_iff : p ∈ E.incidenceSet (G n) ↔ e ∈ p.subset :=
      ⟨fun ⟨e', he'p, he'G⟩ ↦ (Subtype.ext (hfib_uniq he'G e'.2 hen e.2) : e' = e) ▸ he'p,
        fun hep ↦ ⟨e, hep, hen⟩⟩
    have hq_iff : q ∈ E.incidenceSet (G n) ↔ ⟨e.1, e.2.trans hb⟩ ∈ q.subset :=
      ⟨fun ⟨e', he'q, he'G⟩ ↦
        (Subtype.ext (hfib_uniq he'G e'.2 hen (e.2.trans hb)) : e' = ⟨e.1, e.2.trans hb⟩) ▸ he'q,
        fun heq_sub ↦ ⟨⟨e.1, e.2.trans hb⟩, heq_sub, hen⟩⟩
    have hbit : p ∈ E.incidenceSet (G n) ↔ q ∈ E.incidenceSet (G n) := by
      rw [← powerCode_snd_eq_true_iff E G p n, ← powerCode_snd_eq_true_iff E G q n, hω]
    exact hp_iff.symm.trans (hbit.trans hq_iff)
  have hXn_meas : ∀ n : ℕ, MeasurableSet (E.proj '' G n) := fun n ↦
    E.measurable_proj.measurableSet_image_of_encard_preimage_le (hG_meas n) (hG_sec n)
  have htrue_meas : ∀ n : ℕ, MeasurableSet {q : X × (ℕ → Bool) | q.2 n = true} := fun n ↦
    ((measurable_pi_apply n).comp measurable_snd).measurableSet_eq_of_standardBorel measurable_const
  have hrange_eq : Set.range (powerCode E G) =
      ⋂ n : ℕ, {q : X × (ℕ → Bool) | q.2 n = true → q.1 ∈ E.proj '' G n} := by
    ext ⟨x, ω⟩; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨p, hp⟩ n hωn ↦ ?_, fun hdom ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
      obtain ⟨e, _, heG⟩ := (powerCode_snd_eq_true_iff E G p n).mp hωn; exact ⟨e.1, heG, e.2⟩
    · let u : Set (E.Fiber x) := {e : E.Fiber x | ∃ n : ℕ, e.1 ∈ G n ∧ ω n = true}
      refine ⟨PowerCarrier.mk x u, Prod.ext rfl (funext fun n ↦ ?_)⟩
      change (powerCode E G (PowerCarrier.mk x u)).2 n = ω n; cases hωn : ω n
      · refine Bool.eq_false_iff.mpr (mt (powerCode_snd_eq_true_iff E G _ n).mp ?_)
        rintro ⟨e, ⟨m, hem, hωm⟩, hen⟩
        obtain rfl : m = n := by by_contra hmn; exact Set.disjoint_left.mp (hG_disj hmn) hem hen
        exact Bool.false_ne_true (hωn.symm.trans hωm)
      · obtain ⟨v, hvG, hvx⟩ := hdom n hωn
        exact (powerCode_snd_eq_true_iff E G _ n).mpr ⟨⟨v, hvx⟩, ⟨n, hvG, hωn⟩, hvG⟩
  have hrange_meas : MeasurableSet (Set.range (powerCode E G)) :=
    hrange_eq ▸ MeasurableSet.iInter fun n ↦
      MeasurableSet.imp (htrue_meas n) (measurable_fst (hXn_meas n))
  have hcomap : instMeasurableSpacePowerCarrier E ≤
      MeasurableSpace.comap (powerCode E G) inferInstance := by
    refine sup_le (fun B hB ↦ ?_) (iSup₂_le fun S hS ↦ MeasurableSpace.generateFrom_le ?_)
    · obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
      exact ⟨Prod.fst ⁻¹' U, measurable_fst hU, rfl⟩
    · rintro _ rfl
      have hSG_meas : ∀ n : ℕ, MeasurableSet (E.proj '' (S ∩ G n)) := fun n ↦
        E.measurable_proj.measurableSet_image_of_encard_preimage_le (hS.inter (hG_meas n)) fun x ↦
          (Set.encard_le_encard (by rintro y ⟨⟨_, hyG⟩, hyx⟩; exact ⟨hyG, hyx⟩)).trans (hG_sec n x)
      let T : Set (X × (ℕ → Bool)) :=
        ⋃ n : ℕ, {q : X × (ℕ → Bool) | q.1 ∈ E.proj '' (S ∩ G n) ∧ q.2 n = true}
      refine ⟨T, MeasurableSet.iUnion fun n ↦ (measurable_fst (hSG_meas n)).inter (htrue_meas n),
        Set.ext fun p ↦ ?_⟩
      have hp1 : (powerCode E G p).1 = p.base := rfl
      change powerCode E G p ∈ T ↔ p ∈ E.incidenceSet S
      simp only [T, Set.mem_iUnion, Set.mem_ofPred_eq, hp1, powerCode_snd_eq_true_iff,
        mem_incidenceSet]
      exact ⟨fun ⟨n, ⟨v, ⟨hvS, hvG⟩, hvp⟩, ⟨e, hep, heG⟩⟩ ↦
          ⟨e, hep, hfib_uniq heG e.2 hvG hvp ▸ hvS⟩,
        fun ⟨e, hep, heS⟩ ↦ let ⟨n, heG⟩ := Set.mem_iUnion.mp (hG_cov ▸ Set.mem_univ e.1)
          ⟨n, ⟨e.1, ⟨heS, heG⟩, e.2⟩, ⟨e, hep, heG⟩⟩⟩
  refine ⟨hΨ_inj, hΨ_meas, fun s hs ↦ ?_⟩
  obtain ⟨T, hT_meas, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hcomap s hs)
  rw [Set.image_preimage_eq_inter_range]; exact hT_meas.inter hrange_meas

/-- When `X` is standard Borel and `E` has countable fibers, `E.PowerCarrier` is standard Borel. -/
theorem standardBorelSpace_powerCarrier (E : BorelBundle.{u, v} R) (hE : E.IsCountable) :
    StandardBorelSpace E.PowerCarrier := by
  obtain ⟨G, hG_meas, hG_disj, hG_cov, hG_sec⟩ := E.exists_lusinNovikov_partition hE
  exact (measurableEmbedding_powerCode E hG_meas hG_disj hG_cov hG_sec).standardBorel

/-- When `R` is Borel and `E` has countable fibers, `E.powerAct` is measurable. -/
theorem measurable_powerAct (E : BorelBundle.{u, v} R) (hR : R.IsBorel) (hE : E.IsCountable) :
    Measurable (fun q : {q : X × E.PowerCarrier // R q.1 q.2.base} ↦ E.powerAct q.1.2 q.2) := by
  let Dom := {q : X × E.PowerCarrier // R q.1 q.2.base}
  refine measurable_into_powerCarrier_iff.mpr ⟨measurable_fst.comp measurable_subtype_coe,
    fun S hS ↦ ?_⟩
  by_cases hneE : Nonempty E.Carrier
  · obtain ⟨G, hG_meas, _, hG_cov, hG_sec⟩ := E.exists_lusinNovikov_partition hE
    let Γ : ℕ → Set (X × E.Carrier) := fun n ↦ fiberGraph E.proj (G n)
    have hΓ_sec : ∀ (n : ℕ) (x : X), (verticalSection (Γ n) x).encard ≤ (1 : ℕ) := fun n x ↦ by
      rw [verticalSection_fiberGraph]; exact hG_sec n x
    let s_fn : ℕ → X → E.Carrier := fun n ↦ borelSectionSelector (Γ n)
    have hs_meas : ∀ n : ℕ, Measurable (s_fn n) := fun n ↦
      (E.measurable_proj.measurableSet_fiberGraph (hG_meas n)).measurable_borelSectionSelector
        (M := 1) (hΓ_sec n)
    let Xn : ℕ → Set X := fun n ↦ E.proj '' G n
    have hXn_meas : ∀ n : ℕ, MeasurableSet (Xn n) := fun n ↦
      E.measurable_proj.measurableSet_image_of_encard_preimage_le (hG_meas n) (hG_sec n)
    have hs_mem : ∀ {n : ℕ} {x : X}, x ∈ Xn n → s_fn n x ∈ G n ∧ E.proj (s_fn n x) = x := by
      intro n x hx; have hx' : x ∈ Prod.fst '' Γ n := by rwa [fst_image_fiberGraph]
      exact mem_fiberGraph.mp (mk_borelSectionSelector_mem (hΓ_sec n) hx')
    let M : Set (X × E.Carrier) := {r : X × E.Carrier | R r.1 (E.proj r.2)}
    have hM_meas : MeasurableSet M :=
      hR.preimage (measurable_fst.prodMk (E.measurable_proj.comp measurable_snd))
    let actS : Set (X × E.Carrier) := Subtype.val '' ((fun r : M ↦ E.act r.1.2 r.2) ⁻¹' S)
    have hactS_meas : MeasurableSet actS :=
      (MeasurableEmbedding.subtype_coe hM_meas).measurableSet_image.mpr (E.measurable_act hS)
    have heq : {q : Dom | ∃ e ∈ (E.powerAct q.1.2 q.2).subset, e.1 ∈ S} =
        ⋃ n : ℕ, {q : Dom | q.1.2.base ∈ Xn n} ∩ ({q : Dom | q.1.2 ∈ E.incidenceSet (G n)} ∩
          {q : Dom | (q.1.1, s_fn n q.1.2.base) ∈ actS}) := by
      ext ⟨⟨x', p⟩, hxp⟩; have hxp' : R x' p.base := hxp
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, powerAct_subset_eq_image,
        mem_incidenceSet]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨e₀, he₀p, rfl⟩, heS⟩
        obtain ⟨n, he₀G⟩ := Set.mem_iUnion.mp (hG_cov ▸ Set.mem_univ e₀.1)
        have hpXn : p.base ∈ Xn n := ⟨e₀.1, he₀G, e₀.2⟩; obtain ⟨hsG, hsproj⟩ := hs_mem hpXn
        have hs_eq : s_fn n p.base = e₀.1 :=
          (Set.encard_le_one_iff_subsingleton.mp (hG_sec n p.base)) ⟨hsG, hsproj⟩ ⟨he₀G, e₀.2⟩
        have hrel_s : R x' (E.proj (s_fn n p.base)) := hsproj.symm ▸ hxp'
        refine ⟨n, hpXn, ⟨e₀, he₀p, he₀G⟩, ⟨⟨(x', s_fn n p.base), hrel_s⟩, ?_, rfl⟩⟩
        change E.act (s_fn n p.base) hrel_s ∈ S
        rw [E.act_congr rfl hs_eq hrel_s (e₀.2.symm ▸ hxp')]; exact heS
      · rintro ⟨n, hpXn, ⟨e₀, he₀p, he₀G⟩, ⟨⟨⟨x₁, v₁⟩, hrel₁⟩, hact₁, heq_pair⟩⟩
        obtain ⟨rfl, hv₁_s⟩ := Prod.ext_iff.mp heq_pair; obtain ⟨hsG, hsproj⟩ := hs_mem hpXn
        have hv₁_eq : v₁ = e₀.1 := hv₁_s.trans
          ((Set.encard_le_one_iff_subsingleton.mp (hG_sec n p.base)) ⟨hsG, hsproj⟩ ⟨he₀G, e₀.2⟩)
        refine ⟨E.fiberEquiv hxp' e₀, ⟨e₀, he₀p, rfl⟩, ?_⟩; dsimp only [fiberEquiv_apply]
        rw [E.act_congr rfl hv₁_eq.symm (e₀.2.symm ▸ hxp') hrel₁]; exact hact₁
    rw [heq]
    have hq_snd : Measurable (fun q : Dom ↦ q.1.2) := measurable_snd.comp measurable_subtype_coe
    have hq_base : Measurable (fun q : Dom ↦ q.1.2.base) := E.measurable_base.comp hq_snd
    have hq_fst : Measurable (fun q : Dom ↦ q.1.1) := measurable_fst.comp measurable_subtype_coe
    exact MeasurableSet.iUnion fun n ↦ (hq_base (hXn_meas n)).inter
      ((hq_snd (E.measurableSet_incidenceSet (hG_meas n))).inter
        ((hq_fst.prodMk ((hs_meas n).comp hq_base)) hactS_meas))
  · have hemp : IsEmpty E.Carrier := not_nonempty_iff.mp hneE
    have hemp_set : {q : Dom | ∃ e ∈ (E.powerAct q.1.2 q.2).subset, e.1 ∈ S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hq ↦ let ⟨e, _, _⟩ := hq; hemp.elim e.1
    rw [hemp_set]; exact MeasurableSet.empty

/-- The **fiberwise power Borel `R`-bundle** `E.powerBundle hR hE`. -/
@[expose] def powerBundle (E : BorelBundle.{u, v} R) (hR : R.IsBorel) (hE : E.IsCountable) :
    BorelBundle.{u, max u v} R :=
  { Carrier := E.PowerCarrier, instMeasurableSpace := inferInstance
    instStandardBorelSpace := by exact E.standardBorelSpace_powerCarrier hE
    proj := PowerCarrier.base, measurable_proj := by exact E.measurable_base
    act := E.powerAct, proj_act := by intro _ _ _; rfl
    act_refl := by exact E.powerAct_refl, act_trans := by exact E.powerAct_trans
    measurable_act := by exact E.measurable_powerAct hR hE }

@[simp, grind =] lemma powerBundle_proj (E : BorelBundle.{u, v} R) (hR : R.IsBorel)
    (hE : E.IsCountable) (p : (E.powerBundle hR hE).Carrier) :
    (E.powerBundle hR hE).proj p = p.base := rfl

@[simp, grind =] lemma powerBundle_act (E : BorelBundle.{u, v} R) (hR : R.IsBorel)
    (hE : E.IsCountable) {x : X} (p : (E.powerBundle hR hE).Carrier)
    (h : R x ((E.powerBundle hR hE).proj p)) :
    (E.powerBundle hR hE).act p h = E.powerAct p h := rfl
end LusinNovikovCodingAndPowerBundle

section AlmostEqualityAndStableBundles
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
/-- Two subsets `u, v : Set (E.Fiber x)` are **almost equal** (`AlmostEqual u v`) if
`u ∆ v` is finite. -/
@[expose] def AlmostEqual {E : BorelBundle.{u, v} R} {x : X} (u v : Set (E.Fiber x)) : Prop :=
  (u ∆ v).Finite

lemma almostEqual_def {E : BorelBundle.{u, v} R} {x : X} (u v : Set (E.Fiber x)) :
    AlmostEqual u v = (u ∆ v).Finite := rfl

@[grind =] lemma almostEqual_iff {E : BorelBundle.{u, v} R} {x : X}
    {u v : Set (E.Fiber x)} : AlmostEqual u v ↔ (u ∆ v).Finite := Iff.rfl

@[refl] lemma AlmostEqual.refl {E : BorelBundle.{u, v} R} {x : X} (u : Set (E.Fiber x)) :
    AlmostEqual u u := by simp [AlmostEqual]

@[symm] lemma AlmostEqual.symm {E : BorelBundle.{u, v} R} {x : X} {u v : Set (E.Fiber x)}
    (h : AlmostEqual u v) : AlmostEqual v u := by rwa [AlmostEqual, symmDiff_comm]

@[trans] lemma AlmostEqual.trans {E : BorelBundle.{u, v} R} {x : X} {u v w : Set (E.Fiber x)}
    (huv : AlmostEqual u v) (hvw : AlmostEqual v w) : AlmostEqual u w :=
  (huv.union hvw).subset (symmDiff_triangle u v w)

/-- Fiberwise almost equality `AlmostEqual` is an equivalence relation on `Set (E.Fiber x)`. -/
theorem equivalence_almostEqual (E : BorelBundle.{u, v} R) (x : X) :
    Equivalence (AlmostEqual (E := E) (x := x)) :=
  ⟨AlmostEqual.refl, AlmostEqual.symm, AlmostEqual.trans⟩

private lemma image_symmDiff_equiv {α β : Type*} (e : α ≃ β) (u v : Set α) :
    (e '' u) ∆ (e '' v) = e '' (u ∆ v) := by
  ext b; obtain ⟨a, rfl⟩ := e.surjective b; simp [Set.mem_symmDiff]

/-- Transport along `E.fiberEquiv h` preserves `(u ∆ v).ncard`. -/
theorem ncard_symmDiff_fiberEquiv_image (E : BorelBundle.{u, v} R) {x y : X} (h : R x y)
    (u v : Set (E.Fiber y)) :
    ((E.fiberEquiv h '' u) ∆ (E.fiberEquiv h '' v)).ncard = (u ∆ v).ncard := by
  rw [image_symmDiff_equiv, Set.ncard_image_of_injective _ (E.fiberEquiv h).injective]

/-- Transport along `E.fiberEquiv h` preserves and reflects `AlmostEqual`. -/
@[grind =] theorem almostEqual_fiberEquiv_image_iff (E : BorelBundle.{u, v} R) {x y : X}
    (h : R x y) (u v : Set (E.Fiber y)) :
    AlmostEqual (E.fiberEquiv h '' u) (E.fiberEquiv h '' v) ↔ AlmostEqual u v := by
  rw [almostEqual_iff, almostEqual_iff, image_symmDiff_equiv]
  exact Set.finite_image_iff (E.fiberEquiv h).injective.injOn

/-- Every almost-equality class `{v : Set (E.Fiber x) | AlmostEqual u v}` over countable `E` is
countable. -/
theorem countable_almostEqual_class (E : BorelBundle.{u, v} R) (hE : E.IsCountable) {x : X}
    (u : Set (E.Fiber x)) : {v : Set (E.Fiber x) | AlmostEqual u v}.Countable := by
  classical
  have : Countable (E.Fiber x) := hE.countable_fiber x
  refine (Set.countable_range fun l : List (E.Fiber x) ↦ u ∆ {e : E.Fiber x | e ∈ l}).mono ?_
  intro v (hv : (u ∆ v).Finite); refine ⟨hv.toFinset.toList, ?_⟩
  change u ∆ {e : E.Fiber x | e ∈ hv.toFinset.toList} = v
  have hset : {e : E.Fiber x | e ∈ hv.toFinset.toList} = u ∆ v := by ext e; simp
  rw [hset, symmDiff_symmDiff_cancel_left]

variable [StandardBorelSpace X]
/-- Fiberwise almost equality is Borel measurable on `(E.powerBundle hR hE).fiberProd _`. -/
theorem measurableSet_almostEqual_fiberProd (E : BorelBundle.{u, v} R) (hR : R.IsBorel)
    (hE : E.IsCountable) :
    MeasurableSet {q : ((E.powerBundle hR hE).fiberProd (E.powerBundle hR hE)).Carrier |
      AlmostEqual q.1.1.subset
        {e : E.Fiber q.1.1.base | ⟨e.1, e.2.trans q.2⟩ ∈ q.1.2.subset}} := by
  classical
  obtain ⟨G, hG_meas, hG_disj, hG_cov, hG_sec⟩ := E.exists_lusinNovikov_partition hE
  have hΨ_meas : Measurable (powerCode E G) :=
    (measurableEmbedding_powerCode E hG_meas hG_disj hG_cov hG_sec).measurable
  let FP := (E.powerBundle hR hE).fiberProd (E.powerBundle hR hE)
  let ω₁ : FP.Carrier → ℕ → Bool := fun q ↦ (powerCode E G q.1.1).2
  let ω₂ : FP.Carrier → ℕ → Bool := fun q ↦ (powerCode E G q.1.2).2
  have hω₁_meas : Measurable ω₁ :=
    measurable_snd.comp (hΨ_meas.comp ((E.powerBundle hR hE).fstHom _).measurable)
  have hω₂_meas : Measurable ω₂ :=
    measurable_snd.comp (hΨ_meas.comp ((E.powerBundle hR hE).sndHom _).measurable)
  have hinc_fib : ∀ {x : X} (p : E.PowerCarrier) (hp : p.base = x) {n : ℕ} (e : E.Fiber x),
      e.1 ∈ G n → (p ∈ E.incidenceSet (G n) ↔ ⟨e.1, e.2.trans hp.symm⟩ ∈ p.subset) := by
    intro x p hp n e heG
    refine ⟨fun ⟨e', he'p, he'G⟩ ↦ ?_, fun hep ↦ ⟨⟨e.1, e.2.trans hp.symm⟩, hep, heG⟩⟩
    have heq_e : e' = ⟨e.1, e.2.trans hp.symm⟩ := Subtype.ext
      ((Set.encard_le_one_iff_subsingleton.mp (hG_sec n p.base))
        ⟨he'G, e'.2⟩ ⟨heG, e.2.trans hp.symm⟩)
    exact heq_e ▸ he'p
  have heq : {q : FP.Carrier |
      AlmostEqual q.1.1.subset {e : E.Fiber q.1.1.base | ⟨e.1, e.2.trans q.2⟩ ∈ q.1.2.subset}} =
      {q : FP.Carrier | TauCeti.eZero (ω₁ q) (ω₂ q)} := by
    ext q
    let p₁ : E.PowerCarrier := q.1.1; let p₂ : E.PowerCarrier := q.1.2
    let hbase : p₁.base = p₂.base := q.2; let x : X := p₁.base
    let u : Set (E.Fiber x) := p₁.subset
    let v' : Set (E.Fiber x) := {e : E.Fiber x | ⟨e.1, e.2.trans hbase⟩ ∈ p₂.subset}
    change (u ∆ v').Finite ↔ TauCeti.eZero (ω₁ q) (ω₂ q); rw [TauCeti.eZero_iff_finite]
    have hcov_e : ∀ e : E.Fiber x, ∃ n : ℕ, e.1 ∈ G n :=
      fun e ↦ Set.mem_iUnion.mp (hG_cov ▸ Set.mem_univ e.1)
    let idx : E.Fiber x → ℕ := fun e ↦ Nat.find (hcov_e e)
    have hidx_mem : ∀ e : E.Fiber x, e.1 ∈ G (idx e) := fun e ↦ Nat.find_spec (hcov_e e)
    have hidx_inj : Injective idx := fun e₁ e₂ h ↦ Subtype.ext
      ((Set.encard_le_one_iff_subsingleton.mp (hG_sec (idx e₁) x))
        ⟨hidx_mem e₁, e₁.2⟩ ⟨h ▸ hidx_mem e₂, e₂.2⟩)
    have hdiff_eq : {n : ℕ | ω₁ q n ≠ ω₂ q n} = idx '' (u ∆ v') := by
      ext n
      have hbit_ne : ω₁ q n ≠ ω₂ q n ↔
          (p₁ ∈ E.incidenceSet (G n) ↔ p₂ ∉ E.incidenceSet (G n)) := by
        have h1 := powerCode_snd_eq_true_iff E G p₁ n; have h2 := powerCode_snd_eq_true_iff E G p₂ n
        change (powerCode E G p₁).2 n ≠ (powerCode E G p₂).2 n ↔ _
        cases hb1 : (powerCode E G p₁).2 n <;> cases hb2 : (powerCode E G p₂).2 n <;> simp_all
      rw [Set.mem_ofPred_eq, hbit_ne, Set.mem_image]; refine ⟨fun hiff ↦ ?_, ?_⟩
      · have hex_fib : ∃ e : E.Fiber x, e.1 ∈ G n := by
          by_contra hno
          exact (fun ⟨e, _, heG⟩ ↦ hno ⟨e, heG⟩)
            (hiff.mpr fun ⟨e, _, heG⟩ ↦ hno ⟨⟨e.1, e.2.trans hbase.symm⟩, heG⟩)
        obtain ⟨e, heG⟩ := hex_fib
        have hn_eq : idx e = n := by
          by_contra hne_idx; exact Set.disjoint_left.mp (hG_disj hne_idx) (hidx_mem e) heG
        have hiff' : e ∈ u ↔ e ∉ v' :=
          (hinc_fib p₁ rfl e heG).symm.trans (hiff.trans (not_congr (hinc_fib p₂ hbase.symm e heG)))
        refine ⟨e, ?_, hn_eq⟩; rw [Set.mem_symmDiff]
        exact if heu : e ∈ u then Or.inl ⟨heu, hiff'.mp heu⟩
          else Or.inr ⟨by_contra fun hev ↦ heu (hiff'.mpr hev), heu⟩
      · rintro ⟨e, he_sd, rfl⟩
        have hu : p₁ ∈ E.incidenceSet (G (idx e)) ↔ e ∈ u := hinc_fib p₁ rfl e (hidx_mem e)
        have hv : p₂ ∈ E.incidenceSet (G (idx e)) ↔ e ∈ v' :=
          hinc_fib p₂ hbase.symm e (hidx_mem e)
        exact hu.trans <| (show (e ∈ u ↔ e ∉ v') from by
          rcases he_sd with ⟨heu, hev⟩ | ⟨hev, heu⟩
          · exact ⟨fun _ ↦ hev, fun _ ↦ heu⟩
          · exact ⟨fun h ↦ (heu h).elim, fun h ↦ (h hev).elim⟩).trans (not_congr hv.symm)
    rw [hdiff_eq]; exact (Set.finite_image_iff hidx_inj.injOn).symm
  rw [heq]; exact TauCeti.measurableSet_eZero.preimage (hω₁_meas.prodMk hω₂_meas)

/-- An **`R`-stable almost-equality class bundle** (`E.IsStableAlmostEqClass hR hE A`) over `E` is
a measurable `R`-invariant `A ⊆ (E.powerBundle hR hE).Carrier` meeting each fiber in one nonempty
`AlmostEqual`-class. -/
@[expose] def IsStableAlmostEqClass (E : BorelBundle.{u, v} R) (hR : R.IsBorel)
    (hE : E.IsCountable) (A : Set (E.powerBundle hR hE).Carrier) : Prop :=
  MeasurableSet A ∧ (E.powerBundle hR hE).IsInvariant A ∧
    (∀ x : X, ∃ u : Set (E.Fiber x), PowerCarrier.mk x u ∈ A) ∧
    (∀ (x : X) (u v : Set (E.Fiber x)),
      PowerCarrier.mk x u ∈ A → (PowerCarrier.mk x v ∈ A ↔ AlmostEqual u v))

lemma isStableAlmostEqClass_def (E : BorelBundle.{u, v} R) (hR : R.IsBorel) (hE : E.IsCountable)
    (A : Set (E.powerBundle hR hE).Carrier) : E.IsStableAlmostEqClass hR hE A =
      (MeasurableSet A ∧ (E.powerBundle hR hE).IsInvariant A ∧
        (∀ x : X, ∃ u : Set (E.Fiber x), PowerCarrier.mk x u ∈ A) ∧
        (∀ (x : X) (u v : Set (E.Fiber x)),
          PowerCarrier.mk x u ∈ A → (PowerCarrier.mk x v ∈ A ↔ AlmostEqual u v))) := rfl

@[grind =] lemma isStableAlmostEqClass_iff {E : BorelBundle.{u, v} R} {hR : R.IsBorel}
    {hE : E.IsCountable} {A : Set (E.powerBundle hR hE).Carrier} : E.IsStableAlmostEqClass hR hE A ↔
      MeasurableSet A ∧ (E.powerBundle hR hE).IsInvariant A ∧
        (∀ x : X, ∃ u : Set (E.Fiber x), PowerCarrier.mk x u ∈ A) ∧
        (∀ (x : X) (u v : Set (E.Fiber x)),
          PowerCarrier.mk x u ∈ A → (PowerCarrier.mk x v ∈ A ↔ AlmostEqual u v)) := Iff.rfl

/-- Countable Borel `R`-bundle `(E.powerBundle hR hE).subbundle hA.1 hA.2.1` of `A`. -/
@[expose] def stableAlmostEqBundle (E : BorelBundle.{u, v} R) (hR : R.IsBorel) (hE : E.IsCountable)
    {A : Set (E.powerBundle hR hE).Carrier} (hA : E.IsStableAlmostEqClass hR hE A) :
    BorelBundle.{u, max u v} R := (E.powerBundle hR hE).subbundle hA.1 hA.2.1

@[simp, grind =] lemma stableAlmostEqBundle_proj (E : BorelBundle.{u, v} R) (hR : R.IsBorel)
    (hE : E.IsCountable) {A : Set (E.powerBundle hR hE).Carrier}
    (hA : E.IsStableAlmostEqClass hR hE A) (w : (E.stableAlmostEqBundle hR hE hA).Carrier) :
    (E.stableAlmostEqBundle hR hE hA).proj w = w.1.base := rfl

@[simp, grind =] lemma stableAlmostEqBundle_act_val (E : BorelBundle.{u, v} R) (hR : R.IsBorel)
    (hE : E.IsCountable) {A : Set (E.powerBundle hR hE).Carrier}
    (hA : E.IsStableAlmostEqClass hR hE A) {x : X}
    (w : (E.stableAlmostEqBundle hR hE hA).Carrier)
    (h : R x ((E.stableAlmostEqBundle hR hE hA).proj w)) :
    ((E.stableAlmostEqBundle hR hE hA).act w h).1 = E.powerAct w.1 h := rfl

/-- Every fiber of `E.stableAlmostEqBundle hR hE hA` is nonempty. -/
theorem nonempty_fiber_stableAlmostEqBundle (E : BorelBundle.{u, v} R) (hR : R.IsBorel)
    (hE : E.IsCountable) {A : Set (E.powerBundle hR hE).Carrier}
    (hA : E.IsStableAlmostEqClass hR hE A) (x : X) :
    Nonempty ((E.stableAlmostEqBundle hR hE hA).Fiber x) :=
  let ⟨u, hu⟩ := hA.2.2.1 x; ⟨⟨⟨PowerCarrier.mk x u, hu⟩, rfl⟩⟩

/-- Every `R`-stable almost-equality class bundle over countable `E` has countable fibers. -/
theorem isCountable_stableAlmostEqBundle (E : BorelBundle.{u, v} R) (hR : R.IsBorel)
    (hE : E.IsCountable) {A : Set (E.powerBundle hR hE).Carrier}
    (hA : E.IsStableAlmostEqClass hR hE A) : (E.stableAlmostEqBundle hR hE hA).IsCountable := by
  intro x; obtain ⟨u₀, hu₀⟩ := hA.2.2.1 x
  have : Countable {v : Set (E.Fiber x) // AlmostEqual u₀ v} :=
    (E.countable_almostEqual_class hE u₀).to_subtype
  let φ : (E.stableAlmostEqBundle hR hE hA).Fiber x →
      {v : Set (E.Fiber x) // AlmostEqual u₀ v} := fun w ↦
    ⟨{e : E.Fiber x | ⟨e.1, e.2.trans w.2.symm⟩ ∈ w.1.1.subset}, by
      rcases w with ⟨⟨⟨y, v⟩, hvA⟩, hyx⟩
      change y = x at hyx; subst hyx; exact (hA.2.2.2 y u₀ v hu₀).mp hvA⟩
  have hφ_inj : Injective φ := by
    rintro ⟨⟨⟨x₁, v₁⟩, hv₁⟩, hx₁⟩ ⟨⟨⟨x₂, v₂⟩, hv₂⟩, hx₂⟩ h
    change x₁ = x at hx₁; change x₂ = x at hx₂; subst hx₁ hx₂
    obtain rfl : v₁ = v₂ := congrArg Subtype.val h; rfl
  exact Set.countable_coe_iff.mp hφ_inj.countable

/-- The finite-subset locus `{p | p.subset.Finite}` is an `R`-stable almost-equality class. -/
theorem isStableAlmostEqClass_finiteSubsets (E : BorelBundle.{u, v} R) (hR : R.IsBorel)
    (hE : E.IsCountable) :
    E.IsStableAlmostEqClass hR hE {p : (E.powerBundle hR hE).Carrier | p.subset.Finite} := by
  classical
  let P := E.powerBundle hR hE
  let empMap : P.Carrier → (P.fiberProd P).Carrier := fun p ↦ ⟨(p, PowerCarrier.mk p.base ∅), rfl⟩
  have hemp_meas : Measurable empMap :=
    (measurable_id.prodMk (E.measurable_mk_empty.comp E.measurable_base)).subtype_mk
  have hmeas : MeasurableSet {p : P.Carrier | p.subset.Finite} := by
    have heq : {p : P.Carrier | p.subset.Finite} = empMap ⁻¹' {q : (P.fiberProd P).Carrier |
        AlmostEqual q.1.1.subset
          {e : E.Fiber q.1.1.base | ⟨e.1, e.2.trans q.2⟩ ∈ q.1.2.subset}} := by
      ext (p : E.PowerCarrier)
      change p.subset.Finite ↔ (p.subset ∆
        {e : E.Fiber p.base | ⟨e.1, e.2⟩ ∈ (∅ : Set (E.Fiber p.base))}).Finite
      rw [show p.subset ∆ {e : E.Fiber p.base | ⟨e.1, e.2⟩ ∈ (∅ : Set (E.Fiber p.base))} =
        p.subset by ext; simp [Set.mem_symmDiff]]
    rw [heq]; exact (E.measurableSet_almostEqual_fiberProd hR hE).preimage hemp_meas
  refine ⟨hmeas, fun {x} (p : E.PowerCarrier) (h : R x p.base) hp ↦ ?_,
    fun x ↦ ⟨∅, Set.finite_empty⟩, fun x u v hu ↦ ?_⟩
  · change (E.powerAct p h).subset.Finite; rw [E.powerAct_subset_eq_image]; exact hp.image _
  · change v.Finite ↔ (u ∆ v).Finite
    exact ⟨fun hv ↦ (hu.union hv).subset symmDiff_subset_union, fun hsd ↦
      (hu.union hsd).subset fun e hev ↦
        if heu : e ∈ u then Or.inl heu else Or.inr (Or.inr ⟨hev, heu⟩)⟩
end AlmostEqualityAndStableBundles
end BorelBundle

namespace BorelBundleEquiv
section TransportAndPower
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
  {Y : BorelBundle.{u, v} R} {Z : BorelBundle.{u, w} R}
/-- Induced equivalence `(Y.powerBundle hR hY) ≃ (Z.powerBundle hR hZ)` from `e : Y ≃ Z`. -/
@[expose] def powerBundleEquiv [StandardBorelSpace X] (e : BorelBundleEquiv Y Z) (hR : R.IsBorel)
    (hY : Y.IsCountable) (hZ : Z.IsCountable) :
    BorelBundleEquiv (Y.powerBundle hR hY) (Z.powerBundle hR hZ) :=
  let me : (Y.powerBundle hR hY).Carrier ≃ᵐ (Z.powerBundle hR hZ).Carrier :=
    { toFun := fun p ↦
        let p₀ : Y.PowerCarrier := p
        BorelBundle.PowerCarrier.mk p₀.base (e.fiberEquiv p₀.base '' p₀.subset)
      invFun := fun q ↦
        let q₀ : Z.PowerCarrier := q
        BorelBundle.PowerCarrier.mk q₀.base ((e.fiberEquiv q₀.base).symm '' q₀.subset)
      left_inv := fun p ↦
        let p₀ : Y.PowerCarrier := p
        BorelBundle.PowerCarrier.ext rfl fun y ↦ by
          change y ∈ (e.fiberEquiv p₀.base).symm '' (e.fiberEquiv p₀.base '' p₀.subset) ↔
            y ∈ p₀.subset
          rw [← Set.image_comp, Equiv.symm_comp_self, Set.image_id]
      right_inv := fun q ↦
        let q₀ : Z.PowerCarrier := q
        BorelBundle.PowerCarrier.ext rfl fun z ↦ by
          change z ∈ (e.fiberEquiv q₀.base) '' ((e.fiberEquiv q₀.base).symm '' q₀.subset) ↔
            z ∈ q₀.subset
          rw [← Set.image_comp, Equiv.self_comp_symm, Set.image_id]
      measurable_toFun := Z.measurable_into_powerCarrier_iff.mpr ⟨Y.measurable_base, fun S hS ↦ by
        have heq : {p : Y.PowerCarrier |
            ∃ z ∈ ((e.fiberEquiv p.base) '' p.subset), z.1 ∈ S} =
            Y.incidenceSet (e ⁻¹' S) := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_image, BorelBundle.mem_incidenceSet,
            Set.mem_preimage]
          exact ⟨fun ⟨z, ⟨y, hy, hzy⟩, hzS⟩ ↦ by subst hzy; exact ⟨y, hy, hzS⟩,
            fun ⟨y, hy, hyS⟩ ↦ ⟨e.fiberEquiv p.base y, ⟨y, hy, rfl⟩, hyS⟩⟩
        change MeasurableSet {p : Y.PowerCarrier |
          ∃ z ∈ ((e.fiberEquiv p.base) '' p.subset), z.1 ∈ S}
        rw [heq]; exact Y.measurableSet_incidenceSet (e.toMeasurableEquiv.measurable hS)⟩
      measurable_invFun :=
        Y.measurable_into_powerCarrier_iff.mpr ⟨Z.measurable_base, fun S hS ↦ by
          have heq : {q : Z.PowerCarrier |
              ∃ y ∈ ((e.fiberEquiv q.base).symm '' q.subset), y.1 ∈ S} =
              Z.incidenceSet (e.symm ⁻¹' S) := by
            ext q
            simp only [Set.mem_ofPred_eq, Set.mem_image, BorelBundle.mem_incidenceSet,
              Set.mem_preimage]
            exact ⟨fun ⟨y, ⟨z, hz, hyz⟩, hyS⟩ ↦ by subst hyz; exact ⟨z, hz, hyS⟩,
              fun ⟨z, hz, hzS⟩ ↦ ⟨(e.fiberEquiv q.base).symm z, ⟨z, hz, rfl⟩, hzS⟩⟩
          change MeasurableSet {q : Z.PowerCarrier |
            ∃ y ∈ ((e.fiberEquiv q.base).symm '' q.subset), y.1 ∈ S}
          rw [heq]; exact Z.measurableSet_incidenceSet (e.symm.toMeasurableEquiv.measurable hS)⟩ }
  { toMeasurableEquiv := me
    proj_toFun := fun _ ↦ rfl
    map_act := fun {x} p h ↦ by
      let p₀ : Y.PowerCarrier := p
      have hp : R x p₀.base := h
      have h1 : me ((Y.powerBundle hR hY).act p h) =
          BorelBundle.PowerCarrier.mk x (e.fiberEquiv x '' (Y.fiberEquiv hp '' p₀.subset)) :=
        (congrArg me (Y.powerAct_eq_mk_image p₀ hp)).trans rfl
      refine h1.trans ((?_ : (_ : Z.PowerCarrier) = _).trans
        (((Z.powerBundle hR hZ).act_congr rfl rfl _ hp).trans
          (Z.powerAct_eq_mk_image _ hp)).symm)
      rw [BorelBundle.PowerCarrier.mk_eq_mk_iff]
      ext z; simp only [Set.mem_image]
      refine ⟨fun ⟨u, ⟨y, hy, huy⟩, huz⟩ ↦ ⟨e.fiberEquiv p₀.base y, ⟨y, hy, rfl⟩, ?_⟩,
        fun ⟨v, ⟨y, hy, hvy⟩, hvz⟩ ↦ ⟨Y.fiberEquiv hp y, ⟨y, hy, rfl⟩, ?_⟩⟩
      · rw [← huz, ← huy]; apply Subtype.ext; exact (e.map_act_apply y.1 _).symm
      · rw [← hvz, ← hvy]; apply Subtype.ext; exact e.map_act_apply y.1 _ }

theorem preimage_symm_isStableAlmostEqClass [StandardBorelSpace X] (e : BorelBundleEquiv Y Z)
    (hR : R.IsBorel) (hY : Y.IsCountable) (hZ : Z.IsCountable)
    {A : Set (Y.powerBundle hR hY).Carrier} (hA : Y.IsStableAlmostEqClass hR hY A) :
    Z.IsStableAlmostEqClass hR hZ ((e.powerBundleEquiv hR hY hZ).symm ⁻¹' A) := by
  let ePow := e.powerBundleEquiv hR hY hZ
  have hmeas : MeasurableSet (ePow.symm ⁻¹' A) :=
    hA.1.preimage ePow.symm.toMeasurableEquiv.measurable
  have hinv : (Z.powerBundle hR hZ).IsInvariant (ePow.symm ⁻¹' A) := fun {x} q h hq ↦ by
    change ePow.symm ((Z.powerBundle hR hZ).act q h) ∈ A
    rw [ePow.symm.map_act_apply]
    exact hA.2.1 (ePow.symm q) _ hq
  refine ⟨hmeas, hinv, fun x ↦ ?_, fun x u v hu ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hA.2.2.1 x
    refine ⟨e.fiberEquiv x '' u₀, ?_⟩
    let p₀ : (Y.powerBundle hR hY).Carrier := BorelBundle.PowerCarrier.mk x u₀
    change ePow.symm (ePow p₀) ∈ A
    rwa [ePow.symm_apply_apply]
  · change (ePow.symm (BorelBundle.PowerCarrier.mk x u) ∈ A) at hu
    have hu' : BorelBundle.PowerCarrier.mk x ((e.fiberEquiv x).symm '' u) ∈ A := hu
    have hv_iff : (BorelBundle.PowerCarrier.mk x v ∈ ePow.symm ⁻¹' A) ↔
        BorelBundle.PowerCarrier.mk x ((e.fiberEquiv x).symm '' v) ∈ A := Iff.rfl
    rw [hv_iff, hA.2.2.2 x _ _ hu', BorelBundle.almostEqual_iff, BorelBundle.almostEqual_iff]
    have himg : ((e.fiberEquiv x).symm '' u) ∆ ((e.fiberEquiv x).symm '' v) =
        (e.fiberEquiv x).symm '' (u ∆ v) := by
      ext y; obtain ⟨z, rfl⟩ := (e.fiberEquiv x).symm.surjective y; simp [Set.mem_symmDiff]
    rw [himg, Set.finite_image_iff (e.fiberEquiv x).symm.injective.injOn]

/-- Equivalence `(Y.stableAlmostEqBundle hR hY hA) ≃ (Z.stableAlmostEqBundle ...)` from `e`. -/
@[expose] def stableAlmostEqBundleEquiv [StandardBorelSpace X] (e : BorelBundleEquiv Y Z)
    (hR : R.IsBorel) (hY : Y.IsCountable) (hZ : Z.IsCountable)
    {A : Set (Y.powerBundle hR hY).Carrier} (hA : Y.IsStableAlmostEqClass hR hY A) :
    BorelBundleEquiv (Y.stableAlmostEqBundle hR hY hA)
      (Z.stableAlmostEqBundle hR hZ (e.preimage_symm_isStableAlmostEqClass hR hY hZ hA)) :=
  let hA' := e.preimage_symm_isStableAlmostEqClass hR hY hZ hA
  (e.powerBundleEquiv hR hY hZ).subbundle hA.1 hA.2.1 hA'.1 hA'.2.1 fun p ↦ by
    change p ∈ A ↔ (e.powerBundleEquiv hR hY hZ).symm (e.powerBundleEquiv hR hY hZ p) ∈ A
    rw [BorelBundleEquiv.symm_apply_apply]
end TransportAndPower
end BorelBundleEquiv

namespace BorelBundle
section ComapPower
/-- Equivalence `((E.comapOrbit Φ).powerBundle hQ hEc) ≃ ((E.powerBundle hR hE).comapOrbit Φ)`. -/
@[expose] def comapOrbitPowerEquiv {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    {Q : Setoid Y} {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] {R : Setoid X}
    (E : BorelBundle.{w, v} R) (Φ : MeasurableOrbitEquiv Q R)
    (hQ : Q.IsBorel) (hR : R.IsBorel) (hE : E.IsCountable) :
    BorelBundleEquiv
      ((E.comapOrbit Φ).powerBundle hQ ((E.comapOrbit_isCountable_iff Φ).mpr hE))
      ((E.powerBundle hR hE).comapOrbit Φ) :=
  let me :
      ((E.comapOrbit Φ).powerBundle hQ ((E.comapOrbit_isCountable_iff Φ).mpr hE)).Carrier ≃ᵐ
        ((E.powerBundle hR hE).comapOrbit Φ).Carrier :=
    { toFun := fun p ↦
        let p₀ : (E.comapOrbit Φ).PowerCarrier := p
        PowerCarrier.mk (Φ p₀.base)
          {e : E.Fiber (Φ p₀.base) | (E.comapOrbitFiberEquiv Φ p₀.base).symm e ∈ p₀.subset}
      invFun := fun q ↦
        let q₀ : E.PowerCarrier := q
        PowerCarrier.mk (Φ.symm q₀.base)
          {e : (E.comapOrbit Φ).Fiber (Φ.symm q₀.base) |
            (⟨e.1, Φ.symm.toEquiv.injective e.2⟩ : E.Fiber q₀.base) ∈ q₀.subset}
      left_inv := fun p ↦
        let p₀ : (E.comapOrbit Φ).PowerCarrier := p
        PowerCarrier.ext (Φ.symm_apply_apply p₀.base) fun _ ↦ Iff.rfl
      right_inv := fun q ↦
        let q₀ : E.PowerCarrier := q
        PowerCarrier.ext (Φ.apply_symm_apply q₀.base) fun _ ↦ Iff.rfl
      measurable_toFun := E.measurable_into_powerCarrier_iff.mpr
        ⟨Φ.toMeasurableEquiv.measurable.comp (E.comapOrbit Φ).measurable_base, fun S hS ↦ by
          have heq : {p : (E.comapOrbit Φ).PowerCarrier | ∃ e ∈ {e : E.Fiber (Φ p.base) |
              (E.comapOrbitFiberEquiv Φ p.base).symm e ∈ p.subset}, e.1 ∈ S} =
              (E.comapOrbit Φ).incidenceSet S := by
            ext p; simp only [Set.mem_ofPred_eq]
            exact ⟨fun ⟨e, he, heS⟩ ↦ ⟨_, he, heS⟩,
              fun ⟨e, he, heS⟩ ↦ ⟨E.comapOrbitFiberEquiv Φ p.base e, he, heS⟩⟩
          change MeasurableSet {p : (E.comapOrbit Φ).PowerCarrier |
            ∃ e ∈ {e : E.Fiber (Φ p.base) |
              (E.comapOrbitFiberEquiv Φ p.base).symm e ∈ p.subset}, e.1 ∈ S}
          rw [heq]; exact (E.comapOrbit Φ).measurableSet_incidenceSet hS⟩
      measurable_invFun := (E.comapOrbit Φ).measurable_into_powerCarrier_iff.mpr
        ⟨Φ.symm.toMeasurableEquiv.measurable.comp E.measurable_base, fun S hS ↦ by
          have heq : {q : E.PowerCarrier |
              ∃ e ∈ {e : (E.comapOrbit Φ).Fiber (Φ.symm q.base) |
                (⟨e.1, Φ.symm.toEquiv.injective e.2⟩ : E.Fiber q.base) ∈ q.subset}, e.1 ∈ S} =
              E.incidenceSet S := by
            ext q; simp only [Set.mem_ofPred_eq]
            exact ⟨fun ⟨e, he, heS⟩ ↦ ⟨_, he, heS⟩,
              fun ⟨e, he, heS⟩ ↦
                ⟨⟨e.1, (by change Φ.symm (E.proj e.1) = Φ.symm q.base; rw [e.2])⟩, he, heS⟩⟩
          change MeasurableSet {q : E.PowerCarrier |
            ∃ e ∈ {e : (E.comapOrbit Φ).Fiber (Φ.symm q.base) |
              (⟨e.1, Φ.symm.toEquiv.injective e.2⟩ : E.Fiber q.base) ∈ q.subset}, e.1 ∈ S}
          rw [heq]; exact E.measurableSet_incidenceSet hS⟩ }
  { toMeasurableEquiv := me
    proj_toFun := fun p ↦ let p₀ : (E.comapOrbit Φ).PowerCarrier := p; Φ.symm_apply_apply p₀.base
    map_act := fun {_y} p _h ↦ by
      let p₀ : (E.comapOrbit Φ).PowerCarrier := p
      dsimp only [me, BorelBundle.comapOrbit_act, BorelBundle.powerBundle_act]
      refine PowerCarrier.ext rfl fun e ↦ ?_
      change ((E.comapOrbit Φ).fiberEquiv _).symm _ ∈ p₀.subset ↔
        (⟨((E.fiberEquiv _).symm e).1, _⟩ : (E.comapOrbit Φ).Fiber p₀.base) ∈ p₀.subset
      refine iff_of_eq (congrArg (· ∈ p₀.subset) (Subtype.ext ?_))
      exact E.act_congr rfl rfl _ _ }

theorem comapOrbit_isStableAlmostEqClass {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    {Q : Setoid Y} {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] {R : Setoid X}
    (E : BorelBundle.{w, v} R) (Φ : MeasurableOrbitEquiv Q R)
    (hQ : Q.IsBorel) (hR : R.IsBorel) (hE : E.IsCountable)
    {A : Set (E.powerBundle hR hE).Carrier} (hA : E.IsStableAlmostEqClass hR hE A) :
    (E.comapOrbit Φ).IsStableAlmostEqClass hQ ((E.comapOrbit_isCountable_iff Φ).mpr hE)
      ((E.comapOrbitPowerEquiv Φ hQ hR hE) ⁻¹'
        (A : Set ((E.powerBundle hR hE).comapOrbit Φ).Carrier)) := by
  let ePow := E.comapOrbitPowerEquiv Φ hQ hR hE
  have hmeas : MeasurableSet (ePow ⁻¹' (A : Set ((E.powerBundle hR hE).comapOrbit Φ).Carrier)) :=
    hA.1.preimage ePow.toHom.measurable
  have hinv : ((E.comapOrbit Φ).powerBundle hQ
      ((E.comapOrbit_isCountable_iff Φ).mpr hE)).IsInvariant
        (ePow ⁻¹' (A : Set ((E.powerBundle hR hE).comapOrbit Φ).Carrier)) :=
    fun {y} p h hp ↦ by
      change ePow (((E.comapOrbit Φ).powerBundle hQ _).act p h) ∈ A
      rw [ePow.map_act_apply]
      exact hA.2.1 (ePow p) _ hp
  refine ⟨hmeas, hinv, fun y ↦ ?_, fun y u v hu ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hA.2.2.1 (Φ y)
    refine ⟨(E.comapOrbitFiberEquiv Φ y).symm '' u₀, ?_⟩
    have heq : (ePow (PowerCarrier.mk y ((E.comapOrbitFiberEquiv Φ y).symm '' u₀)) :
        E.PowerCarrier) = PowerCarrier.mk (Φ y) u₀ := by
      refine PowerCarrier.ext rfl fun e ↦ ?_
      change (E.comapOrbitFiberEquiv Φ y).symm e ∈ (E.comapOrbitFiberEquiv Φ y).symm '' u₀ ↔
        e ∈ u₀
      exact (E.comapOrbitFiberEquiv Φ y).symm.injective.mem_set_image
    change (ePow (PowerCarrier.mk y _) : (E.powerBundle hR hE).Carrier) ∈ A; rwa [heq]
  · have heqU : (ePow (PowerCarrier.mk y u) : (E.powerBundle hR hE).Carrier) =
        PowerCarrier.mk (Φ y) (E.comapOrbitFiberEquiv Φ y '' u) :=
      PowerCarrier.ext rfl fun e ↦ by
        change (E.comapOrbitFiberEquiv Φ y).symm e ∈ u ↔
          e ∈ E.comapOrbitFiberEquiv Φ y '' u
        exact (Equiv.image_eq_preimage_symm (E.comapOrbitFiberEquiv Φ y) u).symm ▸ Iff.rfl
    have heqV : (ePow (PowerCarrier.mk y v) : (E.powerBundle hR hE).Carrier) =
        PowerCarrier.mk (Φ y) (E.comapOrbitFiberEquiv Φ y '' v) :=
      PowerCarrier.ext rfl fun e ↦ by
        change (E.comapOrbitFiberEquiv Φ y).symm e ∈ v ↔
          e ∈ E.comapOrbitFiberEquiv Φ y '' v
        exact (Equiv.image_eq_preimage_symm (E.comapOrbitFiberEquiv Φ y) v).symm ▸ Iff.rfl
    have hu_mem : (PowerCarrier.mk (Φ y) (E.comapOrbitFiberEquiv Φ y '' u) :
        (E.powerBundle hR hE).Carrier) ∈ A :=
      Eq.mp (congrArg (fun p : (E.powerBundle hR hE).Carrier ↦ p ∈ A) heqU) hu
    have hv_iff : (PowerCarrier.mk y v ∈
        ePow ⁻¹' (A : Set ((E.powerBundle hR hE).comapOrbit Φ).Carrier)) ↔
        (PowerCarrier.mk (Φ y) (E.comapOrbitFiberEquiv Φ y '' v) :
          (E.powerBundle hR hE).Carrier) ∈ A :=
      Eq.to_iff (congrArg (fun p : (E.powerBundle hR hE).Carrier ↦ p ∈ A) heqV)
    have hfin := hA.2.2.2 (Φ y) (E.comapOrbitFiberEquiv Φ y '' u)
      (E.comapOrbitFiberEquiv Φ y '' v) hu_mem
    have himg : (E.comapOrbitFiberEquiv Φ y '' u) ∆ (E.comapOrbitFiberEquiv Φ y '' v) =
        E.comapOrbitFiberEquiv Φ y '' (u ∆ v) := by
      ext e; obtain ⟨e', rfl⟩ := (E.comapOrbitFiberEquiv Φ y).surjective e; simp [Set.mem_symmDiff]
    have halm : AlmostEqual (E.comapOrbitFiberEquiv Φ y '' u)
        (E.comapOrbitFiberEquiv Φ y '' v) ↔ AlmostEqual u v := by
      rw [almostEqual_iff, almostEqual_iff, himg]
      exact Set.finite_image_iff (E.comapOrbitFiberEquiv Φ y).injective.injOn
    exact hv_iff.trans (hfin.trans halm)

/-- Equivalence identifying `(E.comapOrbit Φ).stableAlmostEqBundle` with
`(E.stableAlmostEqBundle hR hE hA).comapOrbit Φ`. -/
@[expose] def comapOrbitStableAlmostEqEquiv {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    {Q : Setoid Y} {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] {R : Setoid X}
    (E : BorelBundle.{w, v} R) (Φ : MeasurableOrbitEquiv Q R)
    (hQ : Q.IsBorel) (hR : R.IsBorel) (hE : E.IsCountable)
    {A : Set (E.powerBundle hR hE).Carrier} (hA : E.IsStableAlmostEqClass hR hE A) :
    BorelBundleEquiv
      ((E.comapOrbit Φ).stableAlmostEqBundle hQ ((E.comapOrbit_isCountable_iff Φ).mpr hE)
        (E.comapOrbit_isStableAlmostEqClass Φ hQ hR hE hA))
      ((E.stableAlmostEqBundle hR hE hA).comapOrbit Φ) :=
  let ePow := E.comapOrbitPowerEquiv Φ hQ hR hE
  let hEc := (E.comapOrbit_isCountable_iff Φ).mpr hE
  let hA₀ := E.comapOrbit_isStableAlmostEqClass Φ hQ hR hE hA
  let me :
      ((E.comapOrbit Φ).stableAlmostEqBundle hQ hEc hA₀).Carrier ≃ᵐ
        ((E.stableAlmostEqBundle hR hE hA).comapOrbit Φ).Carrier :=
    { toFun := fun w ↦ ⟨ePow w.1, w.2⟩
      invFun := fun w ↦
        let w₀ : (E.stableAlmostEqBundle hR hE hA).Carrier := w
        ⟨ePow.symm w₀.1, Eq.mpr (congrArg (fun p : (E.powerBundle hR hE).Carrier ↦ p ∈ A)
          (ePow.apply_symm_apply w₀.1)) w₀.2⟩
      left_inv := fun w ↦ Subtype.ext (ePow.symm_apply_apply w.1)
      right_inv := fun w ↦
        let w₀ : (E.stableAlmostEqBundle hR hE hA).Carrier := w
        Subtype.ext (ePow.apply_symm_apply w₀.1)
      measurable_toFun := (ePow.toHom.measurable.comp measurable_subtype_coe).subtype_mk
      measurable_invFun :=
        (ePow.symm.toHom.measurable.comp measurable_subtype_coe).subtype_mk }
  { toMeasurableEquiv := me
    proj_toFun := fun w ↦ ePow.proj_apply w.1
    map_act := fun {_y} w h ↦ Subtype.ext (ePow.map_act_apply w.1 h) }
end ComapPower
end BorelBundle

/-! ### 2. Vertex transport, subbundle graph packaging, PMP treeability, and open conjectures -/

namespace BorelGraphBundle
section TransportAndSubbundle
variable {X : Type u} [MeasurableSpace X] {R : Setoid X}
/-- Transport of `G.vert` along `e : BorelBundleEquiv G.vert V`, keeping `G.edge` unchanged. -/
@[expose] def transportVert (G : BorelGraphBundle.{u, v} R) {V : BorelBundle.{u, v} R}
    (e : BorelBundleEquiv G.vert V) : BorelGraphBundle.{u, v} R :=
  { vert := V, edge := G.edge, symmEdge := G.symmEdge
    symmEdge_involutive := G.symmEdge_involutive, symmEdge_ne := G.symmEdge_ne
    src := e.toHom.comp G.src, tgt := e.toHom.comp G.tgt
    tgt_eq_src_symm := by intro a; exact congrArg e (G.tgt_eq_src_symm a)
    src_ne_tgt := by intro a h; exact G.src_ne_tgt a (e.toMeasurableEquiv.injective h)
    endpoints_injective := by
      intro a₁ a₂ hs ht
      exact G.endpoints_injective a₁ a₂ (e.toMeasurableEquiv.injective hs)
        (e.toMeasurableEquiv.injective ht) }

@[simp, grind =] lemma transportVert_vert (G : BorelGraphBundle.{u, v} R) {V : BorelBundle.{u, v} R}
    (e : BorelBundleEquiv G.vert V) : (G.transportVert e).vert = V := rfl

@[simp, grind =] lemma transportVert_edge (G : BorelGraphBundle.{u, v} R) {V : BorelBundle.{u, v} R}
    (e : BorelBundleEquiv G.vert V) : (G.transportVert e).edge = G.edge := rfl

/-- Fiberwise graph isomorphism `G.fiberGraph x ≃g (G.transportVert e).fiberGraph x`. -/
def transportVertFiberIso (G : BorelGraphBundle.{u, v} R) {V : BorelBundle.{u, v} R}
    (e : BorelBundleEquiv G.vert V) (x : X) :
    G.fiberGraph x ≃g (G.transportVert e).fiberGraph x where
  toEquiv := ⟨fun u ↦ ⟨e u.1, (e.proj_apply u.1).trans u.2⟩,
    fun w ↦ ⟨e.symm w.1, (e.symm.proj_apply w.1).trans w.2⟩,
    fun u ↦ Subtype.ext (e.symm_apply_apply u.1), fun w ↦ Subtype.ext (e.apply_symm_apply w.1)⟩
  map_rel_iff' := by
    intro u w; rw [fiberGraph_adj, fiberGraph_adj]
    exact exists_congr fun a ↦ by
      change (e (G.src a) = e u.1 ∧ e (G.tgt a) = e w.1) ↔ (G.src a = u.1 ∧ G.tgt a = w.1)
      rw [e.toMeasurableEquiv.injective.eq_iff, e.toMeasurableEquiv.injective.eq_iff]

@[grind =] theorem isCountable_transportVert_iff (G : BorelGraphBundle.{u, v} R)
    {V : BorelBundle.{u, v} R} (e : BorelBundleEquiv G.vert V) :
    (G.transportVert e).IsCountable ↔ G.IsCountable := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have : Countable ((G.transportVert e).vert.Fiber x) := h.countable_fiber x
    exact Set.countable_coe_iff.mp (G.transportVertFiberIso e x).toEquiv.injective.countable
  · have : Countable (G.vert.Fiber x) := h.countable_fiber x
    exact Set.countable_coe_iff.mp (G.transportVertFiberIso e x).symm.toEquiv.injective.countable

@[grind =] theorem isTreeBundle_transportVert_iff (G : BorelGraphBundle.{u, v} R)
    {V : BorelBundle.{u, v} R} (e : BorelBundleEquiv G.vert V) :
    (G.transportVert e).IsTreeBundle ↔ G.IsTreeBundle := by
  rw [isTreeBundle_iff, isTreeBundle_iff, G.isCountable_transportVert_iff e]
  exact and_congr_right fun _ ↦ forall_congr' fun x ↦
    (G.transportVertFiberIso e x).symm.isTree_iff

/-- Realizing `V` on the nose (`T.vert = V`) is equivalent to realizing `V` up to
`BorelBundleEquiv T.vert V`. -/
theorem exists_vert_eq_iff_exists_borelBundleEquiv (V : BorelBundle.{u, v} R) :
    (∃ T : BorelGraphBundle.{u, v} R, T.vert = V ∧ T.IsTreeBundle ∧ T.edge.IsQuasiPeriodic) ↔
    (∃ T : BorelGraphBundle.{u, v} R,
      Nonempty (BorelBundleEquiv T.vert V) ∧ T.IsTreeBundle ∧ T.edge.IsQuasiPeriodic) :=
  ⟨fun ⟨T, hV, htree, hqp⟩ ↦ ⟨T, ⟨hV ▸ BorelBundleEquiv.refl T.vert⟩, htree, hqp⟩,
    fun ⟨T, ⟨e⟩, htree, hqp⟩ ↦
      ⟨T.transportVert e, rfl, (T.isTreeBundle_transportVert_iff e).mpr htree, hqp⟩⟩

variable [StandardBorelSpace X]
/-- Borel `R`-graph bundle on `V` from a symmetric irreflexive measurable `R`-invariant
`B ⊆ (V.fiberProd V).Carrier`. -/
@[expose] def ofFiberProdSubbundle (V : BorelBundle.{u, w} R) {B : Set (V.fiberProd V).Carrier}
    (hB_meas : MeasurableSet B) (hB_inv : (V.fiberProd V).IsInvariant B)
    (hB_symm : ∀ p : (V.fiberProd V).Carrier, p ∈ B →
      (⟨(p.1.2, p.1.1), p.2.symm⟩ : (V.fiberProd V).Carrier) ∈ B)
    (hB_irrefl : ∀ p : (V.fiberProd V).Carrier, p ∈ B → p.1.1 ≠ p.1.2) :
    BorelGraphBundle.{u, w} R :=
  { vert := V, edge := (V.fiberProd V).subbundle hB_meas hB_inv
    symmEdge := ⟨fun e ↦ ⟨⟨(e.1.1.2, e.1.1.1), e.1.2.symm⟩, hB_symm e.1 e.2⟩,
      by intro e; exact e.1.2.symm, by
        let inc := (V.fiberProd V).subbundleIncl hB_meas hB_inv
        exact (((V.sndHom V).comp inc).measurable.prodMk
          ((V.fstHom V).comp inc).measurable).subtype_mk.subtype_mk, by
        intro _ _ _; apply Subtype.ext; apply Subtype.ext
        apply Prod.ext <;> exact V.act_congr rfl rfl _ _⟩
    symmEdge_involutive := by intro _; exact Subtype.ext (Subtype.ext rfl)
    symmEdge_ne := by
      intro e h; exact hB_irrefl e.1 e.2
        (Prod.ext_iff.mp (congrArg Subtype.val (congrArg Subtype.val h))).1.symm
    src := (V.fstHom V).comp ((V.fiberProd V).subbundleIncl hB_meas hB_inv)
    tgt := (V.sndHom V).comp ((V.fiberProd V).subbundleIncl hB_meas hB_inv)
    tgt_eq_src_symm := by intro _; rfl
    src_ne_tgt := by intro e; exact hB_irrefl e.1 e.2
    endpoints_injective := by intro _ _ hs ht; exact Subtype.ext (Subtype.ext (Prod.ext hs ht)) }

@[simp, grind =] lemma ofFiberProdSubbundle_fiberGraph_adj (V : BorelBundle.{u, w} R)
    {B : Set (V.fiberProd V).Carrier} (hB_meas : MeasurableSet B)
    (hB_inv : (V.fiberProd V).IsInvariant B)
    (hB_symm : ∀ p, p ∈ B → (⟨(p.1.2, p.1.1), p.2.symm⟩ : (V.fiberProd V).Carrier) ∈ B)
    (hB_irrefl : ∀ p : (V.fiberProd V).Carrier, p ∈ B → p.1.1 ≠ p.1.2) (x : X) (u w : V.Fiber x) :
    ((ofFiberProdSubbundle V hB_meas hB_inv hB_symm hB_irrefl).fiberGraph x).Adj u w ↔
      (⟨(u.1, w.1), u.2.trans w.2.symm⟩ : (V.fiberProd V).Carrier) ∈ B :=
  ⟨fun ⟨e, hs, ht⟩ ↦ by
    change e.1.1.1 = u.1 at hs; change e.1.1.2 = w.1 at ht
    exact (Subtype.ext (Prod.ext hs ht) :
      e.1 = (⟨(u.1, w.1), u.2.trans w.2.symm⟩ : (V.fiberProd V).Carrier)) ▸ e.2,
   fun hmem ↦ ⟨⟨⟨(u.1, w.1), u.2.trans w.2.symm⟩, hmem⟩, rfl, rfl⟩⟩
end TransportAndSubbundle
end BorelGraphBundle

section PmpConjectures
/-- Subrelations of a `μ`-preserving equivalence relation are `μ`-preserving. -/
theorem IsMeasurePreserving.mono {X : Type*} [MeasurableSpace X] {R S : Setoid X}
    {μ : Measure X} (hR : R.IsMeasurePreserving μ) (hSR : S ≤ R) : S.IsMeasurePreserving μ :=
  fun θ _ hC hsub ↦ hR ⟨θ.toPartialEquiv, θ.measurableSet_source, θ.measurableSet_target,
    θ.measurable_toFun, θ.measurable_invFun, fun x hx ↦ hSR (θ.rel_toFun x hx)⟩ hC hsub

/-- An equivalence relation `R : Setoid X` on `(X, μ)` is **pmp-treeable** (`IsPmpTreeable R μ`)
if some measurable `R`-invariant `μ`-conull `X' ⊆ X` has `IsTreeableBorel (restrict R X')`. -/
@[expose] def IsPmpTreeable {X : Type*} [MeasurableSpace X] (R : Setoid X) (μ : Measure X) : Prop :=
  ∃ X' : Set X, MeasurableSet X' ∧ R.IsInvariantSet X' ∧ μ X'ᶜ = 0 ∧
    IsTreeableBorel (restrict R X')

lemma isPmpTreeable_def {X : Type*} [MeasurableSpace X] (R : Setoid X) (μ : Measure X) :
    IsPmpTreeable R μ = ∃ X' : Set X, MeasurableSet X' ∧ R.IsInvariantSet X' ∧ μ X'ᶜ = 0 ∧
      IsTreeableBorel (restrict R X') := rfl

@[grind =] lemma isPmpTreeable_iff {X : Type*} [MeasurableSpace X] {R : Setoid X}
    {μ : Measure X} : IsPmpTreeable R μ ↔ ∃ X' : Set X, MeasurableSet X' ∧ R.IsInvariantSet X' ∧
      μ X'ᶜ = 0 ∧ IsTreeableBorel (restrict R X') := Iff.rfl

/-- Every everywhere-treeable Borel equivalence relation `R` is pmp-treeable (`X' = Set.univ`). -/
theorem IsTreeableBorel.isPmpTreeable {X : Type*} [MeasurableSpace X] {R : Setoid X}
    (hR : IsTreeableBorel R) (μ : Measure X) : IsPmpTreeable R μ := by
  let Φ : MeasurableOrbitEquiv R (restrict R (Set.univ : Set X)) :=
    ⟨⟨⟨fun x ↦ ⟨x, Set.mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      measurable_id.subtype_mk, measurable_subtype_coe⟩, fun _ _ ↦ Iff.rfl⟩
  exact ⟨Set.univ, MeasurableSet.univ, fun _ _ _ _ ↦ Set.mem_univ _, by simp,
    (MeasurableOrbitEquiv.isTreeableBorel_iff Φ).mp hR⟩

private lemma map_isPmpTreeable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (Φ : MeasurableOrbitEquiv E F) {μ : Measure X}
    (h : IsPmpTreeable E μ) : IsPmpTreeable F (μ.map Φ.toMeasurableEquiv) := by
  obtain ⟨X', hX', hX'_inv, hX'_null, hX'_tree⟩ := h
  let Y' : Set Y := Φ.symm ⁻¹' X'
  have hY' : MeasurableSet Y' := hX'.preimage Φ.symm.toMeasurableEquiv.measurable
  have hY'_inv : F.IsInvariantSet Y' := fun _ _ hF hy₁ ↦
    hX'_inv (Φ.symm.rel_iff.mpr hF) hy₁
  have hY'_null : (μ.map Φ.toMeasurableEquiv) Y'ᶜ = 0 := by
    rw [Measure.map_apply Φ.toMeasurableEquiv.measurable hY'.compl]
    have hpre : Φ.toMeasurableEquiv ⁻¹' Y'ᶜ = X'ᶜ := by ext x; simp [Y']
    rwa [hpre]
  have hmemY' : ∀ x : X', Φ.toMeasurableEquiv x.1 ∈ Y' := fun x ↦ by
    change Φ.symm (Φ x.1) ∈ X'; rw [Φ.symm_apply_apply]; exact x.2
  let Φ_res : MeasurableOrbitEquiv (restrict E X') (restrict F Y') :=
    { toFun := fun x ↦ ⟨Φ.toMeasurableEquiv x.1, hmemY' x⟩
      invFun := fun y ↦ ⟨Φ.symm.toMeasurableEquiv y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1)
      measurable_toFun :=
        (Φ.toMeasurableEquiv.measurable.comp measurable_subtype_coe).subtype_mk (h := hmemY')
      measurable_invFun :=
        (Φ.symm.toMeasurableEquiv.measurable.comp measurable_subtype_coe).subtype_mk
      rel_iff' := fun _ _ ↦ Φ.rel_iff.symm }
  exact ⟨Y', hY', hY'_inv, hY'_null, (MeasurableOrbitEquiv.isTreeableBorel_iff Φ_res).mp hX'_tree⟩

/-- Measurable orbit equivalences preserve and reflect `PaperLib.Setoid.IsPmpTreeable`. -/
theorem MeasurableOrbitEquiv.isPmpTreeable_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {E : Setoid X} {F : Setoid Y} (Φ : MeasurableOrbitEquiv E F)
    (μ : Measure X) : IsPmpTreeable E μ ↔ IsPmpTreeable F (μ.map Φ.toMeasurableEquiv) := by
  refine ⟨map_isPmpTreeable Φ, fun hF ↦ ?_⟩
  have hback := map_isPmpTreeable Φ.symm hF
  rwa [MeasurableOrbitEquiv.symm_toMeasurableEquiv,
    Measure.map_map Φ.toMeasurableEquiv.symm.measurable Φ.toMeasurableEquiv.measurable,
    Φ.toMeasurableEquiv.symm_comp_self, Measure.map_id] at hback

/-- Comapping finite-index pairs along an equivalence `e : Y ≃ X` preserves `HasFiniteIndex`. -/
theorem hasFiniteIndex_comap_equiv {X Y : Type*} {S R : Setoid X} (e : Y ≃ X)
    (h : S.HasFiniteIndex R) : (S.comap e).HasFiniteIndex (R.comap e) := by
  refine ⟨fun _ _ hr ↦ h.le hr, fun y ↦ ?_⟩
  let qmap : Quotient S → Quotient (S.comap e) :=
    @Quotient.map' X Y S (S.comap e) e.symm fun x₁ x₂ hx ↦ by
      change S (e (e.symm x₁)) (e (e.symm x₂))
      rw [e.apply_symm_apply, e.apply_symm_apply]; exact hx
  exact ((h.finite_classes (e y)).image qmap).subset fun q ⟨y', hy', hq⟩ ↦
    ⟨⟦e y'⟧, ⟨e y', hy', rfl⟩, hq ▸ Quotient.sound (by
      change S (e (e.symm (e y'))) (e y'); rw [e.apply_symm_apply])⟩

/-- **PMP Almost-Stability Conjecture** (Pichot 2026, Question 1.2, extending Dicks–Dunwoody 1989,
Chapter III): over any pmp countable Borel equivalence relation `(X, R, μ)` on a standard Borel
probability space and any quasi-periodic countable Borel `R`-bundle `E`, every `R`-stable
almost-equality class bundle over `E` restricts on a measurable `R`-invariant `μ`-conull `X' ⊆ X`
to the vertex bundle of a Borel `(restrict R X')`-tree bundle with quasi-periodic edge bundle. -/
@[expose] def PmpAlmostStabilityConjecture : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (R : Setoid X) (hR : R.IsCountableBorel), R.IsMeasurePreserving μ →
    ∀ (E : BorelBundle.{0, 0} R) (hE : E.IsCountable), E.IsQuasiPeriodic →
    ∀ (A : Set (E.powerBundle hR.isBorel hE).Carrier)
      (hA : E.IsStableAlmostEqClass hR.isBorel hE A),
      ∃ (X' : Set X) (hX' : MeasurableSet X'), R.IsInvariantSet X' ∧ μ X'ᶜ = 0 ∧
        ∃ T : BorelGraphBundle.{0, 0} (restrict R X'),
          T.vert = (E.stableAlmostEqBundle hR.isBorel hE hA).restrictBase hX' ∧
          T.IsTreeBundle ∧ T.edge.IsQuasiPeriodic

theorem pmpAlmostStabilityConjecture_def :
    PmpAlmostStabilityConjecture =
      (∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
        [IsProbabilityMeasure μ] (R : Setoid X) (hR : R.IsCountableBorel),
        R.IsMeasurePreserving μ → ∀ (E : BorelBundle.{0, 0} R) (hE : E.IsCountable),
        E.IsQuasiPeriodic → ∀ (A : Set (E.powerBundle hR.isBorel hE).Carrier)
          (hA : E.IsStableAlmostEqClass hR.isBorel hE A),
          ∃ (X' : Set X) (hX' : MeasurableSet X'), R.IsInvariantSet X' ∧ μ X'ᶜ = 0 ∧
            ∃ T : BorelGraphBundle.{0, 0} (restrict R X'),
              T.vert = (E.stableAlmostEqBundle hR.isBorel hE hA).restrictBase hX' ∧
              T.IsTreeBundle ∧ T.edge.IsQuasiPeriodic) := rfl

@[grind =] theorem pmpAlmostStabilityConjecture_iff :
    PmpAlmostStabilityConjecture ↔
      ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
        [IsProbabilityMeasure μ] (R : Setoid X) (hR : R.IsCountableBorel),
        R.IsMeasurePreserving μ → ∀ (E : BorelBundle.{0, 0} R) (hE : E.IsCountable),
        E.IsQuasiPeriodic → ∀ (A : Set (E.powerBundle hR.isBorel hE).Carrier)
          (hA : E.IsStableAlmostEqClass hR.isBorel hE A),
          ∃ (X' : Set X) (hX' : MeasurableSet X'), R.IsInvariantSet X' ∧ μ X'ᶜ = 0 ∧
            ∃ T : BorelGraphBundle.{0, 0} (restrict R X'),
              T.vert = (E.stableAlmostEqBundle hR.isBorel hE hA).restrictBase hX' ∧
              T.IsTreeBundle ∧ T.edge.IsQuasiPeriodic := Iff.rfl

/-- Universe-polymorphic elimination of `PaperLib.Setoid.PmpAlmostStabilityConjecture` via
`MeasureTheory.embeddingReal`. -/
theorem PmpAlmostStabilityConjecture.elim (hQ : PmpAlmostStabilityConjecture)
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {R : Setoid X} (hR : R.IsCountableBorel)
    (hmp : R.IsMeasurePreserving μ) (E : BorelBundle.{u, v} R) (hE : E.IsCountable)
    (hE_qp : E.IsQuasiPeriodic) {A : Set (E.powerBundle hR.isBorel hE).Carrier}
    (hA : E.IsStableAlmostEqClass hR.isBorel hE A) :
    ∃ (X' : Set X) (hX' : MeasurableSet X'), R.IsInvariantSet X' ∧ μ X'ᶜ = 0 ∧
      ∃ T : BorelGraphBundle.{u, max u v} (restrict R X'),
        T.vert = (E.stableAlmostEqBundle hR.isBorel hE hA).restrictBase hX' ∧
        T.IsTreeBundle ∧ T.edge.IsQuasiPeriodic := by
  let C₀ : Type := Set.range (embeddingReal E.Carrier)
  have instC₀ : StandardBorelSpace C₀ :=
    (measurableEmbedding_embeddingReal E.Carrier).measurableSet_range.standardBorel
  let eE : E.Carrier ≃ᵐ C₀ := (measurableEmbedding_embeddingReal E.Carrier).equivRange
  let E₁ : BorelBundle.{u, 0} R := E.retypeCarrier eE
  let e₁ : BorelBundleEquiv E E₁ := E.retypeCarrierEquiv eE
  have hE₁ : E₁.IsCountable := e₁.isCountable_iff.mp hE
  have hE₁_qp : E₁.IsQuasiPeriodic := e₁.isQuasiPeriodic_iff.mp hE_qp
  let e₁Pow := e₁.powerBundleEquiv hR.isBorel hE hE₁
  let A₁ : Set (E₁.powerBundle hR.isBorel hE₁).Carrier := e₁Pow.symm ⁻¹' A
  have hA₁ : E₁.IsStableAlmostEqClass hR.isBorel hE₁ A₁ :=
    e₁.preimage_symm_isStableAlmostEqClass hR.isBorel hE hE₁ hA
  let e₁Stab := e₁.stableAlmostEqBundleEquiv hR.isBorel hE hE₁ hA
  let Y : Type := Set.range (embeddingReal X)
  have instY : StandardBorelSpace Y :=
    (measurableEmbedding_embeddingReal X).measurableSet_range.standardBorel
  let eX : X ≃ᵐ Y := (measurableEmbedding_embeddingReal X).equivRange
  let Q : Setoid Y := R.comap eX.symm
  let Φ : MeasurableOrbitEquiv Q R := ⟨eX.symm, fun _ _ ↦ Iff.rfl⟩
  let ν : Measure Y := μ.map eX
  have instν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff eX.measurable.aemeasurable).mpr inferInstance
  have hQ_cnt : Q.IsCountableBorel := Φ.symm.isCountableBorel_iff.mp hR
  have hQ_mp : Q.IsMeasurePreserving ν := by
    change Q.IsMeasurePreserving (μ.map Φ.symm.toMeasurableEquiv)
    exact Φ.symm.map_isMeasurePreserving hmp
  let E₀ : BorelBundle.{0, 0} Q := E₁.comapOrbit Φ
  have hE₀ : E₀.IsCountable := (E₁.comapOrbit_isCountable_iff Φ).mpr hE₁
  have hE₀_qp : E₀.IsQuasiPeriodic := (E₁.comapOrbit_isQuasiPeriodic_iff Φ).mpr hE₁_qp
  let e₀Pow := E₁.comapOrbitPowerEquiv Φ hQ_cnt.isBorel hR.isBorel hE₁
  let A₀ : Set (E₀.powerBundle hQ_cnt.isBorel hE₀).Carrier :=
    e₀Pow ⁻¹' (A₁ : Set ((E₁.powerBundle hR.isBorel hE₁).comapOrbit Φ).Carrier)
  have hA₀ : E₀.IsStableAlmostEqClass hQ_cnt.isBorel hE₀ A₀ :=
    E₁.comapOrbit_isStableAlmostEqClass Φ hQ_cnt.isBorel hR.isBorel hE₁ hA₁
  obtain ⟨Y', hY', hY'_inv, hY'_null, T₀, hT₀_vert, hT₀_tree, hT₀_edge⟩ :=
    hQ Y ν Q hQ_cnt hQ_mp E₀ hE₀ hE₀_qp A₀ hA₀
  let X' : Set X := eX ⁻¹' Y'
  have hX' : MeasurableSet X' := hY'.preimage eX.measurable
  have hX'_inv : R.IsInvariantSet X' := fun x₁ x₂ hR_rel hx₁ ↦
    hY'_inv (Φ.symm.rel_iff.mpr hR_rel) hx₁
  have hX'_null : μ X'ᶜ = 0 := by
    rwa [← Set.preimage_compl, ← Measure.map_apply eX.measurable hY'.compl]
  let me_res : X' ≃ᵐ Y' :=
    { toFun := fun x ↦ ⟨eX x.1, x.2⟩
      invFun := fun y ↦ ⟨eX.symm y.1, by
        change eX (eX.symm y.1) ∈ Y'; rw [eX.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (eX.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eX.apply_symm_apply y.1)
      measurable_toFun := (eX.measurable.comp measurable_subtype_coe).subtype_mk
      measurable_invFun :=
        (eX.symm.measurable.comp measurable_subtype_coe).subtype_mk (h := fun y ↦ by
          change eX (eX.symm y.1) ∈ Y'; rw [eX.apply_symm_apply]; exact y.2) }
  let Φ_res : MeasurableOrbitEquiv (restrict R X') (restrict Q Y') :=
    { toMeasurableEquiv := me_res
      rel_iff' := fun x₁ x₂ ↦ by
        change R x₁.1 x₂.1 ↔ R (eX.symm (eX x₁.1)) (eX.symm (eX x₂.1))
        rw [eX.symm_apply_apply, eX.symm_apply_apply] }
  let T₁ : BorelGraphBundle.{u, 0} (restrict R X') := T₀.comapOrbit Φ_res
  let T₂ : BorelGraphBundle.{u, max u v} (restrict R X') := T₁.ulift.{u, 0, max u v}
  let eqStab := E₁.comapOrbitStableAlmostEqEquiv Φ hQ_cnt.isBorel hR.isBorel hE₁ hA₁
  let eqRest := (E₁.stableAlmostEqBundle hR.isBorel hE₁ hA₁).comapOrbitRestrictBaseEquiv
    Φ hX' hY' (fun y ↦ by
      change y ∈ Y' ↔ eX (eX.symm y) ∈ Y'; rw [eX.apply_symm_apply])
    Φ_res (fun _ ↦ rfl)
  let eqTail :=
    ((eqStab.restrictBase hY').comapOrbit Φ_res).trans (eqRest.trans (e₁Stab.symm.restrictBase hX'))
  have instUL : StandardBorelSpace (ULift.{max u v, 0} T₁.vert.Carrier) :=
    (MeasurableEquiv.ulift.{0, max u v}
      (α := T₁.vert.Carrier)).measurableEmbedding.standardBorel
  let eVert : BorelBundleEquiv T₂.vert
      ((E.stableAlmostEqBundle hR.isBorel hE hA).restrictBase hX') :=
    (T₁.vert.retypeCarrierEquiv MeasurableEquiv.ulift.{0, max u v}.symm).symm.trans <| by
      change BorelBundleEquiv (T₀.vert.comapOrbit Φ_res) _
      rw [hT₀_vert]; exact eqTail
  exact ⟨X', hX', hX'_inv, hX'_null, T₂.transportVert eVert, rfl,
    (T₂.isTreeBundle_transportVert_iff eVert).mpr ((T₁.ulift_isTreeBundle_iff).mpr
      ((T₀.comapOrbit_isTreeBundle_iff Φ_res).mpr hT₀_tree)),
    (T₁.ulift_edge_isQuasiPeriodic_iff).mpr
      ((T₀.edge.comapOrbit_isQuasiPeriodic_iff Φ_res).mpr hT₀_edge)⟩

/-- **Finite-Index Treeability Conjecture** (Gaboriau 2000; Kechris–Miller 2004, Problem 28.7):
every pmp countable Borel equivalence relation `(X, R, μ)` on a standard Borel probability space
containing a treeable Borel subrelation `S ≤ R` of finite index in `R` is pmp-treeable. -/
@[expose] def FiniteIndexTreeabilityConjecture : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (R S : Setoid X), R.IsCountableBorel → R.IsMeasurePreserving μ → S ≤ R →
    IsTreeableBorel S → S.HasFiniteIndex R → IsPmpTreeable R μ

theorem finiteIndexTreeabilityConjecture_def :
    FiniteIndexTreeabilityConjecture =
      (∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
        [IsProbabilityMeasure μ] (R S : Setoid X), R.IsCountableBorel →
        R.IsMeasurePreserving μ → S ≤ R → IsTreeableBorel S → S.HasFiniteIndex R →
        IsPmpTreeable R μ) := rfl

@[grind =] theorem finiteIndexTreeabilityConjecture_iff :
    FiniteIndexTreeabilityConjecture ↔
      ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
        [IsProbabilityMeasure μ] (R S : Setoid X), R.IsCountableBorel →
        R.IsMeasurePreserving μ → S ≤ R → IsTreeableBorel S → S.HasFiniteIndex R →
        IsPmpTreeable R μ := Iff.rfl

/-- Universe-polymorphic elimination of `PaperLib.Setoid.FiniteIndexTreeabilityConjecture` via
`MeasureTheory.embeddingReal`. -/
theorem FiniteIndexTreeabilityConjecture.isPmpTreeable
    (hC : FiniteIndexTreeabilityConjecture) {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {R S : Setoid X}
    (hR : R.IsCountableBorel) (hmp : R.IsMeasurePreserving μ) (hSR : S ≤ R)
    (hS : IsTreeableBorel S) (hidx : S.HasFiniteIndex R) : IsPmpTreeable R μ := by
  let Y : Type := Set.range (embeddingReal X)
  have instY : StandardBorelSpace Y :=
    (measurableEmbedding_embeddingReal X).measurableSet_range.standardBorel
  let eX : X ≃ᵐ Y := (measurableEmbedding_embeddingReal X).equivRange
  let R₀ : Setoid Y := R.comap eX.symm
  let S₀ : Setoid Y := S.comap eX.symm
  let ΦR : MeasurableOrbitEquiv R R₀ :=
    ⟨eX, fun x₁ x₂ ↦ by
      change R x₁ x₂ ↔ R (eX.symm (eX x₁)) (eX.symm (eX x₂))
      rw [eX.symm_apply_apply, eX.symm_apply_apply]⟩
  let ΦS : MeasurableOrbitEquiv S S₀ :=
    ⟨eX, fun x₁ x₂ ↦ by
      change S x₁ x₂ ↔ S (eX.symm (eX x₁)) (eX.symm (eX x₂))
      rw [eX.symm_apply_apply, eX.symm_apply_apply]⟩
  let ν : Measure Y := μ.map eX
  have instν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff eX.measurable.aemeasurable).mpr inferInstance
  exact (MeasurableOrbitEquiv.isPmpTreeable_iff ΦR μ).mpr
    (hC Y ν R₀ S₀ (ΦR.isCountableBorel_iff.mp hR) (ΦR.map_isMeasurePreserving hmp)
      (fun _ _ h ↦ hSR h) ((MeasurableOrbitEquiv.isTreeableBorel_iff ΦS).mp hS)
      (hasFiniteIndex_comap_equiv eX.symm.toEquiv hidx))
end PmpConjectures

/-! ### 3. Unconditional smooth base cases -/

section SmoothBaseCases
private lemma star_isTree {α : Type*} (c : α) :
    (_root_.SimpleGraph.fromRel fun u w : α ↦ u ≠ w ∧ (u = c ∨ w = c)).IsTree := by
  let G := _root_.SimpleGraph.fromRel fun u w : α ↦ u ≠ w ∧ (u = c ∨ w = c)
  have hadj_iff : ∀ u w : α, G.Adj u w ↔ u ≠ w ∧ (u = c ∨ w = c) := fun u w ↦ by
    simp only [G, _root_.SimpleGraph.fromRel_adj]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, by rcases h with ⟨_, h⟩ | ⟨_, h⟩; exacts [h, Or.symm h]⟩,
      fun ⟨hne, h⟩ ↦ ⟨hne, Or.inl ⟨hne, h⟩⟩⟩
  have : Nonempty α := ⟨c⟩
  have hreach_c : ∀ u : α, G.Reachable u c := fun u ↦ by
    by_cases huc : u = c
    · subst huc; exact _root_.SimpleGraph.Reachable.refl u
    · exact ((hadj_iff u c).mpr ⟨huc, Or.inr rfl⟩).reachable
  refine ⟨⟨fun u w ↦ (hreach_c u).trans (hreach_c w).symm⟩, ?_⟩
  rw [_root_.SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u w hadj; rw [_root_.SimpleGraph.isBridge_iff]; intro hreach
  obtain ⟨p⟩ := hreach; obtain ⟨hne, rfl | rfl⟩ := (hadj_iff u w).mp hadj
  · cases p.reverse with
    | nil => exact hne rfl
    | @cons _ z _ hadj_del _ =>
      rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj_del
      obtain ⟨_, rfl | rfl⟩ := (hadj_iff w z).mp hadj_del.1
      · exact hne rfl
      · exact hadj_del.2 Sym2.eq_swap
  · cases p with
    | nil => exact hne rfl
    | @cons _ z _ hadj_del _ =>
      rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj_del
      obtain ⟨_, rfl | rfl⟩ := (hadj_iff u z).mp hadj_del.1
      · exact hne rfl
      · exact hadj_del.2 rfl

/-- Over any smooth countable Borel equivalence relation `R` on a standard Borel space `X`, every
countable Borel `R`-bundle `V` with nonempty fibers is the vertex bundle `T.vert = V` of a
quasi-periodic Borel `R`-tree bundle `T` with quasi-periodic edge bundle (fiberwise star trees
centered at an `R`-equivariant Lusin–Novikov section). -/
theorem IsSmooth.exists_isQuasiPeriodicTree_of_nonempty_fiber {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {R : Setoid X} (hR : R.IsCountableBorel) (hS : R.IsSmooth)
    (V : BorelBundle.{u, w} R) (hV_cnt : V.IsCountable)
    (hV_ne : ∀ x : X, Nonempty (V.Fiber x)) :
    ∃ T : BorelGraphBundle.{u, w} R,
      T.vert = V ∧ T.IsQuasiPeriodicTree ∧ T.edge.IsQuasiPeriodic := by
  by_cases hneX : Nonempty X
  · have : Nonempty V.Carrier := ⟨(hV_ne hneX.some).some.1⟩
    let B₀ : BorelBundle.{u, u} R :=
      { Carrier := X, instMeasurableSpace := inferInstance, instStandardBorelSpace := inferInstance
        proj := id, measurable_proj := measurable_id, act := fun {x} _ _ ↦ x
        proj_act := fun _ _ ↦ rfl, act_refl := fun _ ↦ rfl, act_trans := fun _ _ _ ↦ rfl
        measurable_act := measurable_fst.comp measurable_subtype_coe }
    have horb_B₀ : B₀.orbitSetoid = R :=
      _root_.Setoid.ext fun _ _ ↦ ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, rfl⟩⟩
    obtain ⟨D, hD⟩ :=
      (B₀.isSmooth_orbitSetoid_iff_hasFundamentalDomain hR).mp (horb_B₀.symm ▸ hS)
    obtain ⟨q, hq_meas, hq_rel, _, hq_iff⟩ := hD.exists_measurable_selector hR.isBorel
    let c : X → X := fun x ↦ (q x).1
    have hc_meas : Measurable c := measurable_subtype_coe.comp hq_meas
    have hrel_c : ∀ x : X, R x (c x) := fun x ↦ (hq_rel x).1
    have hΓV_cnt : ∀ x : X, (verticalSection (fiberGraph V.proj Set.univ) x).Countable := fun x ↦ by
      rw [verticalSection_fiberGraph, Set.univ_inter]; exact hV_cnt x
    obtain ⟨PV, hPV_meas, hPV_sec, hPV_cov⟩ :=
      (V.measurable_proj.measurableSet_fiberGraph MeasurableSet.univ)
        |>.exists_countable_encard_verticalSection_le_one hΓV_cnt
    let σ₀ : X → V.Carrier := countableUnionSelector PV
    have hσ₀_meas : Measurable σ₀ :=
      measurable_countableUnionSelector hPV_meas (M := fun _ ↦ 1) hPV_sec
    have hσ₀_proj : ∀ x : X, V.proj (σ₀ x) = x := fun x ↦ by
      obtain ⟨v_x⟩ := hV_ne x
      have hx_mem : x ∈ Prod.fst '' (⋃ n : ℕ, PV n) := by
        rw [hPV_cov, fst_image_fiberGraph]; exact ⟨v_x.1, Set.mem_univ _, v_x.2⟩
      have hmem := mem_iUnion_countableUnionSelector
        (fun n z ↦ Set.finite_of_encard_le_coe (hPV_sec n z)) hx_mem
      rw [hPV_cov, mem_fiberGraph] at hmem; exact hmem.2
    have hrel_σ₀ : ∀ x : X, R x (V.proj (σ₀ (c x))) := fun x ↦ (hσ₀_proj (c x)).symm ▸ hrel_c x
    let σ : X → V.Carrier := fun x ↦ V.act (σ₀ (c x)) (hrel_σ₀ x)
    have hσ_meas : Measurable σ :=
      V.measurable_act_comp measurable_id (hσ₀_meas.comp hc_meas) hrel_σ₀
    have hσ_proj : ∀ x : X, V.proj (σ x) = x := fun x ↦ V.proj_act (σ₀ (c x)) (hrel_σ₀ x)
    have hσ_equiv : ∀ {x y : X} (h : R x y), V.act (σ y) ((hσ_proj y).symm ▸ h) = σ x :=
      fun {x y} h ↦ by
        dsimp only [σ, c]; rw [V.act_act]
        exact V.act_congr rfl (congrArg (σ₀ ∘ Subtype.val) ((hq_iff x y).mp ⟨h, rfl⟩).symm) _ _
    let FP := V.fiberProd V
    let B : Set FP.Carrier :=
      {p : FP.Carrier | p.1.1 ≠ p.1.2 ∧ (p.1.1 = σ (V.proj p.1.1) ∨ p.1.2 = σ (V.proj p.1.2))}
    have hfst : Measurable (V.fstHom V) := (V.fstHom V).measurable
    have hsnd : Measurable (V.sndHom V) := (V.sndHom V).measurable
    have hB_meas : MeasurableSet B :=
      (hfst.measurableSet_eq_of_standardBorel hsnd).compl.inter
        ((hfst.measurableSet_eq_of_standardBorel (hσ_meas.comp (V.measurable_proj.comp hfst))).union
          (hsnd.measurableSet_eq_of_standardBorel (hσ_meas.comp (V.measurable_proj.comp hsnd))))
    have hB_inv : FP.IsInvariant B := by
      intro x p h ⟨hne, hor⟩
      let w₁ : V.Carrier := p.1.1; let w₂ : V.Carrier := p.1.2
      have hp_eq : V.proj w₁ = V.proj w₂ := p.2
      have h1 : R x (V.proj w₁) := h; have h2 : R x (V.proj w₂) := hp_eq ▸ h1
      refine ⟨fun heq ↦ hne (congrArg Subtype.val ((V.fiberEquiv h1).injective
        (Subtype.ext heq : V.fiberEquiv h1 ⟨w₁, rfl⟩ = V.fiberEquiv h1 ⟨w₂, hp_eq.symm⟩))), ?_⟩
      change V.act w₁ h1 = σ (V.proj (V.act w₁ h1)) ∨ V.act w₂ h2 = σ (V.proj (V.act w₂ h2))
      rw [V.proj_act, V.proj_act]
      rcases hor with h1_eq | h2_eq
      · exact Or.inl ((V.act_congr rfl h1_eq h1 ((hσ_proj (V.proj w₁)).symm ▸ h1)).trans
          (hσ_equiv h1))
      · exact Or.inr ((V.act_congr rfl h2_eq h2 ((hσ_proj (V.proj w₂)).symm ▸ h2)).trans
          (hσ_equiv h2))
    let T := BorelGraphBundle.ofFiberProdSubbundle V hB_meas hB_inv
      (fun _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩) (fun _ hp ↦ hp.1)
    have hV_qp : V.IsQuasiPeriodic := IsSmooth.isQuasiPeriodic_borelBundle hR hS V
    have hT_tree : T.IsTreeBundle := by
      refine ⟨hV_cnt, fun x ↦ ?_⟩
      let center : V.Fiber x := ⟨σ x, hσ_proj x⟩
      have hfg_eq : (T.fiberGraph x : _root_.SimpleGraph (V.Fiber x)) =
          _root_.SimpleGraph.fromRel
            (fun u w : V.Fiber x ↦ u ≠ w ∧ (u = center ∨ w = center)) := by
        ext (u : V.Fiber x) (w : V.Fiber x)
        rw [show (T.fiberGraph x).Adj u w ↔ _ from
          BorelGraphBundle.ofFiberProdSubbundle_fiberGraph_adj V hB_meas hB_inv _ _ x u w,
          _root_.SimpleGraph.fromRel_adj]
        refine ⟨fun ⟨hne, hor⟩ ↦ ?_, fun ⟨hne_uw, hsym⟩ ↦ ?_⟩
        · have hne_uw : u ≠ w := Subtype.coe_ne_coe.mp hne
          have hor_uw : u = center ∨ w = center := by
            rcases hor with h1 | h2
            · exact Or.inl (Subtype.ext (h1.trans (congrArg σ u.2)))
            · exact Or.inr (Subtype.ext (h2.trans (congrArg σ w.2)))
          exact ⟨hne_uw, Or.inl ⟨hne_uw, hor_uw⟩⟩
        · have hor : u = center ∨ w = center := by
            rcases hsym with ⟨_, h⟩ | ⟨_, h⟩; exacts [h, Or.symm h]
          refine ⟨Subtype.coe_ne_coe.mpr hne_uw, ?_⟩
          rcases hor with rfl | rfl
          · exact Or.inl (congrArg σ (hσ_proj x)).symm
          · exact Or.inr (congrArg σ (hσ_proj x)).symm
      change (T.fiberGraph x : _root_.SimpleGraph (V.Fiber x)).IsTree
      rw [hfg_eq]; exact star_isTree center
    have hT_qpt : T.IsQuasiPeriodicTree := ⟨hT_tree, hV_qp⟩
    exact ⟨T, rfl, hT_qpt, hT_qpt.isQuasiPeriodicGraph.2⟩
  · have hempX : IsEmpty X := not_nonempty_iff.mp hneX
    have hempV : IsEmpty V.Carrier := ⟨fun v ↦ hempX.elim (V.proj v)⟩
    let T : BorelGraphBundle.{u, w} R :=
      ⟨V, V, BorelBundleHom.id V, fun e ↦ hempV.elim e, fun e ↦ hempV.elim e,
        BorelBundleHom.id V, BorelBundleHom.id V, fun e ↦ hempV.elim e, fun e ↦ hempV.elim e,
        fun e ↦ hempV.elim e⟩
    have hV_qp : V.IsQuasiPeriodic := IsSmooth.isQuasiPeriodic_borelBundle hR hS V
    exact ⟨T, rfl, ⟨⟨hV_cnt, fun x ↦ hempX.elim x⟩, hV_qp⟩, hV_qp⟩

/-- **Smooth Almost Stability**: over smooth countable Borel `R`, every `R`-stable almost-equality
class bundle is the vertex bundle of a quasi-periodic Borel `R`-tree bundle with quasi-periodic
edge bundle. -/
theorem IsSmooth.exists_isQuasiPeriodicTree_stableAlmostEqBundle {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {R : Setoid X} (hR : R.IsCountableBorel) (hS : R.IsSmooth)
    (E : BorelBundle.{u, v} R) (hE : E.IsCountable)
    {A : Set (E.powerBundle hR.isBorel hE).Carrier}
    (hA : E.IsStableAlmostEqClass hR.isBorel hE A) :
    ∃ T : BorelGraphBundle.{u, max u v} R,
      T.vert = E.stableAlmostEqBundle hR.isBorel hE hA ∧
      T.IsQuasiPeriodicTree ∧ T.edge.IsQuasiPeriodic :=
  IsSmooth.exists_isQuasiPeriodicTree_of_nonempty_fiber hR hS
    (E.stableAlmostEqBundle hR.isBorel hE hA)
    (E.isCountable_stableAlmostEqBundle hR.isBorel hE hA)
    (E.nonempty_fiber_stableAlmostEqBundle hR.isBorel hE hA)

/-- `(⊥ : Setoid Z).finRel` coincides with equality `⊥` on `NonemptyBorelFinset Z`. -/
@[simp, grind =] theorem finRel_bot_eq_bot (Z : Type*) : (⊥ : Setoid Z).finRel = ⊥ := by
  ext a b; rw [finRel_iff_forall_exists]
  refine ⟨fun ⟨hab, hba⟩ ↦ ?_, fun h ↦ by
    subst h; exact ⟨fun z hz ↦ ⟨z, hz, rfl⟩, fun w hw ↦ ⟨w, hw, rfl⟩⟩⟩
  apply NonemptyBorelFinset.ext; rcases a with ⟨⟨fa⟩, _⟩; rcases b with ⟨⟨fb⟩, _⟩; congr; ext z
  exact ⟨fun hz ↦ let ⟨_, hw, hzw⟩ := hab z hz; hzw ▸ hw,
    fun hz ↦ let ⟨_, hw, hzw⟩ := hba z hz; hzw ▸ hw⟩

/-- **Smooth Finite-Index Permanence**: countable Borel finite-index extensions of smooth
equivalence relations on standard Borel spaces are smooth. -/
theorem IsSmooth.of_hasFiniteIndex {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {R S : Setoid X} (hR : R.IsCountableBorel) (hS_smooth : S.IsSmooth)
    (hidx : S.HasFiniteIndex R) : R.IsSmooth := by
  have hR_to_Sfin : R.BorelReducible S.finRel := hidx.borelReducible_finRel hS_smooth.isBorel hR
  obtain ⟨f, hf_meas, hf_iff⟩ := isSmooth_iff.mp hS_smooth
  have hS_to_bot : S.BorelReducible (⊥ : Setoid (ℕ → Bool)) :=
    borelReducible_iff.mpr ⟨f, hf_meas, hf_iff⟩
  have hSfin_to_bot : S.finRel.BorelReducible (⊥ : Setoid (NonemptyBorelFinset (ℕ → Bool))) := by
    rw [← finRel_bot_eq_bot (ℕ → Bool)]; exact hS_to_bot.finRel
  exact (hR_to_Sfin.trans hSfin_to_bot).isSmooth (isSmooth_bot_iff.mpr inferInstance)

/-- Countable Borel finite-index extensions of smooth relations are treeable Borel. -/
theorem IsSmooth.isTreeableBorel_of_hasFiniteIndex {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {R S : Setoid X} (hR : R.IsCountableBorel) (hS_smooth : S.IsSmooth)
    (hidx : S.HasFiniteIndex R) : IsTreeableBorel R :=
  IsSmooth.isTreeableBorel hR (IsSmooth.of_hasFiniteIndex hR hS_smooth hidx)
end SmoothBaseCases
end PaperLib.Setoid
