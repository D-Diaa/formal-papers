module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Multigraphon.Convergence
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Exposure
public import TauCeti.Combinatorics.SimpleGraph.Finite

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.McDiarmid.Basic

/-!
# Two-Stage Random Multiplex Sampling and Bernoulli Rounding

This module develops the finite sampling law of a `MultiplexKernel`, its exact moment and Boolean
Möbius identities, and the padded-exposure Bernoulli rounding concentration bound:

1. **Two-stage $K$-random multiplex sampling**:
   - `multiplexActiveLayers`: active layer subset of a multiplex `G : S → SimpleGraph V` on an
     unordered pair `e : Sym2 V`.
   - `sampleMultiplexIntegrand`, `sampleMultiplexMass`, and
     `sampleMultiplex K n : Measure (S → SimpleGraph (Fin n))` with
     `[IsProbabilityMeasure (sampleMultiplex K n)]` and `@[simp]` singleton mass evaluation.
   - `integral_multiplexInjHomDensity_sampleMultiplex`: exact unbiasedness of injective
     edge-colored simple-graph homomorphism densities under `sampleMultiplex K n`.
   - `sampleMultiplex_eq_of_forall_multiplexHomDensity_eq`: two `MultiplexKernel`s with identical
     `n`-vertex edge-colored homomorphism densities induce the exact same `n`-vertex sampling law,
     proved via edgewise Boolean Möbius expansion.
2. **Padded exposure and Bernoulli rounding concentration**:
   - `exposedMultiplex`: presentation of `sampleMultiplex K n` as the pushforward of the product
     exposure measure `exposureMeasure μ n` (`map_exposedMultiplex`).
   - `exposedMultiplex_layer_cutNorm_concentration`: McDiarmid sub-Gaussian concentration of each
     sampled layer around the latent weighted pullback `K.toMultigraphon.comap`.

Simultaneous point sampling, the multigraphon second sampling lemma, separation of consistent
multigraphons, and random multiplex convergence in probability are developed downstream in
`PaperLib.Combinatorics.ExtremalGraphTheory.Multigraphon.Separation`.

## Main declarations

Declarations reside in namespace `PaperLib.DenseGraphLimits`:

- `multiplexActiveLayers`, `mem_multiplexActiveLayers_iff`, `mem_multiplexActiveLayers_mk_iff`.
- `sampleMultiplexIntegrand`, `sampleMultiplexMass`, `hasSum_sampleMultiplexMass`,
  `sampleMultiplex`, `sampleMultiplex_isProbabilityMeasure`, `sampleMultiplex_singleton`,
  `sampleMultiplex_real_singleton`.
- `integral_multiplexInjHomDensity_sampleMultiplex`,
  `sampleMultiplex_eq_of_forall_multiplexHomDensity_eq`.
- `exposedMultiplex`, `measurable_exposedMultiplex`, `map_exposedMultiplex`,
  `exposedMultiplex_layer_cutNorm_concentration`.

## References

- R. Abraham, J.-F. Delmas, and J. Weibel, *Probability-graphons: Limits of large dense weighted
  graphs*, Innovations in Graph Theory 2 (2025), 25–117, `doi:10.5802/igt.7`.
- L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012),
  `doi:10.1090/coll/060`.
- C. Borgs, J. T. Chayes, L. Lovász, V. T. Sós, and K. Vesztergombi, *Convergent sequences of
  dense graphs I* (Adv. Math. 219, 2008, `doi:10.1016/j.aim.2008.07.008`) & *II* (Ann. Math.
  176, 2012, `doi:10.4007/annals.2012.176.1.2`).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

namespace PaperLib.DenseGraphLimits

open TauCeti.DenseGraphLimits

/-! ### 1. Two-stage random multiplex sampling from a `MultiplexKernel` -/

section SamplingDef

variable {S : Type*} [Fintype S]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Active layers of a multiplex `G : S → SimpleGraph V` on an unordered pair `e : Sym2 V`. -/
def multiplexActiveLayers {V : Type*} (G : S → SimpleGraph V) (e : Sym2 V) : Finset S := by
  classical exact Finset.univ.filter fun s : S ↦ e ∈ (G s).edgeSet

theorem mem_multiplexActiveLayers_iff {V : Type*} (G : S → SimpleGraph V) (e : Sym2 V) (s : S) :
    s ∈ multiplexActiveLayers G e ↔ e ∈ (G s).edgeSet := by classical simp [multiplexActiveLayers]

@[simp]
theorem mem_multiplexActiveLayers_mk_iff {V : Type*} (G : S → SimpleGraph V) (a b : V) (s : S) :
    s ∈ multiplexActiveLayers G s(a, b) ↔ (G s).Adj a b := by
  rw [mem_multiplexActiveLayers_iff, SimpleGraph.mem_edgeSet]

/-- Conditional probability mass of a finite multiplex `G` at latent positions `x : Fin n → Ω`. -/
def sampleMultiplexIntegrand {n : ℕ} (K : MultiplexKernel S Ω μ)
    (G : S → SimpleGraph (Fin n)) (x : Fin n → Ω) : ℝ :=
  ∏ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
    edgeFactor (K.sliceGraphon (multiplexActiveLayers G e)) x e

theorem sampleMultiplexIntegrand_def {n : ℕ} (K : MultiplexKernel S Ω μ)
    (G : S → SimpleGraph (Fin n)) (x : Fin n → Ω) :
    sampleMultiplexIntegrand K G x = ∏ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      edgeFactor (K.sliceGraphon (multiplexActiveLayers G e)) x e := by rfl

/-- `sampleMultiplexIntegrand K G` is measurable in the latent vertex tuple. -/
theorem measurable_sampleMultiplexIntegrand {n : ℕ} (K : MultiplexKernel S Ω μ)
    (G : S → SimpleGraph (Fin n)) : Measurable (sampleMultiplexIntegrand K G) :=
  Finset.measurable_prod _ fun e _ ↦ measurable_edgeFactor (K.sliceGraphon _) e

/-- `sampleMultiplexIntegrand K G` is pointwise nonnegative. -/
theorem sampleMultiplexIntegrand_nonneg {n : ℕ} (K : MultiplexKernel S Ω μ)
    (G : S → SimpleGraph (Fin n)) (x : Fin n → Ω) : 0 ≤ sampleMultiplexIntegrand K G x :=
  Finset.prod_nonneg fun e _ ↦ edgeFactor_nonneg (K.sliceGraphon _) x e

/-- `sampleMultiplexIntegrand K G` is pointwise bounded above by `1`. -/
theorem sampleMultiplexIntegrand_le_one {n : ℕ} (K : MultiplexKernel S Ω μ)
    (G : S → SimpleGraph (Fin n)) (x : Fin n → Ω) : sampleMultiplexIntegrand K G x ≤ 1 :=
  Finset.prod_le_one₀ (fun e _ ↦ edgeFactor_nonneg (K.sliceGraphon _) x e)
    fun e _ ↦ edgeFactor_le_one (K.sliceGraphon _) x e

/-- `sampleMultiplexIntegrand K G` is integrable under the product measure `μ^n`. -/
theorem integrable_sampleMultiplexIntegrand {n : ℕ} (K : MultiplexKernel S Ω μ)
    (G : S → SimpleGraph (Fin n)) :
    Integrable (sampleMultiplexIntegrand K G) (Measure.pi fun _ : Fin n ↦ μ) :=
  (integrable_const (1 : ℝ)).mono' (measurable_sampleMultiplexIntegrand K G).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sampleMultiplexIntegrand_nonneg K G x)]
      exact sampleMultiplexIntegrand_le_one K G x)

/-- Unconditional probability mass assigned to a finite multiplex `G` on `Fin n`. -/
def sampleMultiplexMass {n : ℕ} (K : MultiplexKernel S Ω μ) (G : S → SimpleGraph (Fin n)) : ℝ :=
  ∫ x : Fin n → Ω, sampleMultiplexIntegrand K G x ∂(Measure.pi fun _ : Fin n ↦ μ)

theorem sampleMultiplexMass_def {n : ℕ} (K : MultiplexKernel S Ω μ) (G : S → SimpleGraph (Fin n)) :
    sampleMultiplexMass K G =
      ∫ x : Fin n → Ω, sampleMultiplexIntegrand K G x ∂(Measure.pi fun _ : Fin n ↦ μ) := by rfl

/-- `sampleMultiplexMass K G` is nonnegative. -/
theorem sampleMultiplexMass_nonneg {n : ℕ} (K : MultiplexKernel S Ω μ)
    (G : S → SimpleGraph (Fin n)) : 0 ≤ sampleMultiplexMass K G :=
  integral_nonneg (sampleMultiplexIntegrand_nonneg K G)

/-- `sampleMultiplexMass K G` is at most `1`. -/
theorem sampleMultiplexMass_le_one {n : ℕ} (K : MultiplexKernel S Ω μ)
    (G : S → SimpleGraph (Fin n)) : sampleMultiplexMass K G ≤ 1 := by
  simpa [sampleMultiplexMass_def] using integral_mono (integrable_sampleMultiplexIntegrand K G)
    (integrable_const (1 : ℝ)) (sampleMultiplexIntegrand_le_one K G)

private def multiplexEdgeColorEquiv (n : ℕ) :
    (S → SimpleGraph (Fin n)) ≃ (∀ _ : (⊤ : SimpleGraph (Fin n)).edgeFinset, Finset S) where
  toFun G e := multiplexActiveLayers G e.1
  invFun f s := SimpleGraph.fromEdgeSet
    {e : Sym2 (Fin n) | ∃ he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, s ∈ f ⟨e, he⟩}
  left_inv G := by
    funext s; ext a b
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, mem_multiplexActiveLayers_mk_iff]
    exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ h, fun h ↦ ⟨⟨h.ne, h⟩, h.ne⟩⟩
  right_inv f := by
    funext ⟨e, he⟩; ext s; rw [mem_multiplexActiveLayers_iff]
    have hsub : {d : Sym2 (Fin n) | ∃ hd : d ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
        s ∈ f ⟨d, hd⟩} ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet :=
      fun _ ⟨hd, _⟩ ↦ SimpleGraph.mem_edgeFinset.1 hd
    rw [SimpleGraph.edgeSet_fromEdgeSet_of_subset hsub]
    exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨he, hs⟩⟩

private theorem sum_sampleMultiplexIntegrand_superset_finset {n : ℕ}
    [Fintype (S → SimpleGraph (Fin n))] (K : MultiplexKernel S Ω μ) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (c : Sym2 (Fin n) → {A : Finset S // A.Nonempty})
    [DecidablePred fun G : S → SimpleGraph (Fin n) ↦
      ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj a b]
    (x : Fin n → Ω) :
    (∑ G : S → SimpleGraph (Fin n) with
        ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj a b,
      sampleMultiplexIntegrand K G x) =
    ∏ e ∈ H.edgeFinset, edgeFactor (K.toMultigraphon (c e)) x e := by
  classical
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let allowed : E → Finset (Finset S) := fun e ↦
    if e.1 ∈ H.edgeFinset then Finset.univ.filter fun B ↦ (c e.1).1 ⊆ B else Finset.univ
  have hmem : ∀ G : S → SimpleGraph (Fin n),
      (∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj a b) ↔
        multiplexEdgeColorEquiv (S := S) n G ∈ Fintype.piFinset allowed := fun G ↦ by
    simp only [Fintype.mem_piFinset, allowed, multiplexEdgeColorEquiv, Equiv.coe_fn_mk]
    refine ⟨fun h ⟨e, _⟩ ↦ ?_, fun h a b hab ↦ ?_⟩
    · induction e using Sym2.ind with | _ a b =>
      split_ifs with hab
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun s hs ↦ ?_⟩
        rw [mem_multiplexActiveLayers_mk_iff]
        exact ((multiplexInter_adj _ _ _ _).1
          (h a b (by simpa [SimpleGraph.mem_edgeFinset] using hab))).2 s hs
      · exact Finset.mem_univ _
    · have hH : s(a, b) ∈ H.edgeFinset := by simp [hab]
      have hsub := h ⟨s(a, b), by simp [E, hab.ne]⟩
      rw [ite_eq_left_iff.2 fun hnot ↦ (hnot hH).elim, Finset.mem_filter] at hsub
      exact (multiplexInter_adj _ _ _ _).2
        ⟨hab.ne, fun s hs ↦ (mem_multiplexActiveLayers_mk_iff ..).1 (hsub.2 hs)⟩
  have hsum_eq : (∑ G : S → SimpleGraph (Fin n) with
        ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj a b,
        sampleMultiplexIntegrand K G x) =
      ∑ f ∈ Fintype.piFinset allowed, ∏ e : E, edgeFactor (K.sliceGraphon (f e)) x e.1 :=
    Finset.sum_nbij (multiplexEdgeColorEquiv (S := S) n)
      (fun G hG ↦ (hmem G).1 (Finset.mem_filter.1 hG).2)
      (fun _ _ _ _ h ↦ (multiplexEdgeColorEquiv n).injective h)
      (fun f hf ↦ ⟨(multiplexEdgeColorEquiv n).symm f,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem _).2 (by simpa using hf)⟩,
        (multiplexEdgeColorEquiv n).apply_symm_apply f⟩) fun G _ ↦ by
      rw [sampleMultiplexIntegrand_def]
      exact Finset.prod_subtype E (fun _ ↦ Iff.rfl)
        (fun e ↦ edgeFactor (K.sliceGraphon (multiplexActiveLayers G e)) x e)
  rw [hsum_eq, ← Finset.prod_univ_sum allowed fun e B ↦ edgeFactor (K.sliceGraphon B) x e.1]
  have heval : ∀ e : E, (∑ B ∈ allowed e, edgeFactor (K.sliceGraphon B) x e.1) =
      if e.1 ∈ H.edgeFinset then edgeFactor (K.toMultigraphon (c e.1)) x e.1 else 1 :=
    fun ⟨e, _⟩ ↦ by
      dsimp only [allowed]; split_ifs
      · induction e using Sym2.ind with | _ a b => simp [MultiplexKernel.toMultigraphon_apply]
      · induction e using Sym2.ind with | _ a b => simp
  simp_rw [heval]
  rw [← Finset.prod_subtype E (fun _ ↦ Iff.rfl)
    (fun e ↦ if e ∈ H.edgeFinset then edgeFactor (K.toMultigraphon (c e)) x e else 1),
    ← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext e; simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, E, and_iff_right_iff_imp]
  intro he; induction e using Sym2.ind with
  | _ a b => exact (SimpleGraph.mem_edgeSet (G := ⊤)).2 ((SimpleGraph.mem_edgeSet (G := H)).1 he).ne

private theorem sum_sampleMultiplexIntegrand_eq_one_finset {n : ℕ}
    [Fintype (S → SimpleGraph (Fin n))] (K : MultiplexKernel S Ω μ) (x : Fin n → Ω) :
    ∑ G : S → SimpleGraph (Fin n), sampleMultiplexIntegrand K G x = 1 := by
  classical
  by_cases hS : Nonempty S
  · obtain ⟨s₀⟩ := hS
    have h := sum_sampleMultiplexIntegrand_superset_finset K (⊥ : SimpleGraph (Fin n))
      (fun _ ↦ ⟨{s₀}, Finset.singleton_nonempty s₀⟩) x
    rw [Finset.filter_true_of_mem fun _ _ _ _ hab ↦ False.elim hab] at h
    exact h.trans (Finset.prod_eq_one fun e he ↦ by simp at he)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    let G0 : S → SimpleGraph (Fin n) := fun s ↦ isEmptyElim s
    have hunivG : (Finset.univ : Finset (S → SimpleGraph (Fin n))) = {G0} := by
      ext G; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext s; exact isEmptyElim s
    rw [hunivG, Finset.sum_singleton]; refine Finset.prod_eq_one fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b =>
      have huniv : (Finset.univ : Finset (Finset S)) = {multiplexActiveLayers G0 s(a, b)} := by
        ext B; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext s; exact isEmptyElim s
      have h1 := K.sum_eq_one (x a) (x b); rw [huniv, Finset.sum_singleton] at h1
      rw [edgeFactor_mk, K.sliceGraphon_apply]; exact h1

/-- The unconditional masses `sampleMultiplexMass K G` sum to `1` over all `n`-vertex
multiplexes. -/
theorem hasSum_sampleMultiplexMass {n : ℕ} (K : MultiplexKernel S Ω μ) :
    HasSum (fun G : S → SimpleGraph (Fin n) ↦ ENNReal.ofReal (sampleMultiplexMass K G)) 1 := by
  classical
  have hsum : ∑ G : S → SimpleGraph (Fin n), sampleMultiplexMass K G = 1 := by
    simp_rw [sampleMultiplexMass_def]
    rw [← integral_finsetSum _ fun G _ ↦ integrable_sampleMultiplexIntegrand K G]
    simp [sum_sampleMultiplexIntegrand_eq_one_finset K]
  have henn : ∑ G : S → SimpleGraph (Fin n), ENNReal.ofReal (sampleMultiplexMass K G) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun G _ ↦ sampleMultiplexMass_nonneg K G), hsum,
      ENNReal.ofReal_one]
  exact henn ▸ hasSum_fintype _

private def sampleMultiplexPMF (K : MultiplexKernel S Ω μ) (n : ℕ) :
    PMF (S → SimpleGraph (Fin n)) :=
  ⟨fun G ↦ ENNReal.ofReal (sampleMultiplexMass K G), hasSum_sampleMultiplexMass K⟩

/-- The **two-stage `K`-random multiplex law** $\mathbb{G}(n, K)$ on `S → SimpleGraph (Fin n)`. -/
def sampleMultiplex (K : MultiplexKernel S Ω μ) (n : ℕ) : Measure (S → SimpleGraph (Fin n)) :=
  (sampleMultiplexPMF K n).toMeasure

/-- `sampleMultiplex K n` is a probability measure on `S → SimpleGraph (Fin n)`. -/
instance sampleMultiplex_isProbabilityMeasure (K : MultiplexKernel S Ω μ) (n : ℕ) :
    IsProbabilityMeasure (sampleMultiplex K n) := by rw [sampleMultiplex]; infer_instance

@[simp]
theorem sampleMultiplex_singleton (K : MultiplexKernel S Ω μ) (n : ℕ)
    (G : S → SimpleGraph (Fin n)) :
    sampleMultiplex K n {G} = ENNReal.ofReal (sampleMultiplexMass K G) := by
  rw [sampleMultiplex, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton G)]; rfl

/-- Real-valued singleton probability mass `(sampleMultiplex K n).real {G}`. -/
theorem sampleMultiplex_real_singleton (K : MultiplexKernel S Ω μ) (n : ℕ)
    (G : S → SimpleGraph (Fin n)) :
    (sampleMultiplex K n).real {G} = sampleMultiplexMass K G := by
  rw [measureReal_def, sampleMultiplex_singleton,
    ENNReal.toReal_ofReal (sampleMultiplexMass_nonneg K G)]

/-- **Unbiasedness of injective edge-colored homomorphism densities** under `sampleMultiplex`. -/
theorem integral_multiplexInjHomDensity_sampleMultiplex (K : MultiplexKernel S Ω μ)
    {V : Type*} [Fintype V] (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty})
    {n : ℕ} (hVn : Fintype.card V ≤ n) :
    ∫ G, multiplexInjHomDensity H c G ∂sampleMultiplex K n =
      multiplexHomDensity H c K.toMultigraphon := by
  classical
  have hd : ((n.descFactorial (Fintype.card V)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hVn).ne'
  rw [integral_fintype Integrable.of_finite]
  have hcard_inj : ∀ G : S → SimpleGraph (Fin n),
      (Nat.card {φ : V → Fin n // Function.Injective φ ∧
          ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} : ℝ) =
      ∑ f : V ↪ Fin n, if ∀ a b, H.Adj a b →
        (multiplexInter G (c s(a, b)).1).Adj (f a) (f b) then (1 : ℝ) else 0 := fun G ↦ by
    let e : {φ : V → Fin n // Function.Injective φ ∧
        ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} ≃
        {f : V ↪ Fin n // ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (f a) (f b)} :=
      ⟨fun φ ↦ ⟨⟨φ.1, φ.2.1⟩, φ.2.2⟩, fun f ↦ ⟨f.1, f.1.injective, f.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  simp_rw [multiplexInjHomDensity_def, Fintype.card_fin, hcard_inj, smul_eq_mul,
    ← mul_div_assoc, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hterm : ∀ f : V ↪ Fin n, (∑ G : S → SimpleGraph (Fin n),
      if ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (f a) (f b) then
        (sampleMultiplex K n).real {G} else 0) =
      multiplexHomDensity H c K.toMultigraphon := fun f ↦ by
    rw [← Finset.sum_filter]
    simp_rw [sampleMultiplex_real_singleton, sampleMultiplexMass_def]
    rw [← integral_finsetSum _ fun G _ ↦ integrable_sampleMultiplexIntegrand K G]
    by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS
      let fallback : {A : Finset S // A.Nonempty} := ⟨{s₀}, Finset.singleton_nonempty s₀⟩
      let c' : Sym2 (Fin n) → {A : Finset S // A.Nonempty} := fun d ↦
        if h : ∃ e : Sym2 V, Sym2.map f e = d then c h.choose else fallback
      have hc' : ∀ a b : V, c' s(f a, f b) = c s(a, b) := fun a b ↦ by
        have hex : ∃ e : Sym2 V, Sym2.map f e = s(f a, f b) := ⟨s(a, b), rfl⟩
        have hch : hex.choose = s(a, b) := (Sym2.map.injective f.injective) hex.choose_spec
        dsimp only [c']; rw [dite_eq_left_of_eq_true (eq_true hex), hch]
      have hfilt : (Finset.univ.filter fun G : S → SimpleGraph (Fin n) ↦
          ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (f a) (f b)) =
        Finset.univ.filter fun G : S → SimpleGraph (Fin n) ↦
          ∀ u v, (H.map f).Adj u v → (multiplexInter G (c' s(u, v)).1).Adj u v := by
        ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.map_adj]
        exact ⟨fun h u v ⟨a, b, hab, hau, hbv⟩ ↦ by subst hau hbv; rw [hc']; exact h a b hab,
          fun h a b hab ↦ by have := h (f a) (f b) ⟨a, b, hab, rfl, rfl⟩; rwa [hc'] at this⟩
      rw [hfilt]
      simp_rw [sum_sampleMultiplexIntegrand_superset_finset K (H.map f) c']
      have hprod : ∀ x : Fin n → Ω,
          (∏ e ∈ (H.map f).edgeFinset, edgeFactor (K.toMultigraphon (c' e)) x e) =
          ∏ e ∈ H.edgeFinset, edgeFactor (K.toMultigraphon (c e)) (fun v ↦ x (f v)) e := fun x ↦ by
        rw [SimpleGraph.edgeFinset_map, Finset.prod_map]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ a b =>
          change edgeFactor (K.toMultigraphon (c' s(f a, f b))) x s(f a, f b) = _
          rw [hc', edgeFactor_mk, edgeFactor_mk]
      simp_rw [hprod]
      have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) f
      have hint := integral_map hmp.measurable.aemeasurable
        (f := fun y : V → Ω ↦ ∏ e ∈ H.edgeFinset, edgeFactor (K.toMultigraphon (c e)) y e)
        (by rw [hmp.map_eq]; exact (measurable_prod_edgeFactor H.edgeFinset fun e ↦
              K.toMultigraphon (c e)).aestronglyMeasurable)
      rw [hmp.map_eq] at hint; rw [hint.symm, multiplexHomDensity_def]
    · have hH : H = ⊥ := by
        ext a b; simp only [SimpleGraph.bot_adj, iff_false]
        intro _; obtain ⟨s, _⟩ := (c s(a, b)).2; exact hS ⟨s⟩
      have hfilt : (Finset.univ.filter fun G : S → SimpleGraph (Fin n) ↦
          ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (f a) (f b)) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ _ _ hab ↦ False.elim (by rwa [hH] at hab)
      rw [hfilt, hH, multiplexHomDensity_bot]
      simp_rw [sum_sampleMultiplexIntegrand_eq_one_finset]
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun f _ ↦ hterm f, Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hd

private theorem sampleMultiplexMass_eq_mobius_sum [DecidableEq S] {n : ℕ}
    (K : MultiplexKernel S Ω μ) (G : S → SimpleGraph (Fin n)) (s₀ : S) :
    let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
    let B : Sym2 (Fin n) → Finset S := multiplexActiveLayers G
    sampleMultiplexMass K G =
      ∑ φ ∈ Fintype.piFinset (fun e : E ↦ (Finset.univ \ B e.1).powerset),
        (∏ e : E, (-1 : ℝ) ^ (φ e).card) *
          multiplexHomDensity
            (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ he : e ∈ E, (B e ∪ φ ⟨e, he⟩).Nonempty})
            (fun e ↦ if h : ∃ he : e ∈ E, (B e ∪ φ ⟨e, he⟩).Nonempty then
              ⟨B e ∪ φ ⟨e, h.choose⟩, h.choose_spec⟩ else ⟨{s₀}, Finset.singleton_nonempty s₀⟩)
            K.toMultigraphon := by
  classical
  intro E B
  let subGraph : (∀ _ : E, Finset S) → SimpleGraph (Fin n) := fun φ ↦
    SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ he : e ∈ E, (B e ∪ φ ⟨e, he⟩).Nonempty}
  let cφ : (∀ _ : E, Finset S) → Sym2 (Fin n) → {A : Finset S // A.Nonempty} := fun φ e ↦
    if h : ∃ he : e ∈ E, (B e ∪ φ ⟨e, he⟩).Nonempty then
      ⟨B e ∪ φ ⟨e, h.choose⟩, h.choose_spec⟩ else ⟨{s₀}, Finset.singleton_nonempty s₀⟩
  have hsubGraph_edge : ∀ φ : (∀ _ : E, Finset S),
      (subGraph φ).edgeFinset = E.filter fun e ↦
        if he : e ∈ E then (B e ∪ φ ⟨e, he⟩).Nonempty else False := fun φ ↦ by
    have hsub : {e : Sym2 (Fin n) | ∃ he : e ∈ E, (B e ∪ φ ⟨e, he⟩).Nonempty} ⊆
        (⊤ : SimpleGraph (Fin n)).edgeSet := fun _ ⟨he, _⟩ ↦ SimpleGraph.mem_edgeFinset.1 he
    ext e; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet_of_subset hsub]
    simp only [Set.mem_ofPred_eq, Finset.mem_filter]
    exact ⟨fun ⟨he, hne⟩ ↦ ⟨he, by simp [he, hne]⟩, fun ⟨he, hne⟩ ↦ ⟨he, by simpa [he] using hne⟩⟩
  have hpt : ∀ x : Fin n → Ω, sampleMultiplexIntegrand K G x =
      ∑ φ ∈ Fintype.piFinset (fun e : E ↦ (Finset.univ \ B e.1).powerset),
        (∏ e : E, (-1 : ℝ) ^ (φ e).card) *
          ∏ e ∈ (subGraph φ).edgeFinset, edgeFactor (K.toMultigraphon (cφ φ e)) x e := fun x ↦ by
    have hfactor : ∀ e : E, edgeFactor (K.sliceGraphon (B e.1)) x e.1 =
        ∑ A ∈ (Finset.univ \ B e.1).powerset, (-1 : ℝ) ^ A.card *
          (if h : (B e.1 ∪ A).Nonempty then
            edgeFactor (K.toMultigraphon ⟨B e.1 ∪ A, h⟩) x e.1 else 1) := fun ⟨e, _⟩ ↦ by
      induction e using Sym2.ind with | _ a b =>
        rw [edgeFactor_mk, K.sliceGraphon_apply,
          ← multigraphonInclusionExclusion_toMultigraphon K (B s(a, b)),
          multigraphonInclusionExclusion_def]
        refine Finset.sum_congr rfl fun A _ ↦ ?_; split_ifs <;> simp
    have hinit : sampleMultiplexIntegrand K G x =
        ∏ e : E, edgeFactor (K.sliceGraphon (B e.1)) x e.1 := by
      rw [sampleMultiplexIntegrand_def]
      exact Finset.prod_subtype E (fun _ ↦ Iff.rfl)
        (fun e ↦ edgeFactor (K.sliceGraphon (B e)) x e)
    rw [hinit]; simp_rw [hfactor]
    rw [Finset.prod_univ_sum (fun e : E ↦ (Finset.univ \ B e.1).powerset)
      (fun (e : E) (A : Finset S) ↦ (-1 : ℝ) ^ A.card *
        if h : (B e.1 ∪ A).Nonempty then
          edgeFactor (K.toMultigraphon ⟨B e.1 ∪ A, h⟩) x e.1 else 1)]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.prod_mul_distrib]; congr 1
    let gE : Sym2 (Fin n) → ℝ := fun e ↦
      if he : e ∈ E then
        if h : (B e ∪ φ ⟨e, he⟩).Nonempty then
          edgeFactor (K.toMultigraphon ⟨B e ∪ φ ⟨e, he⟩, h⟩) x e else 1
      else 1
    have hstep : (∏ e : E, if h : (B e.1 ∪ φ e).Nonempty then
          edgeFactor (K.toMultigraphon ⟨B e.1 ∪ φ e, h⟩) x e.1 else 1) = ∏ e ∈ E, gE e := by
      rw [Finset.prod_subtype E (fun _ ↦ Iff.rfl) gE]
      exact Finset.prod_congr rfl fun ⟨e, he⟩ _ ↦ by simp [gE, he]
    rw [hstep, hsubGraph_edge φ, ← Finset.prod_filter_mul_prod_filter_not E
      (fun e ↦ if he : e ∈ E then (B e ∪ φ ⟨e, he⟩).Nonempty else False)]
    have hrest : (∏ e ∈ E.filter (fun e ↦ ¬ if he : e ∈ E then (B e ∪ φ ⟨e, he⟩).Nonempty
        else False), gE e) = 1 :=
      Finset.prod_eq_one fun e he ↦ by
        obtain ⟨heE, hnot⟩ := Finset.mem_filter.1 he
        have hnot' : ¬ (B e ∪ φ ⟨e, heE⟩).Nonempty := fun hne ↦ hnot (by simp [heE, hne])
        dsimp only [gE]
        rw [dite_eq_left_of_eq_true (eq_true heE), dite_eq_right_of_eq_false (eq_false hnot')]
    rw [hrest, mul_one]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    obtain ⟨heE, hne⟩ := Finset.mem_filter.1 he
    have hne' : (B e ∪ φ ⟨e, heE⟩).Nonempty := by simpa [heE] using hne
    have hex : ∃ hE : e ∈ E, (B e ∪ φ ⟨e, hE⟩).Nonempty := ⟨heE, hne'⟩
    have hcφ : cφ φ e = ⟨B e ∪ φ ⟨e, heE⟩, hne'⟩ := dite_eq_left_of_eq_true (eq_true hex)
    have hgE : gE e = edgeFactor (K.toMultigraphon ⟨B e ∪ φ ⟨e, heE⟩, hne'⟩) x e := by
      dsimp only [gE]
      rw [dite_eq_left_of_eq_true (eq_true heE), dite_eq_left_of_eq_true (eq_true hne')]
    rw [hgE, hcφ]
  rw [sampleMultiplexMass_def]; simp_rw [hpt]
  rw [integral_finsetSum _ fun φ _ ↦ (integrable_prod_edgeFactor _ _).const_mul _]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [integral_const_mul]; congr 1
  rw [multiplexHomDensity_def (subGraph φ) (cφ φ) K.toMultigraphon]
  congr 1; funext x; exact Finset.prod_congr (by ext e; simp) fun _ _ ↦ rfl

/-- **Edgewise Boolean Möbius expansion**: two `MultiplexKernel`s with identical `n`-vertex
edge-colored homomorphism densities induce the exact same `n`-vertex random multiplex law. -/
theorem sampleMultiplex_eq_of_forall_multiplexHomDensity_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (K₁ : MultiplexKernel S Ω₁ μ₁) (K₂ : MultiplexKernel S Ω₂ μ₂) (n : ℕ)
    (h : ∀ (H : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → {A : Finset S // A.Nonempty}),
      multiplexHomDensity H c K₁.toMultigraphon = multiplexHomDensity H c K₂.toMultigraphon) :
    sampleMultiplex K₁ n = sampleMultiplex K₂ n := by
  classical
  by_cases hS : Nonempty S
  · obtain ⟨s₀⟩ := hS
    refine Measure.ext_of_singleton fun G ↦ ?_
    rw [sampleMultiplex_singleton, sampleMultiplex_singleton,
      sampleMultiplexMass_eq_mobius_sum K₁ G s₀, sampleMultiplexMass_eq_mobius_sum K₂ G s₀]
    congr 1; exact Finset.sum_congr rfl fun φ _ ↦ by rw [h]
  · have : IsEmpty S := not_nonempty_iff.mp hS
    have : Unique (S → SimpleGraph (Fin n)) := inferInstance
    refine Measure.ext_of_singleton fun G ↦ ?_
    have huniv : ({G} : Set (S → SimpleGraph (Fin n))) = Set.univ := by
      ext G'; simp [Subsingleton.elim G' G]
    rw [huniv, measure_univ, measure_univ]

end SamplingDef

/-! ### 2. Padded exposure and Bernoulli rounding concentration -/

section ExposureRounding

variable {S : Type*} [Fintype S]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def subsetEquivFin : Finset S ≃ Fin (Fintype.card (Finset S)) := Fintype.equivFin (Finset S)

private def cumProb (K : MultiplexKernel S Ω μ) (x y : Ω)
    (k : Fin (Fintype.card (Finset S))) : ℝ :=
  ∑ j : Fin (Fintype.card (Finset S)) with j < k, K x y ((subsetEquivFin (S := S)).symm j)

private theorem cumProb_le_of_lt (K : MultiplexKernel S Ω μ) (x y : Ω)
    {a b : Fin (Fintype.card (Finset S))} (hab : a < b) :
    cumProb K x y a + K x y ((subsetEquivFin (S := S)).symm a) ≤ cumProb K x y b := by
  have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hja <;> [exact hab; exact hja.trans hab]
  calc cumProb K x y a + K x y ((subsetEquivFin (S := S)).symm a)
      = ∑ j ∈ insert a (Finset.univ.filter (· < a)), K x y ((subsetEquivFin (S := S)).symm j) := by
        rw [Finset.sum_insert (by simp), add_comm]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ K.nonneg x y _

private theorem cumProb_add_le_one (K : MultiplexKernel S Ω μ) (x y : Ω)
    (k : Fin (Fintype.card (Finset S))) :
    cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k) ≤ 1 := by
  calc cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k)
      = ∑ j ∈ insert k (Finset.univ.filter (· < k)), K x y ((subsetEquivFin (S := S)).symm j) := by
        rw [Finset.sum_insert (by simp), add_comm]; rfl
    _ ≤ ∑ j : Fin (Fintype.card (Finset S)), K x y ((subsetEquivFin (S := S)).symm j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ K.nonneg x y _
    _ = ∑ B : Finset S, K x y B := Fintype.sum_equiv (subsetEquivFin (S := S)).symm _ _ fun _ ↦ rfl
    _ = 1 := K.sum_eq_one x y

private def coinSubset (K : MultiplexKernel S Ω μ) (x y : Ω) (t : ℝ) : Finset S := by
  classical
  exact if h : ∃ k : Fin (Fintype.card (Finset S)),
      cumProb K x y k < t ∧ t ≤ cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k)
    then (subsetEquivFin (S := S)).symm h.choose else ∅

private theorem cumProb_interval_disjoint (K : MultiplexKernel S Ω μ) (x y : Ω)
    {k₁ k₂ : Fin (Fintype.card (Finset S))} (hne : k₁ ≠ k₂) :
    Disjoint (Set.Ioc (cumProb K x y k₁)
        (cumProb K x y k₁ + K x y ((subsetEquivFin (S := S)).symm k₁)))
      (Set.Ioc (cumProb K x y k₂)
        (cumProb K x y k₂ + K x y ((subsetEquivFin (S := S)).symm k₂))) := by
  rw [Set.disjoint_left]; intro t ht1 ht2
  rcases hne.lt_or_gt with h | h <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2, cumProb_le_of_lt K x y h]

private theorem exists_cumProb_mem_Ioc (K : MultiplexKernel S Ω μ) (x y : Ω)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ k : Fin (Fintype.card (Finset S)),
      cumProb K x y k < t ∧ t ≤ cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k) := by
  let M := Fintype.card (Finset S)
  have hMpos : 0 < M := Fintype.card_pos_iff.mpr ⟨∅⟩
  let S_lt : Finset (Fin M) := Finset.univ.filter fun k ↦ cumProb K x y k < t
  have h0mem : (⟨0, hMpos⟩ : Fin M) ∈ S_lt := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hempty : (Finset.univ.filter fun j : Fin M ↦ j < ⟨0, hMpos⟩) = ∅ := by ext j; simp
    dsimp only [cumProb]; rw [hempty, Finset.sum_empty]; exact ht.1
  obtain ⟨k, hk_mem, hk_max⟩ := S_lt.exists_max_image id ⟨⟨0, hMpos⟩, h0mem⟩
  refine ⟨k, (Finset.mem_filter.1 hk_mem).2, ?_⟩
  by_cases hlast : k.1 + 1 < M
  · let k' : Fin M := ⟨k.1 + 1, hlast⟩
    have hk'_not : ¬ cumProb K x y k' < t := fun h ↦
      Nat.not_succ_le_self k.1 (hk_max k' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    have hflt : (Finset.univ.filter (· < k')) = insert k (Finset.univ.filter (· < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff, k']; omega
    have hsucc : cumProb K x y k' = cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k) := by
      dsimp only [cumProb]; rw [hflt, Finset.sum_insert (by simp), add_comm]
    linarith
  · have hflt : insert k (Finset.univ.filter (· < k)) = Finset.univ := by
      ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true, Fin.lt_def, Fin.ext_iff]; omega
    have htot : cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k) = 1 := by
      calc cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k)
          = ∑ j ∈ insert k (Finset.univ.filter (· < k)),
              K x y ((subsetEquivFin (S := S)).symm j) := by
            rw [Finset.sum_insert (by simp), add_comm]; rfl
        _ = ∑ j : Fin M, K x y ((subsetEquivFin (S := S)).symm j) := by rw [hflt]
        _ = ∑ B : Finset S, K x y B :=
            Fintype.sum_equiv (subsetEquivFin (S := S)).symm _ _ fun _ ↦ rfl
        _ = 1 := K.sum_eq_one x y
    linarith [ht.2]

private theorem coinSubset_eq_iff_of_exists (K : MultiplexKernel S Ω μ) (x y : Ω) {t : ℝ}
    (hex : ∃ k : Fin (Fintype.card (Finset S)),
      cumProb K x y k < t ∧ t ≤ cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k))
    (B : Finset S) :
    coinSubset K x y t = B ↔ cumProb K x y (subsetEquivFin (S := S) B) < t ∧
      t ≤ cumProb K x y (subsetEquivFin (S := S) B) + K x y B := by
  classical
  have hval : coinSubset K x y t = (subsetEquivFin (S := S)).symm hex.choose := by
    dsimp only [coinSubset]; exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hval]; refine ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩
  · have hk : hex.choose = subsetEquivFin (S := S) B := by
      simpa using congrArg (subsetEquivFin (S := S)) heq
    have hspec := hex.choose_spec; rw [hk, Equiv.symm_apply_apply] at hspec; exact hspec
  · by_contra hne
    have hkne : hex.choose ≠ subsetEquivFin (S := S) B := fun h ↦
      hne (by rw [h, Equiv.symm_apply_apply])
    exact Set.disjoint_left.1 (cumProb_interval_disjoint K x y hkne) hex.choose_spec
      (by simpa [Set.mem_Ioc] using hmem)

private theorem coinSubset_symm (K : MultiplexKernel S Ω μ) (x y : Ω) (t : ℝ) :
    coinSubset K x y t = coinSubset K y x t := by
  classical
  have hiff : ∀ k : Fin (Fintype.card (Finset S)),
      (cumProb K x y k < t ∧ t ≤ cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k)) ↔
      (cumProb K y x k < t ∧ t ≤ cumProb K y x k + K y x ((subsetEquivFin (S := S)).symm k)) :=
    fun k ↦ by rw [show cumProb K x y k = cumProb K y x k from
      Finset.sum_congr rfl fun _ _ ↦ K.symm x y _, K.symm x y]
  by_cases hex : ∃ k, cumProb K x y k < t ∧
      t ≤ cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k)
  · have hey : ∃ k, cumProb K y x k < t ∧
        t ≤ cumProb K y x k + K y x ((subsetEquivFin (S := S)).symm k) := by
      simpa only [← hiff] using hex
    have h1 : coinSubset K x y t = (subsetEquivFin (S := S)).symm hex.choose := by
      dsimp only [coinSubset]; exact dite_eq_left_of_eq_true (eq_true hex)
    have h2 : coinSubset K y x t = (subsetEquivFin (S := S)).symm hey.choose := by
      dsimp only [coinSubset]; exact dite_eq_left_of_eq_true (eq_true hey)
    rw [h1, h2]; congr 1; by_contra hne
    exact Set.disjoint_left.1 (cumProb_interval_disjoint K x y hne) hex.choose_spec
      ((hiff hey.choose).2 hey.choose_spec)
  · have hey : ¬ ∃ k, cumProb K y x k < t ∧
        t ≤ cumProb K y x k + K y x ((subsetEquivFin (S := S)).symm k) := by
      simpa only [← hiff] using hex
    dsimp only [coinSubset]
    rw [dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hey)]

private theorem uniformMeasure_coinSubset_eq (K : MultiplexKernel S Ω μ) (x y : Ω) (B : Finset S) :
    TauCeti.Probability.uniformMeasure 0 1 {t : ℝ | coinSubset K x y t = B} =
      ENNReal.ofReal (K x y B) := by
  have hae : ({t : ℝ | coinSubset K x y t = B} : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      Set.Ioc (cumProb K x y (subsetEquivFin (S := S) B))
        (cumProb K x y (subsetEquivFin (S := S) B) + K x y B) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with t ht
    exact coinSubset_eq_iff_of_exists K x y (exists_cumProb_mem_Ioc K x y ht) B
  have hsub : Set.Ioc (cumProb K x y (subsetEquivFin (S := S) B))
      (cumProb K x y (subsetEquivFin (S := S) B) + K x y B) ⊆ Set.Ioc (0 : ℝ) 1 :=
    Set.Ioc_subset_Ioc (Finset.sum_nonneg fun _ _ ↦ K.nonneg x y _)
      (by simpa using cumProb_add_le_one K x y (subsetEquivFin (S := S) B))
  rw [measure_congr hae, TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_left.2 hsub,
    Real.volume_Ioc, add_sub_cancel_left]; simp

private theorem measurable_coinSubset (K : MultiplexKernel S Ω μ) :
    Measurable fun p : (Ω × Ω) × ℝ ↦ coinSubset K p.1.1 p.1.2 p.2 := by
  classical
  refine measurable_to_countable' fun B ↦ ?_
  have hmc : ∀ k, Measurable fun p : Ω × Ω ↦ cumProb K p.1 p.2 k := fun k ↦
    Finset.measurable_sum _ fun _ _ ↦ K.measurable_uncurry _
  have hset_k : ∀ k : Fin (Fintype.card (Finset S)),
      MeasurableSet {p : (Ω × Ω) × ℝ | cumProb K p.1.1 p.1.2 k < p.2 ∧
        p.2 ≤ cumProb K p.1.1 p.1.2 k + K p.1.1 p.1.2 ((subsetEquivFin (S := S)).symm k)} :=
    fun k ↦ (measurableSet_lt ((hmc k).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (((hmc k).comp measurable_fst).add
        ((K.measurable_uncurry _).comp measurable_fst)))
  have hpre : (fun p : (Ω × Ω) × ℝ ↦ coinSubset K p.1.1 p.1.2 p.2) ⁻¹' {B} =
      {p : (Ω × Ω) × ℝ | cumProb K p.1.1 p.1.2 (subsetEquivFin (S := S) B) < p.2 ∧
        p.2 ≤ cumProb K p.1.1 p.1.2 (subsetEquivFin (S := S) B) + K p.1.1 p.1.2 B} ∪
      (if B = ∅ then (⋃ k, {p : (Ω × Ω) × ℝ | cumProb K p.1.1 p.1.2 k < p.2 ∧
        p.2 ≤ cumProb K p.1.1 p.1.2 k + K p.1.1 p.1.2 ((subsetEquivFin (S := S)).symm k)})ᶜ
      else ∅) := by
    ext ⟨⟨x, y⟩, t⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hex : ∃ k, cumProb K x y k < t ∧
        t ≤ cumProb K x y k + K x y ((subsetEquivFin (S := S)).symm k)
    · have hnc : (⟨x, y⟩, t) ∉ (if B = ∅ then (⋃ k, {p : (Ω × Ω) × ℝ |
          cumProb K p.1.1 p.1.2 k < p.2 ∧
            p.2 ≤ cumProb K p.1.1 p.1.2 k + K p.1.1 p.1.2 ((subsetEquivFin (S := S)).symm k)})ᶜ
        else ∅) := by
        split_ifs
        · simpa [Set.mem_compl_iff, Set.mem_iUnion] using hex
        · exact Set.notMem_empty _
      rw [or_iff_left hnc]; exact coinSubset_eq_iff_of_exists K x y hex B
    · have hval : coinSubset K x y t = ∅ := by
        dsimp only [coinSubset]; exact dite_eq_right_of_eq_false (eq_false hex)
      have hnm : ¬ (cumProb K x y (subsetEquivFin (S := S) B) < t ∧
          t ≤ cumProb K x y (subsetEquivFin (S := S) B) + K x y B) := fun h ↦
        hex ⟨subsetEquivFin (S := S) B, by simpa using h⟩
      rw [hval, or_iff_right hnm]; split_ifs with hB
      · subst hB; simpa [Set.mem_compl_iff, Set.mem_iUnion] using hex
      · simp [Ne.symm hB]
  rw [hpre]; refine (by simpa using hset_k (subsetEquivFin (S := S) B) : MeasurableSet _).union ?_
  split_ifs <;> [exact (MeasurableSet.iUnion hset_k).compl; exact MeasurableSet.empty]

/-- The **exposed sampled multiplex** read off an `n`-vertex padded exposure
`x : Fin n → Ω × (Fin n → ℝ)`, using the designated uniform coin `(x (max i j)).2 (min i j)` for
each unordered pair `{i, j}`. -/
def exposedMultiplex {n : ℕ} (K : MultiplexKernel S Ω μ)
    (x : Fin n → Ω × (Fin n → ℝ)) (s : S) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ s ∈ coinSubset K (x i).1 (x j).1 ((x (max i j)).2 (min i j))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [max_comm, min_comm, coinSubset_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem exposedMultiplex_inter_adj {n : ℕ} (K : MultiplexKernel S Ω μ)
    (x : Fin n → Ω × (Fin n → ℝ)) (A : {A : Finset S // A.Nonempty}) (i j : Fin n) :
    (multiplexInter (exposedMultiplex K x) A.1).Adj i j ↔
      i ≠ j ∧ A.1 ⊆ coinSubset K (x i).1 (x j).1 ((x (max i j)).2 (min i j)) := by
  simp only [multiplexInter_adj, exposedMultiplex, Finset.subset_iff]
  exact ⟨fun ⟨hij, hall⟩ ↦ ⟨hij, fun s hs ↦ (hall s hs).2⟩,
    fun ⟨hij, hsub⟩ ↦ ⟨hij, fun s hs ↦ ⟨hij, hsub hs⟩⟩⟩

/-- `exposedMultiplex K` depends measurably on the padded exposure coordinates. -/
theorem measurable_exposedMultiplex {n : ℕ} (K : MultiplexKernel S Ω μ) :
    Measurable (exposedMultiplex (n := n) K) := by
  refine measurable_pi_iff.2 fun s ↦ SimpleGraph.measurable_iff_adj.2 fun i j ↦ ?_
  refine measurableSet_setOfPred.mp ?_
  by_cases hij : i = j
  · simp [exposedMultiplex, hij]
  · have hcs : Measurable fun x : Fin n → Ω × (Fin n → ℝ) ↦
        coinSubset K (x i).1 (x j).1 ((x (max i j)).2 (min i j)) :=
      (measurable_coinSubset K).comp
        ((((measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_fst.comp (measurable_pi_apply j)))).prodMk
          ((measurable_pi_apply (min i j)).comp (measurable_snd.comp (measurable_pi_apply _))))
    simpa [exposedMultiplex, hij] using hcs (MeasurableSet.of_discrete : MeasurableSet {B | s ∈ B})

/-- Pushing the product exposure measure `exposureMeasure μ n` through `exposedMultiplex K`
yields the two-stage `K`-random multiplex law `sampleMultiplex K n`. -/
theorem map_exposedMultiplex {n : ℕ} (K : MultiplexKernel S Ω μ) :
    (exposureMeasure μ n).map (exposedMultiplex K) = sampleMultiplex K n := by
  classical
  refine Measure.ext_of_singleton fun G ↦ ?_
  set ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  have hmp := measurePreserving_arrowProdEquivProdArrow Ω (Fin n → ℝ) (Fin n)
    (fun _ ↦ μ) (fun _ ↦ ν)
  have hfiber : MeasurableSet (exposedMultiplex (n := n) K ⁻¹' {G}) :=
    measurable_exposedMultiplex K (measurableSet_singleton G)
  rw [Measure.map_apply (measurable_exposedMultiplex K) (measurableSet_singleton G),
    exposureMeasure_def, ← hmp.symm.measure_preimage_equiv,
    Measure.prod_apply (hfiber.preimage (by fun_prop)), sampleMultiplex_singleton]
  have hslice : ∀ y : Fin n → Ω,
      Prod.mk y ⁻¹' ((MeasurableEquiv.arrowProdEquivProdArrow Ω (Fin n → ℝ) (Fin n)).symm ⁻¹'
        (exposedMultiplex K ⁻¹' {G})) =
      Set.univ.pi fun r ↦ Set.univ.pi fun c ↦
        if c < r then {t : ℝ | coinSubset K (y r) (y c) t = multiplexActiveLayers G s(r, c)}
        else Set.univ := fun y ↦ by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
    change exposedMultiplex K (fun i ↦ (y i, u i)) = G ↔ _
    refine ⟨fun h r c ↦ ?_, fun h ↦ ?_⟩
    · subst h; split_ifs with hcr
      · ext s; simp [mem_multiplexActiveLayers_mk_iff, exposedMultiplex, hcr.ne',
          max_eq_left hcr.le, min_eq_right hcr.le]
      · trivial
    · funext s; ext a b; simp only [exposedMultiplex]
      rcases lt_trichotomy a b with hab | rfl | hab
      · have hba := h b a; simp only [hab, ite_true, Set.mem_ofPred_eq] at hba
        rw [max_eq_right hab.le, min_eq_left hab.le, coinSubset_symm, hba,
          mem_multiplexActiveLayers_mk_iff, (G s).adj_comm]; simp [hab.ne]
      · simp
      · have hab' := h a b; simp only [hab, ite_true, Set.mem_ofPred_eq] at hab'
        rw [max_eq_left hab.le, min_eq_right hab.le, hab', mem_multiplexActiveLayers_mk_iff]
        simp [hab.ne']
  have hbox : ∀ y : Fin n → Ω, (Measure.pi fun _ : Fin n ↦ ν)
        (Set.univ.pi fun r ↦ Set.univ.pi fun c ↦
          if c < r then {t : ℝ | coinSubset K (y r) (y c) t = multiplexActiveLayers G s(r, c)}
          else Set.univ) = ENNReal.ofReal (sampleMultiplexIntegrand K G y) := fun y ↦ by
    simp_rw [Measure.pi_pi, ν, Measure.pi_pi]
    have hterm : ∀ r c : Fin n, TauCeti.Probability.uniformMeasure 0 1
          (if c < r then {t : ℝ | coinSubset K (y r) (y c) t = multiplexActiveLayers G s(r, c)}
           else Set.univ) = if c < r then
          ENNReal.ofReal (edgeFactor (K.sliceGraphon (multiplexActiveLayers G s(r, c))) y s(r, c))
        else 1 := fun r c ↦ by
      split_ifs with hcr
      · rw [uniformMeasure_coinSubset_eq, edgeFactor_mk, K.sliceGraphon_apply]
      · exact measure_univ
    simp_rw [hterm, sampleMultiplexIntegrand_def]
    rw [ENNReal.ofReal_prod_of_nonneg fun e _ ↦ edgeFactor_nonneg (K.sliceGraphon _) y e,
      ← Finset.prod_product' (s := Finset.univ) (t := Finset.univ)
        (f := fun r c ↦ if c < r then
          ENNReal.ofReal (edgeFactor (K.sliceGraphon (multiplexActiveLayers G s(r, c))) y s(r, c))
        else 1), ← Finset.prod_filter]
    refine Finset.prod_nbij (fun p ↦ s(p.1, p.2))
      (fun p hp ↦ by simpa using (Finset.mem_filter.mp hp).2.ne')
      (fun p hp q hq hpq ↦ by
        rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact absurd ((Finset.mem_filter.mp hp).2.trans
            (h2 ▸ h1 ▸ (Finset.mem_filter.mp hq).2)) (lt_irrefl _))
      (fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
          rcases (by simpa using he : a ≠ b).lt_or_gt with h | h
          · exact ⟨(b, a), by simp [h], Sym2.eq_swap⟩
          · exact ⟨(a, b), by simp [h], rfl⟩) (fun _ _ ↦ rfl)
  simp_rw [hslice, hbox]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sampleMultiplexIntegrand K G)
      (ae_of_all _ (sampleMultiplexIntegrand_nonneg K G)), sampleMultiplexMass_def]

/-! #### Bernoulli rounding of a single layer `A` under `exposedMultiplex` -/

private abbrev mgCoinLaw (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi fun _ : Fin n × Fin n ↦ TauCeti.Probability.uniformMeasure 0 1

private abbrev mgRowLaw (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1

private abbrev mgCoinSample {n : ℕ} (K : MultiplexKernel S Ω μ) (y : Fin n → Ω)
    (u : Fin n × Fin n → ℝ) : S → SimpleGraph (Fin n) :=
  exposedMultiplex K fun i ↦ (y i, fun j ↦ u (i, j))

private def mgRectCount {n : ℕ} (A : {A : Finset S // A.Nonempty}) (T₁ T₂ : Finset (Fin n))
    (G : S → SimpleGraph (Fin n)) : ℝ := by
  classical exact ∑ i ∈ T₁, ∑ j ∈ T₂, if (multiplexInter G A.1).Adj i j then (1 : ℝ) else 0

private def mgRectWeight {n : ℕ} (K : MultiplexKernel S Ω μ) (A : {A : Finset S // A.Nonempty})
    (T₁ T₂ : Finset (Fin n)) (y : Fin n → Ω) : ℝ :=
  ∑ i ∈ T₁, ∑ j ∈ T₂, if i = j then 0 else K.toMultigraphon A (y i) (y j)

private theorem measurable_mgRectWeight {n : ℕ} (K : MultiplexKernel S Ω μ)
    (A : {A : Finset S // A.Nonempty}) (T₁ T₂ : Finset (Fin n)) :
    Measurable (mgRectWeight K A T₁ T₂) :=
  Finset.measurable_sum T₁ fun i _ ↦ Finset.measurable_sum T₂ fun j _ ↦ by
    split_ifs <;> [exact measurable_const;
      exact (K.toMultigraphon A).measurable.comp (f := fun y : Fin n → Ω ↦ (y i, y j))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]

private theorem integral_mgRectCount {n : ℕ} (K : MultiplexKernel S Ω μ)
    (A : {A : Finset S // A.Nonempty}) (y : Fin n → Ω) (T₁ T₂ : Finset (Fin n)) :
    ∫ u, mgRectCount A T₁ T₂ (mgCoinSample K y u) ∂mgCoinLaw n = mgRectWeight K A T₁ T₂ y := by
  classical
  have hmeas_cs : Measurable (mgCoinSample K y) :=
    (measurable_exposedMultiplex K).comp (measurable_pi_iff.2 fun i ↦
      measurable_const.prodMk (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (i, j)))
  have hmeas_adj : ∀ i j : Fin n, MeasurableSet
      {u : Fin n × Fin n → ℝ | (multiplexInter (mgCoinSample K y u) A.1).Adj i j} := fun i j ↦
    hmeas_cs (MeasurableSet.of_discrete : MeasurableSet {G : S → SimpleGraph (Fin n) |
      (multiplexInter G A.1).Adj i j})
  have hite : ∀ i j : Fin n, (fun u ↦ if (multiplexInter (mgCoinSample K y u) A.1).Adj i j
      then (1 : ℝ) else 0) =
      {u | (multiplexInter (mgCoinSample K y u) A.1).Adj i j}.indicator 1 := fun i j ↦ by
    ext u; simp [Set.indicator_apply]
  have hint : ∀ i j : Fin n, Integrable
      (fun u ↦ if (multiplexInter (mgCoinSample K y u) A.1).Adj i j then (1 : ℝ) else 0)
      (mgCoinLaw n) := fun i j ↦ by
    rw [hite]; exact (integrable_const (1 : ℝ)).indicator (hmeas_adj i j)
  have hterm : ∀ i j : Fin n,
      ∫ u, (if (multiplexInter (mgCoinSample K y u) A.1).Adj i j then (1 : ℝ) else 0)
        ∂mgCoinLaw n = if i = j then 0 else K.toMultigraphon A (y i) (y j) := fun i j ↦ by
    rw [hite, integral_indicator_one (hmeas_adj i j)]
    split_ifs with hij
    · subst hij; simp
    · have hset : {u : Fin n × Fin n → ℝ | (multiplexInter (mgCoinSample K y u) A.1).Adj i j} =
          Function.eval (max i j, min i j) ⁻¹'
            ⋃ B ∈ Finset.univ.filter (A.1 ⊆ ·), {t : ℝ | coinSubset K (y i) (y j) t = B} := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval, Set.mem_iUnion,
          Finset.mem_filter, Finset.mem_univ, true_and, exposedMultiplex_inter_adj, mgCoinSample]
        exact ⟨fun ⟨_, hsub⟩ ↦ ⟨_, hsub, rfl⟩, fun ⟨_, hsub, heq⟩ ↦ ⟨hij, heq ▸ hsub⟩⟩
      have hmeas_B : ∀ B : Finset S, MeasurableSet {t : ℝ | coinSubset K (y i) (y j) t = B} :=
        fun B ↦ ((measurable_coinSubset K).comp (f := fun t : ℝ ↦ ((y i, y j), t))
          (measurable_const.prodMk measurable_id)) (measurableSet_singleton B)
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (A.1 ⊆ ·)) : Set (Finset S))
          (fun B ↦ {t : ℝ | coinSubset K (y i) (y j) t = B}) := fun _ _ _ _ hne ↦
        Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.symm.trans h2)
      rw [hset, measureReal_def, (measurePreserving_eval _ (max i j, min i j)).measure_preimage
        (MeasurableSet.biUnion (Finset.countable_toSet _) fun B _ ↦ hmeas_B B).nullMeasurableSet,
        measure_biUnion_finset hdisj fun B _ ↦ hmeas_B B]
      simp_rw [uniformMeasure_coinSubset_eq]
      rw [← ENNReal.ofReal_sum_of_nonneg fun B _ ↦ K.nonneg _ _ B,
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun B _ ↦ K.nonneg _ _ B),
        K.toMultigraphon_apply]
  change (∫ u, ∑ i ∈ T₁, ∑ j ∈ T₂,
      if (multiplexInter (mgCoinSample K y u) A.1).Adj i j then (1 : ℝ) else 0 ∂mgCoinLaw n) = _
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint i j]; exact Finset.sum_congr rfl fun j _ ↦ hterm i j

private theorem abs_mgRectCount_sub_le {n : ℕ} (K : MultiplexKernel S Ω μ)
    (A : {A : Finset S // A.Nonempty}) (y : Fin n → Ω) (T₁ T₂ : Finset (Fin n))
    (p : Fin n × Fin n) (u u' : Fin n × Fin n → ℝ) (huu' : ∀ q, q ≠ p → u q = u' q) :
    |mgRectCount A T₁ T₂ (mgCoinSample K y u) - mgRectCount A T₁ T₂ (mgCoinSample K y u')| ≤ 2 := by
  classical
  set d : Fin n × Fin n → ℝ := fun q ↦
    (if (multiplexInter (mgCoinSample K y u) A.1).Adj q.1 q.2 then (1 : ℝ) else 0) -
      (if (multiplexInter (mgCoinSample K y u') A.1).Adj q.1 q.2 then (1 : ℝ) else 0) with hd
  have hd0 : ∀ q, q ≠ p → q ≠ p.swap → d q = 0 := fun q hp hs ↦ by
    have hq : (max q.1 q.2, min q.1 q.2) ≠ p := by
      rintro rfl; rcases le_total q.1 q.2 with h | h
      · exact hs (by simp [max_eq_right h, min_eq_left h])
      · exact hp (by simp [max_eq_left h, min_eq_right h])
    simp only [hd, exposedMultiplex_inter_adj, mgCoinSample, huu' _ hq, sub_self]
  have hsum : mgRectCount A T₁ T₂ (mgCoinSample K y u) -
      mgRectCount A T₁ T₂ (mgCoinSample K y u') = ∑ q ∈ T₁ ×ˢ T₂, d q := by
    simp only [mgRectCount, ← Finset.sum_sub_distrib, Finset.sum_product, hd]
  rw [hsum]
  calc |∑ q ∈ T₁ ×ˢ T₂, d q| ≤ ∑ q ∈ T₁ ×ˢ T₂, |d q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q, |d q| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ abs_nonneg _
    _ = ∑ q ∈ ({p, p.swap} : Finset (Fin n × Fin n)), |d q| :=
        (Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          rw [hd0 q hq.1 hq.2, abs_zero]).symm
    _ ≤ ∑ _ ∈ ({p, p.swap} : Finset (Fin n × Fin n)), (1 : ℝ) :=
        Finset.sum_le_sum fun q _ ↦ by simp only [hd]; split_ifs <;> norm_num
    _ ≤ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast Finset.card_le_two

private def mgRectEvent {n : ℕ} (K : MultiplexKernel S Ω μ) (A : {A : Finset S // A.Nonempty})
    (s : ℝ) (T₁ T₂ : Finset (Fin n)) : Set ((Fin n → Ω) × (Fin n → Fin n → ℝ)) :=
  {z | s ≤ |mgRectCount A T₁ T₂ (exposedMultiplex K fun i ↦ (z.1 i, z.2 i)) -
    mgRectWeight K A T₁ T₂ z.1|}

private theorem measurableSet_mgRectEvent {n : ℕ} (K : MultiplexKernel S Ω μ)
    (A : {A : Finset S // A.Nonempty}) (s : ℝ) (T₁ T₂ : Finset (Fin n)) :
    MeasurableSet (mgRectEvent K A s T₁ T₂) := by
  classical
  have hpair : Measurable fun (z : (Fin n → Ω) × (Fin n → Fin n → ℝ)) (i : Fin n) ↦
      (z.1 i, z.2 i) :=
    measurable_pi_iff.2 fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp (Measurable.sub
    ((measurable_of_finite (mgRectCount A T₁ T₂)).comp
      ((measurable_exposedMultiplex K).comp hpair))
    ((measurable_mgRectWeight K A T₁ T₂).comp measurable_fst)))

private theorem prod_mgRectEvent_le {n : ℕ} (K : MultiplexKernel S Ω μ)
    (A : {A : Finset S // A.Nonempty}) {s : ℝ} (hs : 0 ≤ s) (T₁ T₂ : Finset (Fin n)) :
    ((Measure.pi fun _ : Fin n ↦ μ).prod (mgRowLaw n)) (mgRectEvent K A s T₁ T₂) ≤
      ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * n ^ 2))) := by
  classical
  have hcoin : ∀ y : Fin n → Ω,
      mgCoinLaw n {u | s ≤ |mgRectCount A T₁ T₂ (mgCoinSample K y u) - mgRectWeight K A T₁ T₂ y|} ≤
        ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * n ^ 2))) := fun y ↦ by
    have hf : Measurable fun u ↦ mgRectCount A T₁ T₂ (mgCoinSample K y u) :=
      (measurable_of_finite (mgRectCount A T₁ T₂)).comp ((measurable_exposedMultiplex K).comp
        (measurable_pi_iff.2 fun i ↦ measurable_const.prodMk
          (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (i, j))))
    have hsub := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
      (fun _ : Fin n × Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) _ hf (fun _ ↦ 2)
      fun p u u' h ↦ abs_mgRectCount_sub_le K A y T₁ T₂ p u u' h
    rw [integral_mgRectCount K A y T₁ T₂] at hsub
    have hσ : ((∑ _ : Fin n × Fin n, (2 : ℝ).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) = n ^ 2 := by
      simp [Finset.card_univ, Fintype.card_prod, sq]; ring
    have htail : ∀ t : Set (Fin n × Fin n → ℝ),
        (mgCoinLaw n).real t ≤ Real.exp (-s ^ 2 / (2 * n ^ 2)) →
          mgCoinLaw n t ≤ ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * n ^ 2))) := fun t ht ↦ by
      rw [← ofReal_measureReal (measure_ne_top _ t)]; exact ENNReal.ofReal_le_ofReal ht
    have h1 := htail _ ((hsub.measure_ge_le hs).trans_eq (by rw [hσ]))
    have h2 := htail _ ((hsub.neg.measure_ge_le hs).trans_eq (by rw [hσ]))
    let g : (Fin n × Fin n → ℝ) → ℝ := fun u ↦
      mgRectCount A T₁ T₂ (mgCoinSample K y u) - mgRectWeight K A T₁ T₂ y
    calc mgCoinLaw n {u | s ≤ |g u|}
        ≤ mgCoinLaw n ({u | s ≤ g u} ∪ {u | s ≤ (-g) u}) :=
          measure_mono fun u (hu : s ≤ |g u|) ↦ by
            rcases le_abs'.mp hu with h | h
            · exact Or.inr (by simp only [Pi.neg_apply, Set.mem_ofPred_eq]; linarith)
            · exact Or.inl h
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add h1 h2)
      _ = ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * n ^ 2))) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]
  have hcurry : (mgCoinLaw n).map (MeasurableEquiv.curry (Fin n) (Fin n) ℝ) = mgRowLaw n := by
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry fun (_ : Fin n) (_ : Fin n) ↦
        TauCeti.Probability.uniformMeasure 0 1
  rw [Measure.prod_apply (measurableSet_mgRectEvent K A s T₁ T₂)]
  calc ∫⁻ y, mgRowLaw n (Prod.mk y ⁻¹' mgRectEvent K A s T₁ T₂) ∂(Measure.pi fun _ : Fin n ↦ μ)
      ≤ ∫⁻ _y, ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * n ^ 2)))
          ∂(Measure.pi fun _ : Fin n ↦ μ) := lintegral_mono fun y ↦ by
        rw [← hcurry, MeasurableEquiv.map_apply]; exact hcoin y
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **Bernoulli rounding concentration for one layer**: whenever `1 ≤ ε * n`, the layer-`A` cut
norm between the exposed sampled multiplex on `Fin n` and the latent weighted pullback of
`K.toMultigraphon` exceeds `ε` with `exposureMeasure`-probability at most
`2 * 4 ^ n * exp (-(ε * n - 1) ^ 2 / 2)`. -/
theorem exposedMultiplex_layer_cutNorm_concentration {n : ℕ} [NeZero n]
    (K : MultiplexKernel S Ω μ) (A : {A : Finset S // A.Nonempty}) {ε : ℝ} (hε : 1 ≤ ε * n) :
    (exposureMeasure μ n).real {x | ε ≤ cutNorm (uniformOn Set.univ)
        ((Multigraphon.ofFiniteMultiplexOnFin (exposedMultiplex K x) A).toSymmKernel -
          (K.toMultigraphon.comap (fun i ↦ (x i).1) (measurable_of_finite _)
            (uniformOn Set.univ) A).toSymmKernel)} ≤
      2 * 4 ^ n * Real.exp (-(ε * n - 1) ^ 2 / 2) := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let s : ℝ := (n : ℝ) * (ε * n - 1)
  have hs : 0 ≤ s := mul_nonneg hn.le (by linarith)
  have hexp : -s ^ 2 / (2 * n ^ 2) = -(ε * n - 1) ^ 2 / 2 := by dsimp only [s]; field_simp
  have hsub_ev : {x : Fin n → Ω × (Fin n → ℝ) | ε ≤ cutNorm (uniformOn Set.univ)
        ((Multigraphon.ofFiniteMultiplexOnFin (exposedMultiplex K x) A).toSymmKernel -
          (K.toMultigraphon.comap (fun i ↦ (x i).1) (measurable_of_finite _)
            (uniformOn Set.univ) A).toSymmKernel)} ⊆
      ⋃ ST : Finset (Fin n) × Finset (Fin n),
        MeasurableEquiv.arrowProdEquivProdArrow Ω (Fin n → ℝ) (Fin n) ⁻¹'
          mgRectEvent K A s ST.1 ST.2 := fun x hx ↦ by
    obtain ⟨T₁, T₂, hTT⟩ := exists_cutNorm_eq_abs_rectIntegral (uniformOn Set.univ)
      ((Multigraphon.ofFiniteMultiplexOnFin (exposedMultiplex K x) A).toSymmKernel -
        (K.toMultigraphon.comap (fun i ↦ (x i).1) (measurable_of_finite _)
          (uniformOn Set.univ) A).toSymmKernel)
    have hle : ε * n ^ 2 ≤ |∑ i ∈ T₁.toFinite.toFinset, ∑ j ∈ T₂.toFinite.toFinset,
        ((if (multiplexInter (exposedMultiplex K x) A.1).Adj i j then (1 : ℝ) else 0) -
          K.toMultigraphon A (x i).1 (x j).1)| := by
      have h1 : ε ≤ _ := hx.trans_eq hTT
      rw [← T₁.toFinite.coe_toFinset, ← T₂.toFinite.coe_toFinset,
        SymmKernel.rectIntegral_uniformOn_univ, abs_div, Fintype.card_fin,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2),
        le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)] at h1
      simpa [finiteGraphGraphonOnFin_apply] using h1
    refine Set.mem_iUnion.2 ⟨(T₁.toFinite.toFinset, T₂.toFinite.toFinset), ?_⟩
    rw [Set.mem_preimage]; change (fun i ↦ (x i).1, fun i ↦ (x i).2) ∈ mgRectEvent K A s _ _
    simp only [mgRectEvent, Set.mem_ofPred_eq]
    have hdiag : |(∑ i ∈ T₁.toFinite.toFinset, ∑ j ∈ T₂.toFinite.toFinset,
        ((if (multiplexInter (exposedMultiplex K x) A.1).Adj i j then (1 : ℝ) else 0) -
          K.toMultigraphon A (x i).1 (x j).1)) -
        (mgRectCount A T₁.toFinite.toFinset T₂.toFinite.toFinset (exposedMultiplex K x) -
          mgRectWeight K A T₁.toFinite.toFinset T₂.toFinite.toFinset fun i ↦ (x i).1)| ≤ n := by
      have heq : (∑ i ∈ T₁.toFinite.toFinset, ∑ j ∈ T₂.toFinite.toFinset,
            ((if (multiplexInter (exposedMultiplex K x) A.1).Adj i j then (1 : ℝ) else 0) -
              K.toMultigraphon A (x i).1 (x j).1)) -
          (mgRectCount A T₁.toFinite.toFinset T₂.toFinite.toFinset (exposedMultiplex K x) -
            mgRectWeight K A T₁.toFinite.toFinset T₂.toFinite.toFinset fun i ↦ (x i).1) =
          -∑ i ∈ T₁.toFinite.toFinset, ∑ j ∈ T₂.toFinite.toFinset,
            if i = j then K.toMultigraphon A (x i).1 (x j).1 else 0 := by
        simp only [mgRectCount, mgRectWeight, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [heq, abs_neg]
      calc |∑ i ∈ T₁.toFinite.toFinset, ∑ j ∈ T₂.toFinite.toFinset,
              if i = j then K.toMultigraphon A (x i).1 (x j).1 else 0|
          ≤ ∑ i ∈ T₁.toFinite.toFinset, ∑ j ∈ T₂.toFinite.toFinset,
              if i = j then (1 : ℝ) else 0 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
                split_ifs
                · rw [abs_of_nonneg ((K.toMultigraphon A).nonneg _ _)]
                  exact (K.toMultigraphon A).le_one _ _
                · simp))
        _ ≤ ∑ _i ∈ T₁.toFinite.toFinset, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by
            rw [Finset.sum_ite_eq]; split_ifs <;> norm_num
        _ ≤ n := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have := abs_sub_abs_le_abs_sub
      (∑ i ∈ T₁.toFinite.toFinset, ∑ j ∈ T₂.toFinite.toFinset,
        ((if (multiplexInter (exposedMultiplex K x) A.1).Adj i j then (1 : ℝ) else 0) -
          K.toMultigraphon A (x i).1 (x j).1))
      (mgRectCount A T₁.toFinite.toFinset T₂.toFinite.toFinset (exposedMultiplex K x) -
        mgRectWeight K A T₁.toFinite.toFinset T₂.toFinite.toFinset fun i ↦ (x i).1)
    dsimp only [s]; linarith
  have hmp := measurePreserving_arrowProdEquivProdArrow Ω (Fin n → ℝ) (Fin n) (fun _ ↦ μ)
    (fun _ ↦ Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
  have hcard : Fintype.card (Finset (Fin n) × Finset (Fin n)) = 4 ^ n := by
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]; rw [← mul_pow]; norm_num
  have hfactor : ((4 ^ n : ℕ) : ℝ) * (2 * Real.exp (-(ε * n - 1) ^ 2 / 2)) =
      2 * 4 ^ n * Real.exp (-(ε * n - 1) ^ 2 / 2) := by push_cast; ring
  rw [exposureMeasure_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ ≤ _ := (measure_mono hsub_ev).trans (measure_iUnion_fintype_le _ _)
    _ = ∑ ST : Finset (Fin n) × Finset (Fin n),
          ((Measure.pi fun _ : Fin n ↦ μ).prod (mgRowLaw n)) (mgRectEvent K A s ST.1 ST.2) :=
        Finset.sum_congr rfl fun ST _ ↦
          hmp.measure_preimage (measurableSet_mgRectEvent K A s ST.1 ST.2).nullMeasurableSet
    _ ≤ ∑ _ST : Finset (Fin n) × Finset (Fin n),
          ENNReal.ofReal (2 * Real.exp (-(ε * n - 1) ^ 2 / 2)) :=
        Finset.sum_le_sum fun ST _ ↦ (prod_mgRectEvent_le K A hs ST.1 ST.2).trans_eq (by rw [hexp])
    _ = ENNReal.ofReal (2 * 4 ^ n * Real.exp (-(ε * n - 1) ^ 2 / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← hfactor,
          ENNReal.ofReal_mul (p := ((4 ^ n : ℕ) : ℝ)) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end ExposureRounding

end PaperLib.DenseGraphLimits
