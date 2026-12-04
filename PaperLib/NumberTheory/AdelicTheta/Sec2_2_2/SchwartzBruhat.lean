module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Adelic Schwartz--Bruhat Functions

This module defines the Schwartz--Bruhat space $\mathcal{S}(\mathbb{A}_F)$ of a number field $F$ as
the algebraic tensor span of archimedean Schwartz functions
$f_\infty \in \mathcal{S}(\mathbb{A}_{F,\infty})$ (identified via `ringEquiv_mixedSpace`) and
locally constant compactly supported finite-adelic functions
$f_f \in C_c^\infty(\mathbb{A}_{F,f}) = \mathrm{localSchwartz}(\mathbb{A}_{F,f})$.

## Main definitions and results

* `NumberField.AdelicTheta.factorizableFiniteSet` and
  `NumberField.AdelicTheta.factorizableFiniteIndicator`: restricted products $\prod_v K_v$ of
  compact open local subsets $K_v \subseteq F_v$ with $K_v = \mathcal{O}_{F_v}$ cofinitely often,
  together with their indicator functions $\prod_v 1_{K_v} \in C_c^\infty(\mathbb{A}_{F,f})$.
* `NumberField.AdelicTheta.localSchwartz_eq_span_factorizableFiniteIndicator`: every locally
  constant compactly supported function on $\mathbb{A}_{F,f}$ is a finite $\mathbb{C}$-linear
  combination of factorizable indicators $\prod_v 1_{K_v}$.
* `NumberField.AdelicTheta.pureAdelicSchwartz`,
  `NumberField.AdelicTheta.factorizableAdelicSchwartz`, and
  `NumberField.AdelicTheta.adelicSchwartz`: the canonical Schwartz--Bruhat submodule
  $\mathcal{S}(\mathbb{A}_F) \subseteq (\mathbb{A}_F \to \mathbb{C})$, its spanning by
  factorizable functions, continuity of its elements, and invariance under
  $\mathrm{GL}_1(\mathbb{A}_F)$ dilation and $\mathbb{A}_F$-translation.
* `NumberField.AdelicTheta.adelicGaussian`: the standard adelic Gaussian
  $e^{-\pi \|\cdot\|^2} \otimes 1_{\widehat{\mathcal{O}}_F} \in \mathcal{S}(\mathbb{A}_F)$.
-/

public section
noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField NumberField.mixedEmbedding Topology WithZero
open scoped SchwartzMap

namespace NumberField.AdelicTheta

variable (F : Type*) [Field F] [NumberField F]

/-! ### Factorizable compact open subsets and indicators on the finite adele ring -/

/-- A restricted-product subset $\prod_v K_v \subseteq \mathbb{A}_{F,f}$ specified by local subsets
$K_v \subseteq F_v$ at every finite place $v$. -/
def factorizableFiniteSet
    (K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)) :
    Set (FiniteAdeleRing (𝓞 F) F) :=
  {a | ∀ v, a v ∈ K v}

@[simp]
theorem mem_factorizableFiniteSet
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    {a : FiniteAdeleRing (𝓞 F) F} :
    a ∈ factorizableFiniteSet F K ↔ ∀ v, a v ∈ K v :=
  Iff.rfl

/-- The indicator function of a factorizable subset $\prod_v K_v \subseteq \mathbb{A}_{F,f}$. -/
def factorizableFiniteIndicator
    (K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)) :
    FiniteAdeleRing (𝓞 F) F → ℂ :=
  (factorizableFiniteSet F K).indicator (fun _ ↦ (1 : ℂ))

theorem factorizableFiniteIndicator_apply_of_mem
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    {a : FiniteAdeleRing (𝓞 F) F} (ha : ∀ v, a v ∈ K v) :
    factorizableFiniteIndicator F K a = 1 :=
  Set.indicator_of_mem ha _

theorem factorizableFiniteIndicator_apply_of_notMem
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    {a : FiniteAdeleRing (𝓞 F) F} (ha : ¬ ∀ v, a v ∈ K v) :
    factorizableFiniteIndicator F K a = 0 :=
  Set.indicator_of_notMem ha _

/-- A factorizable subset $\prod_v K_v$ is compact whenever each $K_v \subseteq F_v$ is compact
and $K_v = \mathcal{O}_{F_v}$ for cofinitely many finite places $v$. -/
theorem isCompact_factorizableFiniteSet
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    (hKc : ∀ v, IsCompact (K v))
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :
    IsCompact (factorizableFiniteSet F K) := by
  classical
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | K v ≠ (v.adicCompletionIntegers F : Set (v.adicCompletion F))}
  have hS : S.Finite := Filter.eventually_cofinite.mp hKeq
  have hsub : factorizableFiniteSet F K ⊆ (sIntegralAdeles (𝓞 F) F S : Set _) := by
    intro a ha
    rw [SetLike.mem_coe, mem_sIntegralAdeles]
    intro v hv
    have hKv : K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
      by_contra hne
      exact hv hne
    have hmem : a v ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := hKv ▸ ha v
    exact SetLike.mem_coe.mp hmem
  let emb : Topology.IsEmbedding
      (fun a : sIntegralAdeles (𝓞 F) F S ↦ ⇑(a : FiniteAdeleRing (𝓞 F) F)) :=
    isEmbedding_coe_sIntegralAdeles hS
  let U : Set (sIntegralAdeles (𝓞 F) F S) :=
    ((↑) : sIntegralAdeles (𝓞 F) F S → FiniteAdeleRing (𝓞 F) F) ⁻¹' factorizableFiniteSet F K
  have himg : ((↑) : sIntegralAdeles (𝓞 F) F S → FiniteAdeleRing (𝓞 F) F) '' U =
      factorizableFiniteSet F K := by
    ext a
    simp only [Set.mem_image, Set.mem_preimage, U]
    constructor
    · rintro ⟨⟨b, _⟩, hb, rfl⟩; exact hb
    · intro ha; exact ⟨⟨a, hsub ha⟩, ha, rfl⟩
  rw [← himg]
  refine IsCompact.image ?_ continuous_subtype_val
  rw [emb.isCompact_iff]
  have hpi : (fun a : sIntegralAdeles (𝓞 F) F S ↦ ⇑(a : FiniteAdeleRing (𝓞 F) F)) '' U =
      Set.univ.pi K := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      intro v _
      exact ha v
    · intro hx
      have hx_mem : ∀ᶠ v in cofinite, x v ∈ (v.adicCompletionIntegers F : Set _) := by
        filter_upwards [hKeq] with v hv
        exact hv ▸ hx v trivial
      let a : FiniteAdeleRing (𝓞 F) F := ⟨x, hx_mem⟩
      have haS : a ∈ sIntegralAdeles (𝓞 F) F S := by
        rw [mem_sIntegralAdeles]
        intro v hv
        have hKv : K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
          by_contra hne
          exact hv hne
        have hmem : x v ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
          hKv ▸ hx v trivial
        exact SetLike.mem_coe.mp hmem
      exact ⟨⟨a, haS⟩, fun v ↦ hx v trivial, rfl⟩
  rw [hpi]
  exact isCompact_univ_pi hKc

/-- A factorizable subset $\prod_v K_v$ is open whenever each $K_v \subseteq F_v$ is open and
$K_v = \mathcal{O}_{F_v}$ for cofinitely many finite places $v$. -/
theorem isOpen_factorizableFiniteSet
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    (hKo : ∀ v, IsOpen (K v))
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :
    IsOpen (factorizableFiniteSet F K) := by
  classical
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | K v ≠ (v.adicCompletionIntegers F : Set (v.adicCompletion F))}
  have hS : S.Finite := Filter.eventually_cofinite.mp hKeq
  have hsub : factorizableFiniteSet F K ⊆ (sIntegralAdeles (𝓞 F) F S : Set _) := by
    intro a ha
    rw [SetLike.mem_coe, mem_sIntegralAdeles]
    intro v hv
    have hKv : K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
      by_contra hne
      exact hv hne
    have hmem : a v ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := hKv ▸ ha v
    exact SetLike.mem_coe.mp hmem
  let emb : Topology.IsEmbedding
      (fun a : sIntegralAdeles (𝓞 F) F S ↦ ⇑(a : FiniteAdeleRing (𝓞 F) F)) :=
    isEmbedding_coe_sIntegralAdeles hS
  have hopenS : IsOpen (sIntegralAdeles (𝓞 F) F S : Set (FiniteAdeleRing (𝓞 F) F)) :=
    isOpen_sIntegralAdeles (𝓞 F) F S
  have hpre : IsOpen (((↑) : sIntegralAdeles (𝓞 F) F S → FiniteAdeleRing (𝓞 F) F) ⁻¹'
      factorizableFiniteSet F K) := by
    have hpre_eq : ((↑) : sIntegralAdeles (𝓞 F) F S → FiniteAdeleRing (𝓞 F) F) ⁻¹'
        factorizableFiniteSet F K =
        (fun a : sIntegralAdeles (𝓞 F) F S ↦ ⇑(a : FiniteAdeleRing (𝓞 F) F)) ⁻¹'
          S.pi K := by
      ext ⟨a, haS⟩
      simp only [Set.mem_preimage, mem_factorizableFiniteSet, Set.mem_pi]
      constructor
      · intro h v _; exact h v
      · intro h v
        by_cases hv : v ∈ S
        · exact h v hv
        · have hKv : K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
            by_contra hne
            exact hv hne
          rw [hKv]
          exact (mem_sIntegralAdeles.mp haS) v hv
    rw [hpre_eq]
    exact (isOpen_set_pi hS fun v _ ↦ hKo v).preimage emb.continuous
  have himg : ((↑) : sIntegralAdeles (𝓞 F) F S → FiniteAdeleRing (𝓞 F) F) ''
      (((↑) : sIntegralAdeles (𝓞 F) F S → FiniteAdeleRing (𝓞 F) F) ⁻¹'
        factorizableFiniteSet F K) = factorizableFiniteSet F K := by
    ext a
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨⟨b, _⟩, hb, rfl⟩; exact hb
    · intro ha; exact ⟨⟨a, hsub ha⟩, ha, rfl⟩
  rw [← himg]
  exact hopenS.isOpenMap_subtype_val _ hpre

/-- The indicator $\prod_v 1_{K_v}$ equals the finite product of local indicators whenever
$K_v = \mathcal{O}_{F_v}$ cofinitely often. -/
theorem factorizableFiniteIndicator_eq_finprod
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (a : FiniteAdeleRing (𝓞 F) F) :
    factorizableFiniteIndicator F K a =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), (K v).indicator (fun _ ↦ (1 : ℂ)) (a v) := by
  classical
  have hsupp : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 F) ↦ (K v).indicator (fun _ ↦ (1 : ℂ)) (a v))
      ⊆ {v | K v ≠ (v.adicCompletionIntegers F : Set (v.adicCompletion F))} ∪
        {v | a v ∉ v.adicCompletionIntegers F} := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    apply hv
    exact Set.indicator_of_mem (hnot.1.symm ▸ hnot.2) _
  have hfin : (Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 F) ↦ (K v).indicator (fun _ ↦ (1 : ℂ)) (a v))).Finite :=
    ((Filter.eventually_cofinite.mp hKeq).union (Filter.eventually_cofinite.mp a.2)).subset hsupp
  by_cases ha : ∀ v, a v ∈ K v
  · rw [factorizableFiniteIndicator_apply_of_mem F ha]
    have hall : ∀ v, (K v).indicator (fun _ ↦ (1 : ℂ)) (a v) = 1 :=
      fun v ↦ Set.indicator_of_mem (ha v) _
    simp [hall]
  · rw [factorizableFiniteIndicator_apply_of_notMem F ha]
    push Not at ha
    obtain ⟨v₀, hv₀⟩ := ha
    rw [finprod_eq_prod_of_mulSupport_subset _ hfin.coe_toFinset.ge]
    symm
    refine Finset.prod_eq_zero (i := v₀) ?_ (Set.indicator_of_notMem hv₀ _)
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, Set.indicator_of_notMem hv₀]
    exact zero_ne_one

/-- Every factorizable indicator with compact open factors $K_v \subseteq F_v$ equal to
$\mathcal{O}_{F_v}$ cofinitely often belongs to `TauCeti.localSchwartz 𝔸ᶠ[𝓞 F, F]`. -/
theorem factorizableFiniteIndicator_mem_localSchwartz
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    (hKc : ∀ v, IsCompact (K v)) (hKo : ∀ v, IsOpen (K v))
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :
    factorizableFiniteIndicator F K ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F) :=
  TauCeti.localSchwartz_indicator_isCompact_isOpen
    (isCompact_factorizableFiniteSet F hKc hKeq)
    (isOpen_factorizableFiniteSet F hKo hKeq) 1

/-- The compact open subgroup of integral finite adeles defined by congruence bounds
$v(a_v) \le \exp(-n_v)$ on a finite set of places $I$. -/
def congruenceSubgroup (I : Finset (HeightOneSpectrum (𝓞 F)))
    (n : HeightOneSpectrum (𝓞 F) → ℕ) : AddSubgroup (FiniteAdeleRing (𝓞 F) F) where
  carrier := {a | a ∈ integralAdeles (𝓞 F) F ∧ ∀ v ∈ I, Valued.v (a v) ≤ exp (-(n v : ℤ))}
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ by simp⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun v hv ↦
    (Valuation.map_add_le_max' _ (a v) (b v)).trans (max_le (ha.2 v hv) (hb.2 v hv))⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, fun v hv ↦ by
    change Valued.v (-(a v)) ≤ _
    rw [Valuation.map_neg]
    exact ha.2 v hv⟩

/-- A translate $a + U_{I,n}$ of a congruence subgroup is a factorizable subset $\prod_v K_v$ with
compact open local factors $K_v \subseteq F_v$ equal to $\mathcal{O}_{F_v}$ cofinitely often. -/
theorem exists_factorizableFiniteSet_eq_coset_congruenceSubgroup
    (a : FiniteAdeleRing (𝓞 F) F) (I : Finset (HeightOneSpectrum (𝓞 F)))
    (n : HeightOneSpectrum (𝓞 F) → ℕ) :
    ∃ K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F),
      (∀ v, IsCompact (K v)) ∧ (∀ v, IsOpen (K v)) ∧
      (∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) ∧
      factorizableFiniteSet F K = (fun x ↦ a + x) '' (congruenceSubgroup F I n : Set _) := by
  classical
  let K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F) := fun v ↦
    if v ∈ I then {y | Valued.v (y - a v) ≤ exp (-(n v : ℤ))}
    else if a v ∈ v.adicCompletionIntegers F then (v.adicCompletionIntegers F : Set _)
    else (fun z ↦ a v + z) '' (v.adicCompletionIntegers F : Set _)
  have hKc (v : HeightOneSpectrum (𝓞 F)) : IsCompact (K v) := by
    have hcompO : IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
      have himg : ((↑) : v.adicCompletionIntegers F → v.adicCompletion F) '' Set.univ =
          (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
        ext x
        simp
      rw [← himg]
      exact isCompact_univ.image continuous_subtype_val
    dsimp only [K]
    split_ifs with hvI hva
    · have hclosed : IsClosed {y : v.adicCompletion F | Valued.v (y - a v) ≤ exp (-(n v : ℤ))} := by
        have hsub : {y : v.adicCompletion F | Valued.v (y - a v) ≤ exp (-(n v : ℤ))} =
            (fun y ↦ y - a v) ⁻¹' {z : v.adicCompletion F | Valued.v z ≤ exp (-(n v : ℤ))} := rfl
        rw [hsub]
        have hball : IsClosed {z : v.adicCompletion F | Valued.v z ≤ exp (-(n v : ℤ))} := by
          have hmem : {z : v.adicCompletion F | Valued.v z ≤ exp (-(n v : ℤ))} =
              (fun x : v.adicCompletionIntegers F ↦ (x : v.adicCompletion F)) ''
                ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n v :
                  Ideal (v.adicCompletionIntegers F)) : Set (v.adicCompletionIntegers F)) := by
            ext z
            constructor
            · intro hz
              have hzO : z ∈ v.adicCompletionIntegers F :=
                (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr
                  (hz.trans (exp_le_one_iff.mpr (by omega)))
              exact ⟨⟨z, hzO⟩, (v.mem_maximalIdeal_pow_iff (K := F)).mpr hz, rfl⟩
            · rintro ⟨⟨z, hzO⟩, hz, rfl⟩
              exact (v.mem_maximalIdeal_pow_iff (K := F)).mp hz
          rw [hmem]
          have hcl_id : IsClosed ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n v :
              Ideal (v.adicCompletionIntegers F)) : Set (v.adicCompletionIntegers F)) :=
            AddSubgroup.isClosed_of_isOpen
              (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n v).toAddSubgroup
              (v.isOpen_maximalIdeal_pow_adicCompletionIntegers (n v))
          exact (hcl_id.isCompact.image continuous_subtype_val).isClosed
        exact hball.preimage (continuous_id.sub continuous_const)
      have hsub_tr : {y : v.adicCompletion F | Valued.v (y - a v) ≤ exp (-(n v : ℤ))} ⊆
          (fun z ↦ a v + z) '' (v.adicCompletionIntegers F : Set _) := by
        intro y hy
        refine ⟨y - a v, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr
          (hy.trans (exp_le_one_iff.mpr (by omega))), add_sub_cancel (a v) y⟩
      exact (hcompO.image (continuous_const.add continuous_id)).of_isClosed_subset hclosed hsub_tr
    · exact hcompO
    · exact hcompO.image (continuous_const.add continuous_id)
  have hKo (v : HeightOneSpectrum (𝓞 F)) : IsOpen (K v) := by
    have hopenO : IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
      Valued.isOpen_valuationSubring _
    dsimp only [K]
    split_ifs with hvI hva
    · exact (v.isOpen_setOf_valued_le (K := F) exp_ne_zero).preimage
        (continuous_id.sub continuous_const)
    · exact hopenO
    · exact (Homeomorph.addLeft (a v)).isOpenMap _ hopenO
  have hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
    have hnotI : ∀ᶠ v in cofinite, v ∉ I := by
      rw [Filter.eventually_cofinite]
      have hset : {v : HeightOneSpectrum (𝓞 F) | ¬ v ∉ I} = (I : Set _) := by
        ext v; simp
      rw [hset]
      exact I.finite_toSet
    filter_upwards [hnotI, a.2] with v hvI hva
    have hva' : a v ∈ v.adicCompletionIntegers F := SetLike.mem_coe.mp hva
    simp only [K, hvI, ↓reduceIte, hva']
  refine ⟨K, hKc, hKo, hKeq, ?_⟩
  ext b
  simp only [mem_factorizableFiniteSet, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hb
    refine ⟨b - a, ?_, add_sub_cancel a b⟩
    refine ⟨mem_integralAdeles.mpr fun v ↦ ?_, fun v hv ↦ ?_⟩
    · have hbv := hb v
      dsimp only [K] at hbv
      split_ifs at hbv with hvI hva
      · exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr
          (hbv.trans (exp_le_one_iff.mpr (by omega)))
      · exact sub_mem hbv hva
      · rcases hbv with ⟨z, hz, hzeq⟩
        have hsub : (b - a) v = z := sub_eq_of_eq_add' hzeq.symm
        exact hsub.symm ▸ hz
    · have hbv := hb v
      simp only [K, hv, ↓reduceIte, Set.mem_ofPred_eq] at hbv
      exact hbv
  · rintro ⟨u, ⟨hu_int, huI⟩, rfl⟩ v
    dsimp only [K]
    split_ifs with hvI hva
    · change Valued.v (a v + u v - a v) ≤ exp (-(n v : ℤ))
      rw [add_sub_cancel_left]
      exact huI v hvI
    · exact add_mem hva (mem_integralAdeles.mp hu_int v)
    · exact ⟨u v, mem_integralAdeles.mp hu_int v, rfl⟩

/-- **Spanning of `TauCeti.localSchwartz` by factorizable indicators**: every locally constant
compactly supported function on the finite adele ring is a finite $\mathbb{C}$-linear combination
of indicator functions $\prod_v 1_{K_v}$ with compact open local factors $K_v \subseteq F_v$ equal
to $\mathcal{O}_{F_v}$ cofinitely often. -/
theorem localSchwartz_eq_span_factorizableFiniteIndicator :
    TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F) =
      Submodule.span ℂ
        {g : FiniteAdeleRing (𝓞 F) F → ℂ |
          ∃ K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F),
            (∀ v, IsCompact (K v)) ∧ (∀ v, IsOpen (K v)) ∧
            (∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) ∧
            g = factorizableFiniteIndicator F K} := by
  classical
  apply le_antisymm
  · intro φ hφ
    rw [TauCeti.mem_localSchwartz_iff] at hφ
    rcases hφ with ⟨hloc, hcomp⟩
    have hnhds (a : FiniteAdeleRing (𝓞 F) F) :
        ∃ (I : Finset (HeightOneSpectrum (𝓞 F))) (n : HeightOneSpectrum (𝓞 F) → ℕ),
          ∀ x ∈ congruenceSubgroup F I n, φ (a + x) = φ a := by
      have hopen : IsOpen (φ ⁻¹' {φ a}) := hloc.isOpen_fiber (φ a)
      have hmem : (a + ·) ⁻¹' (φ ⁻¹' {φ a}) ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 F) F) :=
        ((continuous_const_add a).continuousAt.preimage_mem_nhds
          (hopen.mem_nhds (by simp : a + 0 ∈ φ ⁻¹' {φ a})))
      obtain ⟨I, n, hIn⟩ := exists_finset_forall_mem_of_mem_nhds_zero hmem
      exact ⟨I, n, fun x hx ↦ hIn x hx.1 hx.2⟩
    choose Ia na hna using hnhds
    have hopen_coset (a : FiniteAdeleRing (𝓞 F) F) :
        IsOpen ((fun x ↦ a + x) '' (congruenceSubgroup F (Ia a) (na a) : Set _)) := by
      obtain ⟨K, -, hKo, hKeq, hKeq_coset⟩ :=
        exists_factorizableFiniteSet_eq_coset_congruenceSubgroup F a (Ia a) (na a)
      exact hKeq_coset ▸ isOpen_factorizableFiniteSet F hKo hKeq
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
      (fun a ↦ (fun x ↦ a + x) '' (congruenceSubgroup F (Ia a) (na a) : Set _))
      hopen_coset
      (fun a _ ↦ Set.mem_iUnion.mpr ⟨a, 0, zero_mem _, add_zero a⟩)
    set I : Finset (HeightOneSpectrum (𝓞 F)) := t.biUnion Ia
    set n : HeightOneSpectrum (𝓞 F) → ℕ := fun v ↦ t.sup fun a ↦ na a v
    have hU_sub (a : FiniteAdeleRing (𝓞 F) F) (ha : a ∈ t) :
        ∀ x ∈ congruenceSubgroup F I n, x ∈ congruenceSubgroup F (Ia a) (na a) := by
      intro x hx
      refine ⟨hx.1, fun v hv ↦ ?_⟩
      have hvI : v ∈ I := Finset.mem_biUnion.mpr ⟨a, ha, hv⟩
      have hle : na a v ≤ n v := Finset.le_sup (f := fun b ↦ na b v) ha
      exact (hx.2 v hvI).trans (exp_le_exp.mpr (by omega))
    have hopen_U (b : FiniteAdeleRing (𝓞 F) F) :
        IsOpen ((fun x ↦ b + x) '' (congruenceSubgroup F I n : Set _)) := by
      obtain ⟨K, -, hKo, hKeq, hKeq_coset⟩ :=
        exists_factorizableFiniteSet_eq_coset_congruenceSubgroup F b I n
      exact hKeq_coset ▸ isOpen_factorizableFiniteSet F hKo hKeq
    have hconst_U (b : FiniteAdeleRing (𝓞 F) F) (hb : b ∈ tsupport φ)
        {x : FiniteAdeleRing (𝓞 F) F} (hx : x ∈ congruenceSubgroup F I n) :
        φ (b + x) = φ b := by
      have hmem_cov := ht hb
      simp only [Set.mem_iUnion, exists_prop] at hmem_cov
      obtain ⟨a, ha, u, hu, rfl⟩ := hmem_cov
      have h1 : φ (a + u) = φ a := hna a u hu
      have h2 : φ (a + (u + x)) = φ a := hna a (u + x) (add_mem hu (hU_sub a ha x hx))
      rw [add_assoc, h2, h1]
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hcomp.elim_finite_subcover_image
      (c := fun b ↦ (fun x ↦ b + x) '' (congruenceSubgroup F I n : Set _))
      (fun b _ ↦ hopen_U b)
      (fun b hb ↦ Set.mem_biUnion hb ⟨0, zero_mem _, add_zero b⟩)
    let q : FiniteAdeleRing (𝓞 F) F → FiniteAdeleRing (𝓞 F) F ⧸ congruenceSubgroup F I n :=
      QuotientAddGroup.mk
    let classes : Finset (FiniteAdeleRing (𝓞 F) F ⧸ congruenceSubgroup F I n) :=
      hs_fin.toFinset.image q
    have hrep (c : FiniteAdeleRing (𝓞 F) F ⧸ congruenceSubgroup F I n) (hc : c ∈ classes) :
        ∃ b ∈ hs_fin.toFinset, q b = c := Finset.mem_image.mp hc
    choose rep hrep_mem hrep_eq using hrep
    have hdecomp : φ = ∑ c ∈ classes.attach,
        φ (rep c.1 c.2) •
          ((fun x ↦ rep c.1 c.2 + x) '' (congruenceSubgroup F I n : Set _)).indicator
            (fun _ ↦ (1 : ℂ)) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy : ∃ c : {c // c ∈ classes},
          y ∈ (fun x ↦ rep c.1 c.2 + x) '' (congruenceSubgroup F I n : Set _)
      · rcases hy with ⟨c₀, u, hu, hy_eq⟩
        have huniq : ∀ c ∈ classes.attach,
            c ≠ c₀ →
              y ∉ (fun x ↦ rep c.1 c.2 + x) '' (congruenceSubgroup F I n : Set _) := by
          intro c _ hne ⟨v, hv, hveq⟩
          apply hne
          apply Subtype.ext
          rw [← hrep_eq c.1 c.2, ← hrep_eq c₀.1 c₀.2]
          change (rep c.1 c.2 : FiniteAdeleRing (𝓞 F) F ⧸ congruenceSubgroup F I n) =
            (rep c₀.1 c₀.2 : FiniteAdeleRing (𝓞 F) F ⧸ congruenceSubgroup F I n)
          rw [QuotientAddGroup.eq]
          have hdiff : -rep c.1 c.2 + rep c₀.1 c₀.2 = v - u := by
            have h1 : rep c.1 c.2 + v = rep c₀.1 c₀.2 + u := hveq.trans hy_eq.symm
            calc -rep c.1 c.2 + rep c₀.1 c₀.2
                = -rep c.1 c.2 + ((rep c₀.1 c₀.2 + u) - u) := by abel
              _ = -rep c.1 c.2 + ((rep c.1 c.2 + v) - u) := by rw [← h1]
              _ = v - u := by abel
          rw [hdiff]
          exact sub_mem hv hu
        rw [Finset.sum_eq_single c₀
          (fun c hc hne ↦ by rw [Set.indicator_of_notMem (huniq c hc hne), mul_zero])
          (fun hnot ↦ absurd (Finset.mem_attach _ c₀) hnot)]
        have hy_mem : y ∈ (fun x ↦ rep c₀.1 c₀.2 + x) '' (congruenceSubgroup F I n : Set _) :=
          ⟨u, hu, hy_eq⟩
        rw [Set.indicator_of_mem hy_mem, mul_one, ← hy_eq]
        exact hconst_U (rep c₀.1 c₀.2) (hs_sub (hs_fin.mem_toFinset.mp (hrep_mem c₀.1 c₀.2))) hu
      · push Not at hy
        have hnot_tsupp : y ∉ tsupport φ := by
          intro hy_tsupp
          have hmem := hs_cov hy_tsupp
          simp only [Set.mem_iUnion, exists_prop] at hmem
          obtain ⟨b, hbs, u, hu, hbu⟩ := hmem
          have hqb : q b ∈ classes := Finset.mem_image_of_mem q (hs_fin.mem_toFinset.mpr hbs)
          have hsame : -rep (q b) hqb + b ∈ congruenceSubgroup F I n :=
            QuotientAddGroup.eq.mp (hrep_eq (q b) hqb)
          refine hy ⟨q b, hqb⟩ ⟨(-rep (q b) hqb + b) + u, add_mem hsame hu, ?_⟩
          calc rep (q b) hqb + (-rep (q b) hqb + b + u) = b + u := by abel
            _ = y := hbu
        rw [image_eq_zero_of_notMem_tsupport hnot_tsupp]
        symm
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [Set.indicator_of_notMem (hy c), mul_zero]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨K, hKc, hKo, hKeq, hKeq_coset⟩ :=
      exists_factorizableFiniteSet_eq_coset_congruenceSubgroup F (rep c.1 c.2) I n
    rw [← hKeq_coset]
    exact Submodule.subset_span ⟨K, hKc, hKo, hKeq, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨K, hKc, hKo, hKeq, rfl⟩
    exact factorizableFiniteIndicator_mem_localSchwartz F hKc hKo hKeq

/-! ### The adelic Schwartz--Bruhat space $\mathcal{S}(\mathbb{A}_F)$ -/

section AdelicSchwartz

attribute [local instance] Classical.propDecidable

/-- The pure tensor $f_\infty \otimes f_f : \mathbb{A}_F \to \mathbb{C}$ built from an archimedean
Schwartz function $f_\infty \in \mathcal{S}(\mathbb{A}_{F,\infty})$ and a finite-adelic
Schwartz--Bruhat function $f_f \in C_c^\infty(\mathbb{A}_{F,f})$. -/
def pureAdelicSchwartz
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (fFin : TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)) :
    AdeleRing (𝓞 F) F → ℂ :=
  fun x ↦ fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * fFin.1 x.2

@[simp]
theorem pureAdelicSchwartz_apply
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (fFin : TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)) (x : AdeleRing (𝓞 F) F) :
    pureAdelicSchwartz F fInf fFin x =
      fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * fFin.1 x.2 := by
  rfl

/-- A factorizable adelic Schwartz--Bruhat function
$f(x) = f_\infty(x_\infty) \prod_{v \in \Sigma_{F,f}} 1_{K_v}(x_v)$. -/
def factorizableAdelicSchwartz
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)) :
    AdeleRing (𝓞 F) F → ℂ :=
  fun x ↦ fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) *
    factorizableFiniteIndicator F K x.2

@[simp]
theorem factorizableAdelicSchwartz_apply
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)) (x : AdeleRing (𝓞 F) F) :
    factorizableAdelicSchwartz F fInf K x =
      fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) *
        factorizableFiniteIndicator F K x.2 := by
  rfl

/-- The **adelic Schwartz--Bruhat space** $\mathcal{S}(\mathbb{A}_F)$: the $\mathbb{C}$-linear
span of pure tensors $f_\infty \otimes f_f$ with $f_\infty \in \mathcal{S}(\mathbb{A}_{F,\infty})$
and $f_f \in C_c^\infty(\mathbb{A}_{F,f})$. -/
def adelicSchwartz : Submodule ℂ (AdeleRing (𝓞 F) F → ℂ) :=
  Submodule.span ℂ
    {g : AdeleRing (𝓞 F) F → ℂ |
      ∃ (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
        (fFin : TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)),
        g = pureAdelicSchwartz F fInf fFin}

/-- Every pure tensor $f_\infty \otimes f_f$ lies in $\mathcal{S}(\mathbb{A}_F)$. -/
theorem pureAdelicSchwartz_mem_adelicSchwartz
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (fFin : TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)) :
    pureAdelicSchwartz F fInf fFin ∈ adelicSchwartz F :=
  Submodule.subset_span ⟨fInf, fFin, rfl⟩

/-- Every factorizable function $f_\infty \otimes \prod_v 1_{K_v}$ with compact open local
factors equal to $\mathcal{O}_{F_v}$ cofinitely often lies in $\mathcal{S}(\mathbb{A}_F)$. -/
theorem factorizableAdelicSchwartz_mem_adelicSchwartz
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    (hKc : ∀ v, IsCompact (K v)) (hKo : ∀ v, IsOpen (K v))
    (hKeq : ∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :
    factorizableAdelicSchwartz F fInf K ∈ adelicSchwartz F :=
  pureAdelicSchwartz_mem_adelicSchwartz F fInf
    ⟨factorizableFiniteIndicator F K,
      factorizableFiniteIndicator_mem_localSchwartz F hKc hKo hKeq⟩

/-- Every adelic Schwartz--Bruhat function is a finite $\mathbb{C}$-linear combination of
factorizable functions $f_\infty \otimes \prod_v 1_{K_v}$ with compact open local factors
$K_v \subseteq F_v$ equal to $\mathcal{O}_{F_v}$ cofinitely often. -/
theorem adelicSchwartz_eq_span_factorizable :
    adelicSchwartz F =
      Submodule.span ℂ
        {g : AdeleRing (𝓞 F) F → ℂ |
          ∃ (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
            (K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)),
            (∀ v, IsCompact (K v)) ∧ (∀ v, IsOpen (K v)) ∧
            (∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) ∧
            g = factorizableAdelicSchwartz F fInf K} := by
  let S : Submodule ℂ (AdeleRing (𝓞 F) F → ℂ) :=
    Submodule.span ℂ
      {g : AdeleRing (𝓞 F) F → ℂ |
        ∃ (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
          (K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)),
          (∀ v, IsCompact (K v)) ∧ (∀ v, IsOpen (K v)) ∧
          (∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) ∧
          g = factorizableAdelicSchwartz F fInf K}
  change adelicSchwartz F = S
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨fInf, ⟨φ, hφ⟩, rfl⟩
    rw [localSchwartz_eq_span_factorizableFiniteIndicator F] at hφ
    refine Submodule.span_induction
      (p := fun ψ _ ↦ (fun x : AdeleRing (𝓞 F) F ↦
          fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * ψ x.2) ∈ S)
      ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨K, hKc, hKo, hKeq, rfl⟩
      exact Submodule.subset_span ⟨fInf, K, hKc, hKo, hKeq, rfl⟩
    · have hzero : (fun x : AdeleRing (𝓞 F) F ↦
          fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) *
            (0 : FiniteAdeleRing (𝓞 F) F → ℂ) x.2) = 0 := by
        ext x; simp
      rw [hzero]
      exact Submodule.zero_mem S
    · intro ψ₁ ψ₂ _ _ h₁ h₂
      have hadd : (fun x : AdeleRing (𝓞 F) F ↦
          fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * (ψ₁ + ψ₂) x.2) =
          (fun x : AdeleRing (𝓞 F) F ↦
            fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * ψ₁ x.2) +
          (fun x : AdeleRing (𝓞 F) F ↦
            fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * ψ₂ x.2) := by
        ext x; simp [mul_add]
      rw [hadd]
      exact Submodule.add_mem S h₁ h₂
    · intro c ψ _ hψ
      have hsmul : (fun x : AdeleRing (𝓞 F) F ↦
          fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * (c • ψ) x.2) =
          c • (fun x : AdeleRing (𝓞 F) F ↦
            fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * ψ x.2) := by
        ext x; simp [mul_left_comm]
      rw [hsmul]
      exact Submodule.smul_mem S c hψ
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨fInf, K, hKc, hKo, hKeq, rfl⟩
    exact factorizableAdelicSchwartz_mem_adelicSchwartz F fInf hKc hKo hKeq

/-- Induction principle for predicates on $\mathcal{S}(\mathbb{A}_F)$ via factorizable generators
$f_\infty \otimes \prod_v 1_{K_v}$. -/
theorem adelicSchwartz_induction {P : (AdeleRing (𝓞 F) F → ℂ) → Prop}
    (hfac : ∀ (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
      (K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)),
      (∀ v, IsCompact (K v)) → (∀ v, IsOpen (K v)) →
      (∀ᶠ v in cofinite, K v = (v.adicCompletionIntegers F : Set (v.adicCompletion F))) →
      P (factorizableAdelicSchwartz F fInf K))
    (hzero : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (c : ℂ) f, P f → P (c • f))
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ adelicSchwartz F) : P f := by
  rw [adelicSchwartz_eq_span_factorizable F] at hf
  refine Submodule.span_induction (p := fun g _ ↦ P g) ?_ hzero
    (fun _ _ _ _ hf hg ↦ hadd _ _ hf hg) (fun c _ _ hf ↦ hsmul c _ hf) hf
  rintro _ ⟨fInf, K, hKc, hKo, hKeq, rfl⟩
  exact hfac fInf K hKc hKo hKeq

/-- Every adelic Schwartz--Bruhat function is continuous on $\mathbb{A}_F$. -/
theorem continuous_of_mem_adelicSchwartz {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ adelicSchwartz F) :
    Continuous f := by
  refine Submodule.span_induction (p := fun g _ ↦ Continuous g) ?_ continuous_const
    (fun _ _ _ _ h₁ h₂ ↦ h₁.add h₂) (fun c _ _ h ↦ continuous_const.smul h) hf
  rintro _ ⟨fInf, ⟨φ, hφ⟩, rfl⟩
  have h1 : Continuous fun x : AdeleRing (𝓞 F) F ↦
      fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) :=
    fInf.continuous.comp ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp continuous_fst)
  have h2 : Continuous fun x : AdeleRing (𝓞 F) F ↦ φ x.2 := hφ.1.continuous.comp continuous_snd
  exact h1.mul h2

/-! ### Closure under $\mathrm{GL}_1(\mathbb{A}_F)$-scaling and $\mathbb{A}_F$-translation -/

/-- Left multiplication by an infinite idele $g_\infty \in \mathrm{GL}_1(\mathbb{A}_{F,\infty})$
induces an $\mathbb{R}$-linear homeomorphism of `mixedEmbedding.mixedSpace F`. -/
def mulLeftMixedEquiv (g : (InfiniteAdeleRing F)ˣ) :
    mixedEmbedding.mixedSpace F ≃L[ℝ] mixedEmbedding.mixedSpace F := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let a := e (g : InfiniteAdeleRing F)
  let ainv := e ((g⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F)
  have ha_mul : a * ainv = 1 := by
    change e (g : InfiniteAdeleRing F) *
        e ((g⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) = 1
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hainv_mul : ainv * a = 1 := by
    change e ((g⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) *
        e (g : InfiniteAdeleRing F) = 1
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  refine ContinuousLinearEquiv.mk
    { toFun := fun y ↦ a * y
      map_add' := fun x y ↦ mul_add a x y
      map_smul' := fun r y ↦ by
        simp only [RingHom.id_apply]
        exact Algebra.mul_smul_comm r a y
      invFun := fun y ↦ ainv * y
      left_inv := fun y ↦ by dsimp only; rw [← mul_assoc, hainv_mul, one_mul]
      right_inv := fun y ↦ by dsimp only; rw [← mul_assoc, ha_mul, one_mul] }
    (continuous_const.mul continuous_id)
    (continuous_const.mul continuous_id)

/-- Affine transformation $y \mapsto g_\infty y + b_\infty$ preserves the Schwartz space
$\mathcal{S}(\mathbb{A}_{F,\infty})$. -/
theorem exists_schwartz_comp_mul_add
    (fInf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (g : (InfiniteAdeleRing F)ˣ) (b : mixedEmbedding.mixedSpace F) :
    ∃ fInf' : 𝓢(mixedEmbedding.mixedSpace F, ℂ),
      ∀ y : mixedEmbedding.mixedSpace F,
        fInf' y =
          fInf (InfiniteAdeleRing.ringEquiv_mixedSpace F (g : InfiniteAdeleRing F) * y + b) := by
  let L := mulLeftMixedEquiv F g
  have hT : (fun y : mixedEmbedding.mixedSpace F ↦ L y + b).HasTemperateGrowth :=
    L.toContinuousLinearMap.hasTemperateGrowth.add (Function.HasTemperateGrowth.const b)
  let K : ℝ := ‖L.symm.toContinuousLinearMap‖ + 1
  have hupper : ∀ y : mixedEmbedding.mixedSpace F,
      ‖y‖ ≤ (K * (1 + ‖b‖)) * (1 + ‖L y + b‖) ^ (1 : ℕ) := by
    intro y
    have h1 : ‖y‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L y‖ := by
      have h := L.symm.toContinuousLinearMap.le_opNorm (L y)
      rwa [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h
    have h2 : ‖L y‖ ≤ ‖L y + b‖ + ‖b‖ := by
      have := norm_sub_le (L y + b) b
      simpa only [add_sub_cancel_right] using this
    have h3 : ‖L y‖ ≤ (1 + ‖b‖) * (1 + ‖L y + b‖) := by
      nlinarith [norm_nonneg (L y + b), norm_nonneg b]
    have h4 : ‖L.symm.toContinuousLinearMap‖ ≤ K := by dsimp [K]; linarith
    have h5 : 0 ≤ (1 + ‖b‖) * (1 + ‖L y + b‖) := by positivity
    rw [pow_one]
    calc ‖y‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ((1 + ‖b‖) * (1 + ‖L y + b‖)) :=
          h1.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      _ ≤ K * ((1 + ‖b‖) * (1 + ‖L y + b‖)) := mul_le_mul_of_nonneg_right h4 h5
      _ = (K * (1 + ‖b‖)) * (1 + ‖L y + b‖) := by ring
  refine ⟨SchwartzMap.compCLM ℂ hT ⟨1, K * (1 + ‖b‖), hupper⟩ fInf, fun y ↦ ?_⟩
  rfl

/-- The adelic Schwartz--Bruhat space $\mathcal{S}(\mathbb{A}_F)$ is invariant under affine
actions $y \mapsto g(y + x)$ for $(g, x) \in \mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$. -/
theorem adelicSchwartz_comp_mul_add_mem {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ adelicSchwartz F)
    (g : IdeleGroup (𝓞 F) F) (x : AdeleRing (𝓞 F) F) :
    (fun y : AdeleRing (𝓞 F) F ↦ f ((g : AdeleRing (𝓞 F) F) * (y + x))) ∈ adelicSchwartz F := by
  refine Submodule.span_induction
    (p := fun h _ ↦ (fun y : AdeleRing (𝓞 F) F ↦
      h ((g : AdeleRing (𝓞 F) F) * (y + x))) ∈ adelicSchwartz F)
    ?_ (by exact Submodule.zero_mem (adelicSchwartz F))
    (fun h₁ h₂ _ _ hh₁ hh₂ ↦ by
      have : (fun y : AdeleRing (𝓞 F) F ↦ (h₁ + h₂) ((g : AdeleRing (𝓞 F) F) * (y + x))) =
          (fun y : AdeleRing (𝓞 F) F ↦ h₁ ((g : AdeleRing (𝓞 F) F) * (y + x))) +
          (fun y : AdeleRing (𝓞 F) F ↦ h₂ ((g : AdeleRing (𝓞 F) F) * (y + x))) := rfl
      rw [this]
      exact Submodule.add_mem _ hh₁ hh₂)
    (fun c h _ hh ↦ by
      have : (fun y : AdeleRing (𝓞 F) F ↦ (c • h) ((g : AdeleRing (𝓞 F) F) * (y + x))) =
          c • (fun y : AdeleRing (𝓞 F) F ↦ h ((g : AdeleRing (𝓞 F) F) * (y + x))) := rfl
      rw [this]
      exact Submodule.smul_mem _ c hh)
    hf
  rintro _ ⟨fInf, ⟨φ, hφ⟩, rfl⟩
  let gInf : (InfiniteAdeleRing F)ˣ :=
    Units.map (MonoidHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) g
  let gFin : (FiniteAdeleRing (𝓞 F) F)ˣ :=
    Units.map (MonoidHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) g
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  obtain ⟨fInf', hfInf'⟩ :=
    exists_schwartz_comp_mul_add F fInf gInf (e ((gInf : InfiniteAdeleRing F) * x.1))
  let h_mul : FiniteAdeleRing (𝓞 F) F ≃ₜ FiniteAdeleRing (𝓞 F) F :=
    { toFun := fun z ↦ (gFin : FiniteAdeleRing (𝓞 F) F) * z
      invFun := fun z ↦ ((gFin⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) * z
      left_inv := fun z ↦ by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun z ↦ by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  let h_f : FiniteAdeleRing (𝓞 F) F ≃ₜ FiniteAdeleRing (𝓞 F) F :=
    (Homeomorph.addRight x.2).trans h_mul
  have hφ' : (φ ∘ h_f) ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F) :=
    TauCeti.localSchwartz_comp_homeomorph hφ h_f
  have heq : (fun y : AdeleRing (𝓞 F) F ↦
      pureAdelicSchwartz F fInf ⟨φ, hφ⟩ ((g : AdeleRing (𝓞 F) F) * (y + x))) =
      pureAdelicSchwartz F fInf' ⟨φ ∘ h_f, hφ'⟩ := by
    ext y
    simp only [pureAdelicSchwartz_apply, Function.comp_apply, hfInf']
    have h1 : ((g : AdeleRing (𝓞 F) F) * (y + x)).1 = (gInf : InfiniteAdeleRing F) * (y.1 + x.1) :=
      rfl
    have h2 : ((g : AdeleRing (𝓞 F) F) * (y + x)).2 = h_f y.2 := rfl
    rw [h1, h2, mul_add, map_add, map_mul]
  rw [heq]
  exact pureAdelicSchwartz_mem_adelicSchwartz F fInf' ⟨φ ∘ h_f, hφ'⟩

/-! ### Canonical example: the standard adelic Gaussian -/

/-- The standard adelic Gaussian $f_{\mathrm{gauss}}(x) = e^{-\pi \|x_\infty\|^2} \cdot
1_{\widehat{\mathcal{O}}_F}(x_f)$ on $\mathbb{A}_F$. -/
def adelicGaussian : AdeleRing (𝓞 F) F → ℂ :=
  factorizableAdelicSchwartz F
    (TauCeti.LFunctions.archGaussianSchwartz (K := F) 1 (fun _ ↦ one_pos))
    (fun v ↦ (v.adicCompletionIntegers F : Set (v.adicCompletion F)))

/-- The standard adelic Gaussian belongs to $\mathcal{S}(\mathbb{A}_F)$. -/
theorem adelicGaussian_mem_adelicSchwartz : adelicGaussian F ∈ adelicSchwartz F :=
  factorizableAdelicSchwartz_mem_adelicSchwartz F _
    (fun v ↦ by
      have himg : ((↑) : v.adicCompletionIntegers F → v.adicCompletion F) '' Set.univ =
          (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
        ext x
        simp
      rw [← himg]
      exact isCompact_univ.image continuous_subtype_val)
    (fun _ ↦ Valued.isOpen_valuationSubring _)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Pointwise evaluation formula for `adelicGaussian`. -/
theorem adelicGaussian_apply (x : AdeleRing (𝓞 F) F) :
    adelicGaussian F x =
      TauCeti.LFunctions.archGaussian (1 : mixedEmbedding.realSpace F)
          (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) *
        (integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)).indicator (fun _ ↦ (1 : ℂ))
          x.2 := by
  simp only [adelicGaussian, factorizableAdelicSchwartz_apply,
    TauCeti.LFunctions.archGaussianSchwartz_apply, factorizableFiniteIndicator]
  congr 1
  have hset : factorizableFiniteSet F
      (fun v ↦ (v.adicCompletionIntegers F : Set (v.adicCompletion F))) =
      (integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) := by
    ext a
    simp [factorizableFiniteSet, mem_integralAdeles]
  rw [hset]

/-- Pointwise norm bound `‖factorizableFiniteIndicator F K a‖ ≤ 1`. -/
theorem norm_factorizableFiniteIndicator_le_one
    (K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F))
    (a : FiniteAdeleRing (𝓞 F) F) :
    ‖factorizableFiniteIndicator F K a‖ ≤ 1 := by
  by_cases ha : ∀ v, a v ∈ K v
  · rw [factorizableFiniteIndicator_apply_of_mem F ha, norm_one]
  · rw [factorizableFiniteIndicator_apply_of_notMem F ha, norm_zero]
    exact zero_le_one

/-- `factorizableFiniteIndicator F K a ≠ 0` iff `a` belongs to the factorizable set
$\prod_v K_v$. -/
@[simp]
theorem factorizableFiniteIndicator_ne_zero_iff
    {K : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F)}
    {a : FiniteAdeleRing (𝓞 F) F} :
    factorizableFiniteIndicator F K a ≠ 0 ↔ ∀ v, a v ∈ K v := by
  by_cases ha : ∀ v, a v ∈ K v
  · simp [factorizableFiniteIndicator_apply_of_mem F ha, ha]
  · simp [factorizableFiniteIndicator_apply_of_notMem F ha, ha]

/-- The standard adelic Gaussian is continuous on $\mathbb{A}_F$. -/
@[continuity, fun_prop]
theorem continuous_adelicGaussian : Continuous (adelicGaussian F) :=
  continuous_of_mem_adelicSchwartz F (adelicGaussian_mem_adelicSchwartz F)

/-- Evaluation of `adelicGaussian` along the diagonal image of $F \subset \mathbb{A}_F$. -/
theorem adelicGaussian_algebraMap (ξ : F) :
    adelicGaussian F (algebraMap F (AdeleRing (𝓞 F) F) ξ) =
      if ξ ∈ (algebraMap (𝓞 F) F).range then
        TauCeti.LFunctions.archGaussian (1 : mixedEmbedding.realSpace F) (mixedEmbedding F ξ)
      else 0 := by
  rw [adelicGaussian_apply]
  have h1 : InfiniteAdeleRing.ringEquiv_mixedSpace F (algebraMap F (AdeleRing (𝓞 F) F) ξ).1 =
      mixedEmbedding F ξ :=
    (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp F).symm
  have h2 : (algebraMap F (AdeleRing (𝓞 F) F) ξ).2 =
      algebraMap F (FiniteAdeleRing (𝓞 F) F) ξ := rfl
  rw [h1, h2]
  by_cases hξ : ξ ∈ (algebraMap (𝓞 F) F).range
  · simp only [hξ, ↓reduceIte, Set.indicator_of_mem ((algebraMap_mem_integralAdeles_iff ξ).mpr hξ),
      mul_one]
  · have hnot : algebraMap F (FiniteAdeleRing (𝓞 F) F) ξ ∉
        (integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) := by
      rw [SetLike.mem_coe, algebraMap_mem_integralAdeles_iff]
      exact hξ
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ, Set.indicator_of_notMem hnot, mul_zero]

end AdelicSchwartz

end NumberField.AdelicTheta
