module

public import PaperLib.Probability.Combinatorics.RandomSimplicialComplex.SubcomplexDensity
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Costa–Farber–Kappeler Subcomplex Containment Threshold Theorem

This module proves the sharp two-sided subcomplex containment threshold theorem for the
Linial–Meshulam random `d`-complex `G(Δ_n^{(d)}, p_n)` in general dimension `d ≥ 1`:

- **Subcritical `0`-statement (`tendsto_measureReal_embedsInto_zero_of_isLittleO`)**: if
  `(fun n ↦ (p n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ)))`,
  then `(linialMeshulamMeasure (Fin n) d (p n)).real {Y | EmbedsInto S Y} → 0` as `n → ∞`, proved
  by selecting a pure `d`-dimensional subcomplex `S' ≤ S` attaining `minSubcomplexDensity d S` and
  applying a union bound over active-vertex embeddings `S'.vertices ↪ Fin n`.
- **Supercritical `1`-statement (`tendsto_measureReal_embedsInto_one_of_isLittleO`)**: if
  `(fun n ↦ (n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ))) =o[Filter.atTop] (fun n ↦ (p n : ℝ))`,
  then `(linialMeshulamMeasure (Fin n) d (p n)).real {Y | EmbedsInto S Y} → 1` as `n → ∞`, proved
  by the Paley–Zygmund / Chebyshev variance ratio bound on the copy-counting variable
  `Z(Y) = ∑_{φ : W ↪ Fin n} 1_{embeddedComplex S φ ≤ Y}` stratified by nonempty `d`-simplex
  overlap subsets `T ⊆ Fd`.

## Main declarations

- Subcritical containment threshold (`0`-statement):
`PaperLib.AbstractSimplicialComplex.LinialMeshulam.tendsto_measureReal_embedsInto_zero_of_isLittleO`
- Supercritical containment threshold (`1`-statement):
`PaperLib.AbstractSimplicialComplex.LinialMeshulam.tendsto_measureReal_embedsInto_one_of_isLittleO`

## References

* N. Linial and R. Meshulam, *Homological connectivity of random 2-complexes*, Combinatorica
  26 (2006), 475–487.
* E. Babson, C. Hoffman, and M. Kahle, *The fundamental group of random 2-complexes*,
  J. Amer. Math. Soc. 24 (2011), 1–28.
* A. Costa and M. Farber, *Large random simplicial complexes, I*,
  J. Topol. Anal. 8 (2016), 399–429.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped PaperLib.AbstractSimplicialComplex.LinialMeshulam
open scoped Asymptotics ENNReal Finset ProbabilityTheory

namespace PaperLib.AbstractSimplicialComplex.LinialMeshulam

section ContainmentThreshold

private lemma pow_le_two_pow_mul_descFactorial (n : ℕ) :
    ∀ k : ℕ, 2 * k ≤ n → n ^ k ≤ 2 ^ k * n.descFactorial k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := pow_le_two_pow_mul_descFactorial n k (by omega)
    have hfac : n ≤ 2 * (n - k) := by omega
    calc n ^ (k + 1)
        = n * n ^ k := by rw [pow_succ']
      _ ≤ (2 * (n - k)) * (2 ^ k * n.descFactorial k) := Nat.mul_le_mul hfac ih
      _ = 2 ^ (k + 1) * ((n - k) * n.descFactorial k) := by rw [pow_succ']; ring
      _ = 2 ^ (k + 1) * n.descFactorial (k + 1) := by rw [Nat.descFactorial_succ]

private lemma fintypeCard_activeVertices {α : Type*} (K : PreAbstractSimplicialComplex α)
    [Fintype {v : α // ({v} : Finset α) ∈ K}] :
    Fintype.card {v : α // ({v} : Finset α) ∈ K} = K.faceCount 0 := by
  rw [← Nat.card_eq_fintype_card, ← ncard_activeVertices_eq_faceCount_zero K]
  exact Nat.card_coe_set_eq {v : α | ({v} : Finset α) ∈ K}

private lemma filter_tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha0 : Filter.Tendsto (f a) Filter.atTop (nhds 0) := hf a (Finset.mem_insert_self a t)
    have ht0 : Filter.Tendsto (fun n ↦ ∑ i ∈ t, f i n) Filter.atTop (nhds 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := ha0.add ht0
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ (Finset.sum_insert ha).symm

/-- **Costa–Farber–Kappeler containment threshold theorem (subcritical `0`-statement)**:
for `1 ≤ d` and any finite simplicial precomplex `S` with face cardinalities at most `d + 1` and
`0 < S.faceCount d`, if `(fun n ↦ (p n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-μ̃_d(S)))`,
then `(linialMeshulamMeasure (Fin n) d (p n)).real {Y | EmbedsInto S Y} → 0` as `n → ∞`. -/
theorem tendsto_measureReal_embedsInto_zero_of_isLittleO {α : Type*} {d : ℕ} (hd : 1 ≤ d)
    {S : PreAbstractSimplicialComplex α} (hS : S.faces.Finite)
    (hcard : ∀ σ ∈ S, σ.card ≤ d + 1) (hpos : 0 < S.faceCount d)
    {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ)))) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (linialMeshulamMeasure (Fin n) d (p n)).real
          {Y : AbstractSimplicialComplex (Fin n) |
            EmbedsInto S Y.toPreAbstractSimplicialComplex})
      Filter.atTop (nhds 0) := by
  obtain ⟨S', hS'_le, _, hS'_pos, hS'_eq⟩ :=
    exists_le_densityRatio_eq_minSubcomplexDensity hS hpos
  have hS'_fin : S'.faces.Finite := hS.subset hS'_le
  have hS'_card : ∀ σ ∈ S', σ.card ≤ d + 1 := fun σ hσ ↦ hcard σ (hS'_le hσ)
  set v' := S'.faceCount 0
  set f' := S'.faceCount d
  have : Finite {v : α // ({v} : Finset α) ∈ S'} := finite_activeVertices_of_finite_faces hS'_fin
  let _ : Fintype {v : α // ({v} : Finset α) ∈ S'} := Fintype.ofFinite _
  have hcard_V' : Fintype.card {v : α // ({v} : Finset α) ∈ S'} = v' :=
    fintypeCard_activeVertices S'
  have hratio_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ)))
      Filter.atTop (nhds 0) := hp.tendsto_div_nhds_zero
  have hpow_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ ((p n : ℝ) / (n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ))) ^ f')
      Filter.atTop (nhds 0) := by
    simpa [zero_pow hS'_pos.ne'] using hratio_tendsto.pow f'
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hpow_tendsto
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩
  let μn := linialMeshulamMeasure (Fin n) d (p n)
  have hmono_S : μn.real {Y : AbstractSimplicialComplex (Fin n) |
      EmbedsInto S Y.toPreAbstractSimplicialComplex} ≤
      μn.real {Y : AbstractSimplicialComplex (Fin n) |
        EmbedsInto S' Y.toPreAbstractSimplicialComplex} :=
    measureReal_mono (fun _ hY ↦ hY.of_le_left hS'_le) (measure_ne_top _ _)
  have hunion : {Y : AbstractSimplicialComplex (Fin n) |
      EmbedsInto S' Y.toPreAbstractSimplicialComplex} =
      ⋃ φ ∈ (Finset.univ : Finset ({v : α // ({v} : Finset α) ∈ S'} ↪ Fin n)),
        {Y : AbstractSimplicialComplex (Fin n) |
          embeddedComplex S' φ ≤ Y.toPreAbstractSimplicialComplex} := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      embedsInto_iff_exists_embedsVia, embedsVia_iff_embeddedComplex_le]
  have hub : μn.real {Y : AbstractSimplicialComplex (Fin n) |
      EmbedsInto S' Y.toPreAbstractSimplicialComplex} ≤
      (n : ℝ) ^ v' * (p n : ℝ) ^ f' := by
    rw [hunion]
    calc μn.real (⋃ φ ∈ (Finset.univ : Finset ({v : α // ({v} : Finset α) ∈ S'} ↪ Fin n)),
          {Y : AbstractSimplicialComplex (Fin n) |
            embeddedComplex S' φ ≤ Y.toPreAbstractSimplicialComplex})
        ≤ ∑ φ ∈ (Finset.univ : Finset ({v : α // ({v} : Finset α) ∈ S'} ↪ Fin n)),
            μn.real {Y : AbstractSimplicialComplex (Fin n) |
              embeddedComplex S' φ ≤ Y.toPreAbstractSimplicialComplex} :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _φ ∈ (Finset.univ : Finset ({v : α // ({v} : Finset α) ∈ S'} ↪ Fin n)),
            (p n : ℝ) ^ f' := by
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          rw [linialMeshulamMeasure_real_le hd (p n)
            (finite_faces_embeddedComplex hS'_fin φ)
            (fun τ hτ ↦ card_le_of_mem_embeddedComplex hS'_card φ hτ),
            faceCount_embeddedComplex]
      _ = (n.descFactorial v' : ℝ) * (p n : ℝ) ^ f' := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
            hcard_V', nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ v' * (p n : ℝ) ^ f' := by
          have hdesc_le : (n.descFactorial v' : ℝ) ≤ (n : ℝ) ^ v' := by
            exact_mod_cast Nat.descFactorial_le_pow n v'
          exact mul_le_mul_of_nonneg_right hdesc_le (pow_nonneg (p n).2.1 f')
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hmu_eq : (minSubcomplexDensity d S : ℝ) * (f' : ℝ) = (v' : ℝ) := by
    have hf'_ne : (f' : ℝ) ≠ 0 := by exact_mod_cast hS'_pos.ne'
    rw [← hS'_eq, densityRatio_def]
    push_cast
    exact div_mul_cancel₀ _ hf'_ne
  have halg : (n : ℝ) ^ v' * (p n : ℝ) ^ f' =
      ((p n : ℝ) / (n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ))) ^ f' := by
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) f', ← Real.rpow_mul hn_pos.le,
      neg_mul, hmu_eq, Real.rpow_neg hn_pos.le, Real.rpow_natCast, div_inv_eq_mul, mul_comm]
  exact (hmono_S.trans hub).trans_eq halg

private lemma faceCount_sup_embeddedComplex_eq {α : Type*} {d n : ℕ}
    {S : PreAbstractSimplicialComplex α}
    (φ ψ : {v : α // ({v} : Finset α) ∈ S} ↪ Fin n)
    {Fd : Finset (Finset {v : α // ({v} : Finset α) ∈ S})}
    (hFd : ∀ σ, σ ∈ Fd ↔ σ.map (Function.Embedding.subtype _) ∈ S ∧ σ.card = d + 1) :
    (embeddedComplex S φ ⊔ embeddedComplex S ψ).faceCount d =
      2 * S.faceCount d -
        (by classical exact #(Fd.filter fun τ ↦ τ.map ψ ∈ Fd.image (fun σ ↦ σ.map φ))) := by
  classical
  let Imφ : Finset (Finset (Fin n)) := Fd.image (fun σ ↦ σ.map φ)
  let Imψ : Finset (Finset (Fin n)) := Fd.image (fun σ ↦ σ.map ψ)
  have hmem_im : ∀ (χ : {v : α // ({v} : Finset α) ∈ S} ↪ Fin n) (ρ : Finset (Fin n)),
      ρ ∈ embeddedComplex S χ ∧ ρ.card = d + 1 ↔ ρ ∈ Fd.image (fun σ ↦ σ.map χ) := by
    intro χ ρ
    simp only [mem_embeddedComplex, Finset.mem_image, hFd]
    constructor
    · rintro ⟨⟨σ, hσS, rfl⟩, hc⟩
      rw [Finset.card_map] at hc
      exact ⟨σ, ⟨hσS, hc⟩, rfl⟩
    · rintro ⟨σ, ⟨hσS, hc⟩, rfl⟩
      exact ⟨⟨σ, hσS, rfl⟩, by rw [Finset.card_map, hc]⟩
  have hset_sup : {ρ : Finset (Fin n) |
      ρ ∈ (embeddedComplex S φ ⊔ embeddedComplex S ψ) ∧ ρ.card = d + 1} =
      ((Imφ ∪ Imψ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    ext ρ
    simp only [Set.mem_ofPred_eq, PreAbstractSimplicialComplex.mem_sup, Finset.mem_coe,
      Finset.mem_union]
    rw [or_and_right]
    exact or_congr (hmem_im φ ρ) (hmem_im ψ ρ)
  have hcard_Fd : #Fd = S.faceCount d := by
    rw [← faceCount_embeddedComplex S φ d, PreAbstractSimplicialComplex.faceCount_def]
    have heq : {ρ : Finset (Fin n) | ρ ∈ embeddedComplex S φ ∧ ρ.card = d + 1} =
        (Imφ : Set (Finset (Fin n))) := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Imφ]
      exact hmem_im φ ρ
    rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ (Finset.map_injective φ)]
  have hcard_Imφ : #Imφ = S.faceCount d := by
    rw [Finset.card_image_of_injective _ (Finset.map_injective φ), hcard_Fd]
  have hcard_Imψ : #Imψ = S.faceCount d := by
    rw [Finset.card_image_of_injective _ (Finset.map_injective ψ), hcard_Fd]
  have hcard_inter : #(Imφ ∩ Imψ) = #(Fd.filter fun τ ↦ τ.map ψ ∈ Imφ) := by
    have heq : Imφ ∩ Imψ = (Fd.filter fun τ ↦ τ.map ψ ∈ Imφ).image (fun τ ↦ τ.map ψ) := by
      ext ρ
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Imψ]
      constructor
      · rintro ⟨h1, τ, hτFd, rfl⟩
        exact ⟨τ, ⟨hτFd, h1⟩, rfl⟩
      · rintro ⟨τ, ⟨hτFd, h1⟩, rfl⟩
        exact ⟨h1, τ, hτFd, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (Finset.map_injective ψ)]
  have hunion : #(Imφ ∪ Imψ) + #(Imφ ∩ Imψ) = 2 * S.faceCount d := by
    rw [Finset.card_union_add_card_inter, hcard_Imφ, hcard_Imψ, two_mul]
  rw [PreAbstractSimplicialComplex.faceCount_def, hset_sup, Set.ncard_coe_finset]
  rw [hcard_inter] at hunion
  exact Nat.eq_sub_of_add_eq hunion

private lemma card_simplex_overlap_pairs_le {W : Type*} [Fintype W]
    (n : ℕ) (U : Finset W)
    {P : ((W ↪ Fin n) × (W ↪ Fin n)) → Prop} [DecidablePred P]
    (hU : ∀ q : (W ↪ Fin n) × (W ↪ Fin n), P q →
      ∀ u ∈ U, q.2 u ∈ (by classical exact Finset.univ.image q.1)) :
    #((Finset.univ : Finset ((W ↪ Fin n) × (W ↪ Fin n))).filter P) ≤
      (Fintype.card W) ^ (Fintype.card W) *
        n ^ (2 * Fintype.card W - #U) := by
  classical
  set v := Fintype.card W
  let F := (Finset.univ : Finset ((W ↪ Fin n) × (W ↪ Fin n))).filter P
  have hmatch : ∀ (q : {q // q ∈ F}) (u : U), ∃ w : W, q.1.1 w = q.1.2 u.1 := by
    intro q u
    have hmem := hU q.1 (Finset.mem_filter.mp q.2).2 u.1 u.2
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
    exact ⟨w, hw⟩
  let gOf : {q // q ∈ F} → (U → W) := fun q u ↦ Classical.choose (hmatch q u)
  have hgOf_spec : ∀ (q : {q // q ∈ F}) (u : U), q.1.1 (gOf q u) = q.1.2 u.1 :=
    fun q u ↦ Classical.choose_spec (hmatch q u)
  have hcard_compl : Fintype.card {w : W // w ∉ U} = v - #U := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ : Finset W).filter (fun w ↦ w ∉ U) = Finset.univ \ U := by
      ext w; simp
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
  let eCompl : {w : W // w ∉ U} ≃ Fin (v - #U) := Fintype.equivFinOfCardEq hcard_compl
  let Φ : {q // q ∈ F} → (W → Fin n) × (U → W) × (Fin (v - #U) → Fin n) :=
    fun q ↦ (q.1.1, gOf q, fun i ↦ q.1.2 (eCompl.symm i).1)
  have hΦ_inj : Function.Injective Φ := by
    intro q₁ q₂ hΦ
    have h1 : (q₁.1.1 : W → Fin n) = (q₂.1.1 : W → Fin n) := congrArg Prod.fst hΦ
    have h2 : gOf q₁ = gOf q₂ := congrArg (fun t ↦ t.2.1) hΦ
    have h3 : (fun i ↦ q₁.1.2 (eCompl.symm i).1) = (fun i ↦ q₂.1.2 (eCompl.symm i).1) :=
      congrArg (fun t ↦ t.2.2) hΦ
    apply Subtype.ext
    apply Prod.ext (DFunLike.ext' h1)
    apply DFunLike.ext
    intro w
    by_cases hw : w ∈ U
    · rw [← hgOf_spec q₁ ⟨w, hw⟩, ← hgOf_spec q₂ ⟨w, hw⟩, h2]
      exact congr_fun h1 _
    · have hval := congr_fun h3 (eCompl ⟨w, hw⟩)
      simpa only [Equiv.symm_apply_apply] using hval
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have hU_le : #U ≤ v := U.card_le_univ
  have hvpow : v ^ #U ≤ v ^ v := by
    by_cases hv0 : v = 0
    · have hU0 : #U = 0 := by omega
      simp [hv0, hU0]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hv0) hU_le
  calc #F ≤ n ^ v * (v ^ #U * n ^ (v - #U)) := hcard
    _ ≤ n ^ v * (v ^ v * n ^ (v - #U)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hvpow)
    _ = v ^ v * (n ^ v * n ^ (v - #U)) := by ring
    _ = v ^ v * n ^ (2 * v - #U) := by
        rw [← pow_add, show v + (v - #U) = 2 * v - #U by omega]

/-- Abstract variance-sum bound by fiberwise overlap classes for finite indicator sums whose
singletons have equal probability `q ^ f` and whose intersections have probability
`q ^ (2 * f - #(ov (i, j)))`. -/
private lemma variance_indicator_sum_le_fiberwise {Ω J α : Type*} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : J → Set Ω} (hmA : ∀ i ∈ (Finset.univ : Finset J), MeasurableSet (A i))
    {q : ℝ} (hq0 : 0 ≤ q) {f : ℕ} (hf_pos : 0 < f)
    {Fd : Finset α} (hFd_card : #Fd = f)
    {ov : J × J → Finset α} (hov_sub : ∀ x, ov x ⊆ Fd)
    (hov_diag : ∀ i : J, ov (i, i) = Fd)
    (hprob1 : ∀ i : J, μ.real (A i) = q ^ f)
    (hprob2 : ∀ i j : J, μ.real (A i ∩ A j) = q ^ (2 * f - #(ov (i, j)))) :
    Var[fun ω ↦ ∑ i ∈ (Finset.univ : Finset J), (A i).indicator (1 : Ω → ℝ) ω; μ] ≤
      ∑ T ∈ Fd.powerset.filter Finset.Nonempty,
        (#((Finset.univ : Finset (J × J)).filter fun x ↦ ov x = T) : ℝ) *
          q ^ (2 * f - #T) := by
  classical
  rw [ProbabilityTheory.variance_sum_indicator_one_eq (P := μ) Finset.univ hmA]
  let g : J × J → ℝ := fun x ↦
    if (ov x).Nonempty then q ^ (2 * f - #(ov x)) else 0
  have hdiag_le : ∑ i : J, μ.real (A i) * (1 - μ.real (A i)) ≤ ∑ i : J, g (i, i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hne : Fd.Nonempty := Finset.card_pos.mp (by omega : 0 < #Fd)
    dsimp only [g]
    rw [hov_diag i]
    split_ifs
    rw [hFd_card, show 2 * f - f = f by omega, hprob1 i]
    nlinarith [measureReal_nonneg (μ := μ) (s := A i),
      measureReal_le_one (μ := μ) (s := A i), hprob1 i]
  have hoff_le : (∑ i : J, ∑ j ∈ (Finset.univ : Finset J) with j ≠ i,
      (μ.real (A i ∩ A j) - μ.real (A i) * μ.real (A j))) ≤
      ∑ i : J, ∑ j ∈ (Finset.univ : Finset J) with j ≠ i, g (i, j) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [g]
    rw [hprob2 i j, hprob1 i, hprob1 j]
    split_ifs with hne
    · have hnn : 0 ≤ q ^ f * q ^ f := mul_nonneg (pow_nonneg hq0 f) (pow_nonneg hq0 f)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.sub_zero, two_mul,
        pow_add]
      linarith
  have hcombine : (∑ i : J, g (i, i)) +
      (∑ i : J, ∑ j ∈ (Finset.univ : Finset J) with j ≠ i, g (i, j)) =
      ∑ x ∈ (Finset.univ : Finset (J × J)).filter (fun x ↦ (ov x).Nonempty),
        q ^ (2 * f - #(ov x)) := by
    calc (∑ i : J, g (i, i)) +
          (∑ i : J, ∑ j ∈ (Finset.univ : Finset J) with j ≠ i, g (i, j))
        = ∑ i : J, (g (i, i) + ∑ j ∈ (Finset.univ : Finset J) with j ≠ i, g (i, j)) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ i : J, ∑ j : J, g (i, j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.filter_ne']
          exact Finset.add_sum_erase Finset.univ (fun j ↦ g (i, j)) (Finset.mem_univ i)
      _ = ∑ x : J × J, g x := by
          rw [← Finset.sum_product', Finset.univ_product_univ]
      _ = ∑ x ∈ (Finset.univ : Finset (J × J)).filter (fun x ↦ (ov x).Nonempty),
            q ^ (2 * f - #(ov x)) := by
          dsimp only [g]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hmaps_to : ∀ x ∈ (Finset.univ : Finset (J × J)).filter (fun x ↦ (ov x).Nonempty),
      ov x ∈ Fd.powerset.filter Finset.Nonempty := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hov_sub x), (Finset.mem_filter.mp hx).2⟩
  refine (add_le_add hdiag_le hoff_le).trans ?_
  rw [hcombine, ← Finset.sum_fiberwise_of_maps_to hmaps_to]
  refine Finset.sum_le_sum fun T hT ↦ ?_
  have hT_ne : T.Nonempty := (Finset.mem_filter.mp hT).2
  have hfilt : ((Finset.univ : Finset (J × J)).filter (fun x ↦ (ov x).Nonempty)).filter
      (fun x ↦ ov x = T) = (Finset.univ : Finset (J × J)).filter (fun x ↦ ov x = T) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hT_ne, h⟩⟩
  rw [hfilt, Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, nsmul_eq_mul]

/-- **Costa–Farber–Kappeler containment threshold theorem (supercritical `1`-statement)**:
for `1 ≤ d` and any finite simplicial precomplex `S` with face cardinalities at most `d + 1` and
`0 < S.faceCount d`, if `(fun n ↦ (n : ℝ) ^ (-μ̃_d(S))) =o[Filter.atTop] (fun n ↦ (p n : ℝ))`,
then `(linialMeshulamMeasure (Fin n) d (p n)).real {Y | EmbedsInto S Y} → 1` as `n → ∞`. -/
theorem tendsto_measureReal_embedsInto_one_of_isLittleO {α : Type*} {d : ℕ} (hd : 1 ≤ d)
    {S : PreAbstractSimplicialComplex α} (hS : S.faces.Finite)
    (hcard : ∀ σ ∈ S, σ.card ≤ d + 1) (hpos : 0 < S.faceCount d)
    {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ))) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (linialMeshulamMeasure (Fin n) d (p n)).real
          {Y : AbstractSimplicialComplex (Fin n) |
            EmbedsInto S Y.toPreAbstractSimplicialComplex})
      Filter.atTop (nhds 1) := by
  classical
  let W := {v : α // ({v} : Finset α) ∈ S}
  have : Finite W := finite_activeVertices_of_finite_faces hS
  let _ : Fintype W := Fintype.ofFinite W
  set v := Fintype.card W
  set f := S.faceCount d
  let Fd : Finset (Finset W) :=
    (Finset.univ : Finset (Finset W)).filter
      (fun σ ↦ σ.map (Function.Embedding.subtype _) ∈ S ∧ σ.card = d + 1)
  have hFd_mem : ∀ σ : Finset W,
      σ ∈ Fd ↔ σ.map (Function.Embedding.subtype _) ∈ S ∧ σ.card = d + 1 := by
    intro σ; simp [Fd]
  let posSubsets : Finset (Finset (Finset W)) := Fd.powerset.filter Finset.Nonempty
  let spanOf : Finset (Finset W) → PreAbstractSimplicialComplex α := fun T ↦
    pureSpanSubcomplex d S
      ((fun σ : Finset W ↦ σ.map (Function.Embedding.subtype _)) '' (T : Set _))
  have hspan_le : ∀ T ∈ posSubsets, spanOf T ≤ S := fun T _ ↦ pureSpanSubcomplex_le _ _ _
  have hspan_fd : ∀ T ∈ posSubsets, (spanOf T).faceCount d = #T := by
    intro T hT
    have hTsub : T ⊆ Fd := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    rw [faceCount_top_pureSpanSubcomplex]
    · rw [Set.ncard_image_of_injective _ (Finset.map_injective (Function.Embedding.subtype _)),
        Set.ncard_coe_finset]
    · rintro _ ⟨σ, hσT, rfl⟩
      obtain ⟨hσS, hc⟩ := (hFd_mem σ).mp (hTsub hσT)
      exact ⟨hσS, by rw [Finset.card_map, hc]⟩
  have hspan_pos : ∀ T ∈ posSubsets, 0 < (spanOf T).faceCount d := by
    intro T hT
    rw [hspan_fd T hT]
    exact (Finset.mem_filter.mp hT).2.card_pos
  have hspan_f0 : ∀ T ∈ posSubsets, (spanOf T).faceCount 0 = #(T.biUnion id) := by
    intro T hT
    have hTsub : T ⊆ Fd := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    rw [← ncard_activeVertices_eq_faceCount_zero (spanOf T)]
    have hver : {a : α | ({a} : Finset α) ∈ spanOf T} =
        Subtype.val '' ((T.biUnion id : Finset W) : Set W) := by
      ext a
      simp only [Set.mem_ofPred_eq, spanOf, mem_pureSpanSubcomplex,
        Finset.singleton_nonempty, true_and, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion,
        id_eq]
      constructor
      · rintro ⟨_, ⟨σ, hσT, rfl⟩, _, _, hsub⟩
        have ha_mem : a ∈ σ.map (Function.Embedding.subtype _) :=
          Finset.singleton_subset_iff.mp hsub
        obtain ⟨u, huσ, rfl⟩ := Finset.mem_map.mp ha_mem
        exact ⟨u, ⟨σ, hσT, huσ⟩, rfl⟩
      · rintro ⟨u, ⟨σ, hσT, huσ⟩, rfl⟩
        obtain ⟨hσS, hc⟩ := (hFd_mem σ).mp (hTsub hσT)
        refine ⟨σ.map (Function.Embedding.subtype _), ⟨σ, hσT, rfl⟩, hσS,
          by rw [Finset.card_map, hc], ?_⟩
        rw [Finset.singleton_subset_iff]
        exact Finset.mem_map.mpr ⟨u, huσ, rfl⟩
    rw [hver, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hratio_zero : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ)) / (p n : ℝ))
      Filter.atTop (nhds 0) := hp.tendsto_div_nhds_zero
  have hev_p_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < (p n : ℝ) := by
    have hev_half := hp.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hev_half, Filter.eventually_ge_atTop 1] with n hbound hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hrpow_pos : 0 < (n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ)) :=
      Real.rpow_pos_of_pos hn_pos _
    rw [Real.norm_of_nonneg hrpow_pos.le, Real.norm_of_nonneg (p n).2.1] at hbound
    linarith
  let C : ℝ := ((4 * v : ℕ) : ℝ) ^ v
  let Bnd : ℕ → ℝ := fun n ↦
    C * ∑ T ∈ posSubsets,
      ((n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ)) / (p n : ℝ)) ^ #T
  have hBnd_zero : Filter.Tendsto Bnd Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto
        (fun n : ℕ ↦ ∑ T ∈ posSubsets,
          ((n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ)) / (p n : ℝ)) ^ #T)
        Filter.atTop (nhds 0) :=
      filter_tendsto_finset_sum_zero posSubsets fun T hT ↦ by
        have hTpos : #T ≠ 0 := (Finset.mem_filter.mp hT).2.card_pos.ne'
        simpa [zero_pow hTpos] using hratio_zero.pow #T
    simpa [Bnd, mul_zero] using hsum.const_mul C
  have hcompl_zero : Filter.Tendsto
      (fun n : ℕ ↦
        1 - (linialMeshulamMeasure (Fin n) d (p n)).real
          {Y : AbstractSimplicialComplex (Fin n) |
            EmbedsInto S Y.toPreAbstractSimplicialComplex})
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sub_nonneg.mpr measureReal_le_one)
      ?_ hBnd_zero
    have hv_pos : 1 ≤ v := by
      have hf0 : 0 < S.faceCount 0 := faceCount_zero_pos_of_faceCount_pos hS hpos
      have hcardW : v = S.faceCount 0 := fintypeCard_activeVertices S
      omega
    filter_upwards [hev_p_pos, Filter.eventually_ge_atTop (2 * v)] with n hpn_pos hn2v
    have hn1 : 1 ≤ n := by omega
    let μn := linialMeshulamMeasure (Fin n) d (p n)
    let A : (W ↪ Fin n) → Set (AbstractSimplicialComplex (Fin n)) :=
      fun φ ↦ {Y : AbstractSimplicialComplex (Fin n) |
        embeddedComplex S φ ≤ Y.toPreAbstractSimplicialComplex}
    have hmA : ∀ φ ∈ (Finset.univ : Finset (W ↪ Fin n)), MeasurableSet (A φ) :=
      fun _ _ ↦ MeasurableSet.of_discrete
    let Z : AbstractSimplicialComplex (Fin n) → ℝ :=
      fun Y ↦ ∑ φ ∈ (Finset.univ : Finset (W ↪ Fin n)),
        (A φ).indicator (1 : AbstractSimplicialComplex (Fin n) → ℝ) Y
    have hZ_Lp : MemLp Z 2 μn := memLp_finsetSum _ fun φ hφ ↦
      (memLp_const (μ := μn) (p := 2) (1 : ℝ)).indicator (hmA φ hφ).nullMeasurableSet
    have hZ_nn : 0 ≤ᵐ[μn] Z := Filter.Eventually.of_forall fun Y ↦
      Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) Y
    have hA_prob : ∀ φ : W ↪ Fin n, μn.real (A φ) = (p n : ℝ) ^ f := fun φ ↦ by
      rw [linialMeshulamMeasure_real_le hd (p n)
        (finite_faces_embeddedComplex hS φ)
        (fun τ hτ ↦ card_le_of_mem_embeddedComplex hcard φ hτ), faceCount_embeddedComplex]
    have hint_Z : ∫ Y, Z Y ∂μn = (n.descFactorial v : ℝ) * (p n : ℝ) ^ f := by
      rw [ProbabilityTheory.integral_sum_indicator_one μn Finset.univ A hmA]
      simp_rw [hA_prob]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        nsmul_eq_mul]
    have hdesc_pos : 0 < n.descFactorial v := by
      have hle := pow_le_two_pow_mul_descFactorial n v hn2v
      have hn_pow_pos : 0 < n ^ v := Nat.pow_pos hn1
      by_contra h0
      have heq0 : n.descFactorial v = 0 := by omega
      rw [heq0, mul_zero] at hle
      omega
    have hint_pos : 0 < ∫ Y, Z Y ∂μn := by
      rw [hint_Z]
      exact mul_pos (by exact_mod_cast hdesc_pos) (pow_pos hpn_pos f)
    have hev_compl : {Y : AbstractSimplicialComplex (Fin n) | Z Y = 0} =
        {Y : AbstractSimplicialComplex (Fin n) |
          EmbedsInto S Y.toPreAbstractSimplicialComplex}ᶜ := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, embedsInto_iff_exists_embedsVia,
        embedsVia_iff_embeddedComplex_le]
      constructor
      · intro hZ0 ⟨φ, hφ⟩
        have h1 : (1 : ℝ) ≤ Z Y := by
          have hterm : (A φ).indicator (1 : AbstractSimplicialComplex (Fin n) → ℝ) Y = 1 :=
            Set.indicator_of_mem hφ 1
          rw [← hterm]
          exact Finset.single_le_sum
            (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) Y) (Finset.mem_univ φ)
        linarith
      · intro hnot
        push Not at hnot
        exact Finset.sum_eq_zero fun φ _ ↦ Set.indicator_of_notMem (hnot φ) 1
    have hprob_compl : 1 - μn.real {Y : AbstractSimplicialComplex (Fin n) |
        EmbedsInto S Y.toPreAbstractSimplicialComplex} = μn.real {Y | Z Y = 0} := by
      rw [hev_compl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    rw [hprob_compl]
    have hcheb := ProbabilityTheory.measureReal_eq_zero_le_variance_div_sq hZ_Lp hZ_nn hint_pos
    let ov : (W ↪ Fin n) × (W ↪ Fin n) → Finset (Finset W) :=
      fun q ↦ Fd.filter fun τ ↦ τ.map q.2 ∈ Fd.image (fun σ ↦ σ.map q.1)
    have hp_pair : ∀ φ ψ : W ↪ Fin n,
        μn.real (A φ ∩ A ψ) = (p n : ℝ) ^ (2 * f - #(ov (φ, ψ))) := by
      intro φ ψ
      have hinter : A φ ∩ A ψ =
          {Y : AbstractSimplicialComplex (Fin n) |
            embeddedComplex S φ ⊔ embeddedComplex S ψ ≤ Y.toPreAbstractSimplicialComplex} := by
        ext Y; simp [A, sup_le_iff]
      have hsup_fin : (embeddedComplex S φ ⊔ embeddedComplex S ψ).faces.Finite :=
        (finite_faces_embeddedComplex hS φ).union (finite_faces_embeddedComplex hS ψ)
      have hsup_card : ∀ ρ ∈ embeddedComplex S φ ⊔ embeddedComplex S ψ, ρ.card ≤ d + 1 := by
        rintro ρ (h1 | h2)
        · exact card_le_of_mem_embeddedComplex hcard φ h1
        · exact card_le_of_mem_embeddedComplex hcard ψ h2
      rw [hinter, linialMeshulamMeasure_real_le hd (p n) hsup_fin hsup_card,
        faceCount_sup_embeddedComplex_eq φ ψ hFd_mem]
    have hov_diag : ∀ φ : W ↪ Fin n, ov (φ, φ) = Fd := by
      intro φ
      ext τ
      simp only [ov, Finset.mem_filter, Finset.mem_image, and_iff_left_iff_imp]
      intro hτ
      exact ⟨τ, hτ, rfl⟩
    have hFd_card : #Fd = f := by
      let φ₀ : W ↪ Fin n := (Fintype.equivFin W).toEmbedding.trans
        (Fin.castLEEmb (by omega : v ≤ n))
      change #Fd = S.faceCount d
      rw [← faceCount_embeddedComplex S φ₀ d, PreAbstractSimplicialComplex.faceCount_def]
      have heq : {ρ : Finset (Fin n) | ρ ∈ embeddedComplex S φ₀ ∧ ρ.card = d + 1} =
          ((Fd.image (fun σ ↦ σ.map φ₀)) : Set (Finset (Fin n))) := by
        ext ρ
        simp only [Set.mem_ofPred_eq, mem_embeddedComplex, Finset.mem_coe, Finset.mem_image,
          hFd_mem]
        constructor
        · rintro ⟨⟨σ, hσS, rfl⟩, hc⟩
          rw [Finset.card_map] at hc
          exact ⟨σ, ⟨hσS, hc⟩, rfl⟩
        · rintro ⟨σ, ⟨hσS, hc⟩, rfl⟩
          exact ⟨⟨σ, hσS, rfl⟩, by rw [Finset.card_map, hc]⟩
      rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ (Finset.map_injective φ₀)]
    have hvar_sum_T : Var[Z; μn] ≤
        ∑ T ∈ posSubsets,
          (#(Finset.univ.filter (fun q : (W ↪ Fin n) × (W ↪ Fin n) ↦ ov q = T)) : ℝ) *
            (p n : ℝ) ^ (2 * f - #T) :=
      variance_indicator_sum_le_fiberwise hmA (p n).2.1 hpos hFd_card
        (fun _ ↦ Finset.filter_subset _ _) hov_diag hA_prob hp_pair
    have hsq_pos : 0 < (∫ Y, Z Y ∂μn) ^ 2 := sq_pos_of_pos hint_pos
    have hnv : (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * (n.descFactorial v : ℝ) := by
      exact_mod_cast pow_le_two_pow_mul_descFactorial n v hn2v
    have hE2_ge : ((n : ℝ) ^ v * (p n : ℝ) ^ f) ^ 2 ≤
        (4 : ℝ) ^ v * (∫ Y, Z Y ∂μn) ^ 2 := by
      rw [hint_Z]
      have h24 : ((2 : ℝ) ^ v) ^ 2 = (4 : ℝ) ^ v := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc ((n : ℝ) ^ v * (p n : ℝ) ^ f) ^ 2
          = ((n : ℝ) ^ v) ^ 2 * ((p n : ℝ) ^ f) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ v * (n.descFactorial v : ℝ)) ^ 2 * ((p n : ℝ) ^ f) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg n) _) hnv 2) (sq_nonneg _)
        _ = ((2 : ℝ) ^ v) ^ 2 * ((n.descFactorial v : ℝ) * (p n : ℝ) ^ f) ^ 2 := by ring
        _ = (4 : ℝ) ^ v * ((n.descFactorial v : ℝ) * (p n : ℝ) ^ f) ^ 2 := by rw [h24]
    have hterm_bound : ∀ T ∈ posSubsets,
        (#(Finset.univ.filter (fun q : (W ↪ Fin n) × (W ↪ Fin n) ↦ ov q = T)) : ℝ) *
          (p n : ℝ) ^ (2 * f - #T) / (∫ Y, Z Y ∂μn) ^ 2 ≤
        C * ((n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ)) / (p n : ℝ)) ^ #T := by
      intro T hT
      let U : Finset W := T.biUnion id
      have hU_card : #U = (spanOf T).faceCount 0 := (hspan_f0 T hT).symm
      have hU_le_v : #U ≤ v := U.card_le_univ
      have hT_le_f : #T ≤ f := by
        rw [← hFd_card]
        exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
      have hpair_card : (#(Finset.univ.filter
          (fun q : (W ↪ Fin n) × (W ↪ Fin n) ↦ ov q = T)) : ℝ) ≤
          (v : ℝ) ^ v * (n : ℝ) ^ (2 * v - #U) := by
        exact_mod_cast card_simplex_overlap_pairs_le n U fun q hq u hu ↦ by
          obtain ⟨τ, hτT, huτ⟩ := Finset.mem_biUnion.mp hu
          have hτ_ov : τ ∈ ov q := hq ▸ hτT
          obtain ⟨σ, _, hmap_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hτ_ov).2
          have hmem_ψ : q.2 u ∈ τ.map q.2 := Finset.mem_map.mpr ⟨u, huτ, rfl⟩
          rw [← hmap_eq] at hmem_ψ
          obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hmem_ψ
          exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hp_split : (p n : ℝ) ^ (2 * f - #T) =
          ((p n : ℝ) ^ f) ^ 2 / (p n : ℝ) ^ #T := by
        rw [eq_div_iff (pow_pos hpn_pos _).ne', ← pow_add,
          Nat.sub_add_cancel (by omega : #T ≤ 2 * f), two_mul, pow_add, sq]
      have hn_split : (n : ℝ) ^ (2 * v - #U) =
          ((n : ℝ) ^ v) ^ 2 / (n : ℝ) ^ #U := by
        rw [eq_div_iff (pow_pos hn_pos _).ne', ← pow_add,
          Nat.sub_add_cancel (by omega : #U ≤ 2 * v), two_mul, pow_add, sq]
      have hC_eq : C = (4 : ℝ) ^ v * (v : ℝ) ^ v := by
        dsimp only [C]
        push_cast
        rw [mul_pow]
      have hstep1 :
          (#(Finset.univ.filter (fun q : (W ↪ Fin n) × (W ↪ Fin n) ↦ ov q = T)) : ℝ) *
            (p n : ℝ) ^ (2 * f - #T) / (∫ Y, Z Y ∂μn) ^ 2 ≤
          C / ((n : ℝ) ^ #U * (p n : ℝ) ^ #T) := by
        have hnum_le : (#(Finset.univ.filter
            (fun q : (W ↪ Fin n) × (W ↪ Fin n) ↦ ov q = T)) : ℝ) *
              (p n : ℝ) ^ (2 * f - #T) ≤
            (v : ℝ) ^ v * (((n : ℝ) ^ v * (p n : ℝ) ^ f) ^ 2 /
              ((n : ℝ) ^ #U * (p n : ℝ) ^ #T)) := by
          calc (#(Finset.univ.filter (fun q : (W ↪ Fin n) × (W ↪ Fin n) ↦ ov q = T)) : ℝ) *
                (p n : ℝ) ^ (2 * f - #T)
              ≤ ((v : ℝ) ^ v * (n : ℝ) ^ (2 * v - #U)) *
                  (((p n : ℝ) ^ f) ^ 2 / (p n : ℝ) ^ #T) := by
                rw [← hp_split]
                exact mul_le_mul_of_nonneg_right hpair_card (pow_nonneg (p n).2.1 _)
            _ = (v : ℝ) ^ v * (((n : ℝ) ^ v * (p n : ℝ) ^ f) ^ 2 /
                  ((n : ℝ) ^ #U * (p n : ℝ) ^ #T)) := by
                rw [hn_split]
                field_simp [(pow_pos hn_pos #U).ne', (pow_pos hpn_pos #T).ne']
        have hden_pos : 0 < (n : ℝ) ^ #U * (p n : ℝ) ^ #T :=
          mul_pos (pow_pos hn_pos _) (pow_pos hpn_pos _)
        calc (#(Finset.univ.filter (fun q : (W ↪ Fin n) × (W ↪ Fin n) ↦ ov q = T)) : ℝ) *
              (p n : ℝ) ^ (2 * f - #T) / (∫ Y, Z Y ∂μn) ^ 2
            ≤ ((v : ℝ) ^ v * (((n : ℝ) ^ v * (p n : ℝ) ^ f) ^ 2 /
                ((n : ℝ) ^ #U * (p n : ℝ) ^ #T))) / (∫ Y, Z Y ∂μn) ^ 2 :=
              div_le_div_of_nonneg_right hnum_le hsq_pos.le
          _ ≤ ((v : ℝ) ^ v * (((4 : ℝ) ^ v * (∫ Y, Z Y ∂μn) ^ 2) /
                ((n : ℝ) ^ #U * (p n : ℝ) ^ #T))) / (∫ Y, Z Y ∂μn) ^ 2 := by
              gcongr
          _ = C / ((n : ℝ) ^ #U * (p n : ℝ) ^ #T) := by
              rw [hC_eq]
              field_simp [hden_pos.ne', hsq_pos.ne']
      have hdens : minSubcomplexDensity d S ≤ densityRatio d (spanOf T) :=
        minSubcomplexDensity_le_densityRatio (hspan_le T hT) hS (hspan_pos T hT)
      have hT_pos : (0 : ℝ) < (#T : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hT).2.card_pos
      have hexp_le : (minSubcomplexDensity d S : ℝ) * (#T : ℝ) ≤ (#U : ℝ) := by
        have hq : (minSubcomplexDensity d S : ℝ) ≤ ((#U : ℝ) / (#T : ℝ)) := by
          have hcast : (minSubcomplexDensity d S : ℝ) ≤ (densityRatio d (spanOf T) : ℝ) := by
            exact_mod_cast hdens
          rw [densityRatio_def, ← hU_card, hspan_fd T hT] at hcast
          simpa using hcast
        exact (le_div_iff₀ hT_pos).mp hq
      have hn_rpow_le : (n : ℝ) ^ ((minSubcomplexDensity d S : ℝ) * (#T : ℝ)) ≤
          (n : ℝ) ^ #U := by
        rw [← Real.rpow_natCast (n : ℝ) #U]
        exact Real.rpow_le_rpow_of_exponent_le hn_one hexp_le
      have hinv_le : ((n : ℝ) ^ #U)⁻¹ ≤
          ((n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ))) ^ #T := by
        have hrw : ((n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ))) ^ #T =
            ((n : ℝ) ^ ((minSubcomplexDensity d S : ℝ) * (#T : ℝ)))⁻¹ := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _) #T, ← Real.rpow_mul hn_pos.le,
            neg_mul, Real.rpow_neg hn_pos.le]
        rw [hrw]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hn_rpow_le
      calc (#(Finset.univ.filter (fun q : (W ↪ Fin n) × (W ↪ Fin n) ↦ ov q = T)) : ℝ) *
            (p n : ℝ) ^ (2 * f - #T) / (∫ Y, Z Y ∂μn) ^ 2
          ≤ C / ((n : ℝ) ^ #U * (p n : ℝ) ^ #T) := hstep1
        _ = C * (((n : ℝ) ^ #U)⁻¹ * ((p n : ℝ) ^ #T)⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]
        _ ≤ C * ((((n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ))) ^ #T) *
              ((p n : ℝ) ^ #T)⁻¹) := by
            gcongr
        _ = C * ((n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ)) / (p n : ℝ)) ^ #T := by
            rw [div_pow, div_eq_mul_inv]
    calc μn.real {Y | Z Y = 0}
        ≤ Var[Z; μn] / (∫ Y, Z Y ∂μn) ^ 2 := hcheb
      _ ≤ (∑ T ∈ posSubsets,
            (#(Finset.univ.filter (fun q : (W ↪ Fin n) × (W ↪ Fin n) ↦ ov q = T)) : ℝ) *
              (p n : ℝ) ^ (2 * f - #T)) / (∫ Y, Z Y ∂μn) ^ 2 :=
          div_le_div_of_nonneg_right hvar_sum_T hsq_pos.le
      _ = ∑ T ∈ posSubsets,
            (#(Finset.univ.filter (fun q : (W ↪ Fin n) × (W ↪ Fin n) ↦ ov q = T)) : ℝ) *
              (p n : ℝ) ^ (2 * f - #T) / (∫ Y, Z Y ∂μn) ^ 2 :=
          Finset.sum_div _ _ _
      _ ≤ ∑ T ∈ posSubsets,
            C * ((n : ℝ) ^ (-(minSubcomplexDensity d S : ℝ)) / (p n : ℝ)) ^ #T :=
          Finset.sum_le_sum hterm_bound
      _ = Bnd n := by rw [← Finset.mul_sum]
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (1 - (linialMeshulamMeasure (Fin n) d (p n)).real
        {Y : AbstractSimplicialComplex (Fin n) |
          EmbedsInto S Y.toPreAbstractSimplicialComplex}))
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hcompl_zero
  simpa using hlim

end ContainmentThreshold

end PaperLib.AbstractSimplicialComplex.LinialMeshulam
