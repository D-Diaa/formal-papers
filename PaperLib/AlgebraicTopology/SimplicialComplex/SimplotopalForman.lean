module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplotopalMorse

/-!
# Forman--Kozlov Homology Equivalence for Simplotopal Complexes

Homological perturbation proof of the Forman--Kozlov theorem for discrete gradient vector fields on
finite simplotopal complexes: the Thom--Smale boundary operator satisfies `∂_q^𝒱 ∘ ∂_{q+1}^𝒱 = 0`,
and the `q`-th simplotopal homology `ℍ_q(K; R)` is canonically `R`-linearly isomorphic to the `q`-th
Thom--Smale homology `ℍ_q^𝒱(K; R)`.

## Main declarations

- `Simplotopal.SimplotopalComplex.thomSmaleSpecialContraction`: Forman--Kozlov special contraction
  from the total simplotopal chain complex `(K.TotalChain R, K.totalBoundary R)` onto
  `(K.TotalThomSmaleChain 𝒱 R, K.totalThomSmaleBoundary 𝒱 R hfin hgrad)`.
- `Simplotopal.SimplotopalComplex.thomSmaleBoundary_comp_self`: `∂_q^𝒱 ∘ ∂_{q+1}^𝒱 = 0`.
- `Simplotopal.SimplotopalComplex.thomSmaleHomologyEquiv`: canonical `R`-linear isomorphism
  `K.Homology R q ≃ₗ[R] K.ThomSmaleHomology 𝒱 R hfin hgrad q`.

## References

- R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998), 90–145.
- D. N. Kozlov, *Discrete Morse theory for free chain complexes*, C. R. Math. Acad. Sci. Paris 340
  (2005), 867–872.
- F. Meunier, *Simplotopal maps and necklace splitting*, Discrete Math. 323 (2014), 14–26.
-/

@[expose] public section
noncomputable section
universe u v
namespace Simplotopal
namespace SimplotopalComplex
section FormanKozlov

variable {m : ℕ} {V : Fin m → Type u} [∀ j, LinearOrder (V j)]
  (K : SimplotopalComplex V) (𝒱 : DiscreteVectorField K)

private theorem support_finset_sum_subset {α M ι : Type*} [AddCommMonoid M] [DecidableEq α]
    (s : Finset ι) (f : ι → α →₀ M) :
    (∑ i ∈ s, f i).support ⊆ s.biUnion fun i ↦ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset_union_right ih)

/-- The total simplotopal boundary satisfies `∂ ∘ ∂ = 0`. -/
theorem totalBoundary_comp_self (R : Type v) [Ring R] :
    K.totalBoundary R ∘ₗ K.totalBoundary R = 0 := by
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  rcases x with ⟨q, τ⟩
  cases q with
  | zero =>
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.zero_apply, totalBoundary_single_zero, map_zero]
  | succ n =>
    cases n with
    | zero =>
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        LinearMap.zero_apply, totalBoundary_single_succ, map_sum, map_smul,
        totalBoundary_single_zero, smul_zero, Finset.sum_const_zero]
    | succ k =>
      have h1 := DFunLike.congr_fun (K.boundary_comp_boundary R k) (Finsupp.single τ 1)
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        LinearMap.zero_apply, boundary_single, one_mul, map_sum, map_smul] at h1 ⊢
      rw [totalBoundary_single_succ, map_sum]
      simp only [map_smul, totalBoundary_single_succ, Finset.smul_sum]
      have h2 := congrArg
        (Finsupp.lmapDomain R R (fun ρ : K.Cell k ↦ (⟨k, ρ⟩ : Σ d : ℕ, K.Cell d))) h1
      simpa [map_sum, map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Finset.smul_sum, Finsupp.smul_single, smul_eq_mul] using h2

/-- The unperturbed matching differential satisfies `d₀ ∘ d₀ = 0`. -/
theorem matchingDiff_comp_self (R : Type v) [Ring R] :
    K.matchingDiff 𝒱 R ∘ₗ K.matchingDiff 𝒱 R = 0 := by
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  classical
  rcases x with ⟨q, τ⟩
  cases q with
  | zero =>
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.zero_apply, matchingDiff_single_zero, map_zero]
  | succ n =>
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.zero_apply, matchingDiff_single_succ]
    split_ifs with h
    · set σ := Classical.choose h
      have hσ : (σ.1, τ.1) ∈ 𝒱.pairs := Classical.choose_spec h
      cases n with
      | zero => simp only [map_smul, matchingDiff_single_zero, smul_zero]
      | succ k =>
        have hn : ¬ ∃ ρ : K.Cell k, (ρ.1, σ.1) ∈ 𝒱.pairs :=
          fun ⟨ρ, hρ⟩ ↦ 𝒱.disjoint_left_right hρ hσ
        simp only [map_smul, matchingDiff_single_succ]
        rw [dite_eq_right hn, smul_zero]
    · simp

private theorem delta_mul_homotopy_step (R : Type v) [Ring R] (q : ℕ) (σ : K.Cell q) :
    ((K.totalBoundary R - K.matchingDiff 𝒱 R) * K.matchingHomotopy 𝒱 R)
      (Finsupp.single ⟨q, σ⟩ 1) =
    by
      classical
      exact if h : ∃ τ : K.Cell (q + 1), (σ.1, τ.1) ∈ 𝒱.pairs then
        let τ := Classical.choose h
        ∑ σ' ∈ K.facetCells τ with (σ'.1, τ.1) ∉ 𝒱.pairs,
          ((Simplotope.incidence τ.1 σ.1 : R) * (Simplotope.incidence τ.1 σ'.1 : R)) •
            Finsupp.single ⟨q, σ'⟩ 1
      else 0 := by
  classical
  rw [mul_apply_eq_comp, matchingHomotopy_single]
  split_ifs with h
  · set τ := Classical.choose h
    have hτ : (σ.1, τ.1) ∈ 𝒱.pairs := Classical.choose_spec h
    have hex_down : ∃ σ₀ : K.Cell q, (σ₀.1, τ.1) ∈ 𝒱.pairs := ⟨σ, hτ⟩
    have hchoose_down : Classical.choose hex_down = σ :=
      Subtype.ext (𝒱.right_unique (Classical.choose_spec hex_down) hτ)
    have hσ_mem : σ ∈ K.facetCells τ :=
      K.mem_facetCells_of_incidence_ne_zero
        (Simplotope.incidence_ne_zero_of_isFacet (𝒱.isFacet hτ))
    rw [map_smul, LinearMap.sub_apply, totalBoundary_single_succ]
    have hmd : K.matchingDiff 𝒱 R (Finsupp.single ⟨q + 1, τ⟩ 1) =
        (Simplotope.incidence τ.1 σ.1 : R) • Finsupp.single ⟨q, σ⟩ 1 := by
      rw [matchingDiff_single_succ, dite_eq_left hex_down, hchoose_down]
    rw [hmd]
    rw [← Finset.sum_filter_add_sum_filter_not (K.facetCells τ)
      (fun σ' ↦ (σ'.1, τ.1) ∈ 𝒱.pairs)]
    have hfilt_eq : (K.facetCells τ).filter (fun σ' ↦ (σ'.1, τ.1) ∈ 𝒱.pairs) = {σ} := by
      ext σ'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, h'⟩ ↦ Subtype.ext (𝒱.right_unique h' hτ), ?_⟩
      rintro rfl
      exact ⟨hσ_mem, hτ⟩
    rw [hfilt_eq, Finset.sum_singleton, add_sub_cancel_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    simp
  · simp

private structure AlternatingWalk (q k : ℕ) (σ₀ σk : K.Cell q) where
  up : Fin k → K.Cell (q + 1)
  mid : Fin (k + 1) → K.Cell q
  mid_zero : mid 0 = σ₀
  mid_last : mid ⟨k, Nat.lt_succ_self k⟩ = σk
  paired : ∀ i : Fin k, ((mid i.castSucc).1, (up i).1) ∈ 𝒱.pairs
  step_le : ∀ i : Fin k, (mid i.succ).1 ≤ (up i).1
  step_not_paired : ∀ i : Fin k, ((mid i.succ).1, (up i).1) ∉ 𝒱.pairs

omit [∀ j, LinearOrder (V j)] in
private theorem alternatingWalk_up_injective {𝒱 : DiscreteVectorField K}
    (hgrad : IsGradientVectorField K 𝒱) {q k : ℕ}
    {σ₀ σk : K.Cell q} (W : AlternatingWalk K 𝒱 q k σ₀ σk) : Function.Injective W.up := by
  cases k with
  | zero => intro a; exact Fin.elim0 a
  | succ m =>
    let P : Trajectory K 𝒱 q :=
      { len := m
        up := W.up
        down i := W.mid i.succ.castSucc
        paired := fun i ↦ W.paired i.succ
        step_le := fun i ↦ W.step_le i.castSucc
        step_not_paired := fun i ↦ W.step_not_paired i.castSucc }
    exact hgrad.up_injective P

/-- Pigeonhole nilpotency exponent bound for `((∂ - d₀) * h₀)` in degree `q`. -/
theorem delta_mul_homotopy_pow_eq_zero (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) (q : ℕ) (σ₀ : K.Cell q) :
    have : Finite (K.Cell (q + 1)) :=
      (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q + 1}) hfin fun _ hc ↦ hc.1).to_subtype
    let _ : Fintype (K.Cell (q + 1)) := Fintype.ofFinite _
    (((K.totalBoundary R - K.matchingDiff 𝒱 R) * K.matchingHomotopy 𝒱 R) ^
      (Fintype.card (K.Cell (q + 1)) + 1)) (Finsupp.single ⟨q, σ₀⟩ 1) = 0 := by
  classical
  have : Finite (K.Cell (q + 1)) :=
    (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q + 1}) hfin fun _ hc ↦ hc.1).to_subtype
  let _ : Fintype (K.Cell (q + 1)) := Fintype.ofFinite _
  let T := (K.totalBoundary R - K.matchingDiff 𝒱 R) * K.matchingHomotopy 𝒱 R
  have hwalk : ∀ (k : ℕ) (y : Σ d : ℕ, K.Cell d),
      y ∈ ((T ^ k) (Finsupp.single ⟨q, σ₀⟩ 1)).support →
      ∃ (σk : K.Cell q), y = ⟨q, σk⟩ ∧ Nonempty (AlternatingWalk K 𝒱 q k σ₀ σk) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [pow_zero, one_apply_eq_self] at hy
      have hmem := Finset.mem_singleton.mp (Finset.mem_of_subset Finsupp.support_single_subset hy)
      subst hmem
      exact ⟨σ₀, rfl, ⟨{
        up := fun i ↦ Fin.elim0 i
        mid := fun _ ↦ σ₀
        mid_zero := rfl
        mid_last := rfl
        paired := fun i ↦ Fin.elim0 i
        step_le := fun i ↦ Fin.elim0 i
        step_not_paired := fun i ↦ Fin.elim0 i }⟩⟩
    | succ k ih =>
      intro y hy
      rw [pow_succ', mul_apply_eq_comp, ← Finsupp.sum_single ((T ^ k) (Finsupp.single ⟨q, σ₀⟩ 1)),
        Finsupp.sum, map_sum] at hy
      obtain ⟨z, hz_supp, hy_z⟩ := Finset.mem_biUnion.mp
        (Finset.mem_of_subset (support_finset_sum_subset _ _) hy)
      obtain ⟨σk, rfl, ⟨W⟩⟩ := ih z hz_supp
      rw [← Finsupp.smul_single_one, map_smul] at hy_z
      replace hy_z := Finset.mem_of_subset Finsupp.support_smul hy_z
      rw [delta_mul_homotopy_step] at hy_z
      split_ifs at hy_z with hpair
      · set τk := Classical.choose hpair
        have hτk : (σk.1, τk.1) ∈ 𝒱.pairs := Classical.choose_spec hpair
        obtain ⟨σ_next, hσ_mem, hy_single⟩ := Finset.mem_biUnion.mp
          (Finset.mem_of_subset (support_finset_sum_subset _ _) hy_z)
        rw [Finset.mem_filter] at hσ_mem
        have hy_eq : y = ⟨q, σ_next⟩ := by
          have := Finset.mem_of_subset Finsupp.support_smul hy_single
          have hmem := Finset.mem_of_subset Finsupp.support_single_subset this
          simpa using Finset.mem_singleton.mp hmem
        have hfac_le : σ_next.1 ≤ τk.1 := by
          by_contra hnle
          have h0 : Simplotope.incidence τk.1 σ_next.1 = 0 :=
            Simplotope.incidence_eq_zero_of_not_isFacet fun hf ↦ hnle hf.1
          simp [h0] at hy_single
        refine ⟨σ_next, hy_eq, ⟨{
          up := Fin.snoc W.up τk
          mid := Fin.snoc W.mid σ_next
          mid_zero := by simp [Fin.snoc, W.mid_zero]
          mid_last := by simp [Fin.snoc]
          paired := fun i ↦ by
            refine Fin.lastCases ?_ ?_ i
            · have hm : W.mid (Fin.last k) = σk := W.mid_last
              rw [Fin.snoc_last, Fin.snoc_castSucc, hm]; exact hτk
            · intro j; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact W.paired j
          step_le := fun i ↦ by
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]; exact hfac_le
            · intro j
              rw [show (j.castSucc.succ : Fin (k + 2)) = j.succ.castSucc from rfl,
                Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact W.step_le j
          step_not_paired := fun i ↦ by
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]; exact hσ_mem.2
            · intro j
              rw [show (j.castSucc.succ : Fin (k + 2)) = j.succ.castSucc from rfl,
                Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact W.step_not_paired j }⟩⟩
      · simp at hy_z
  rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨σk, _, ⟨W⟩⟩ := hwalk _ y hy
  have hcard := Fintype.card_le_of_injective W.up (alternatingWalk_up_injective (K := K) hgrad W)
  rw [Fintype.card_fin] at hcard
  omega

/-- Local nilpotency of `(∂ - d₀) * h₀` when `K` is finite and `𝒱` is a gradient vector field. -/
theorem delta_mul_homotopy_nilpotent (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) :
    ∀ x : K.TotalChain R, ∃ n : ℕ,
      (((K.totalBoundary R - K.matchingDiff 𝒱 R) * K.matchingHomotopy 𝒱 R) ^ n) x = 0 := by
  classical
  let T := (K.totalBoundary R - K.matchingDiff 𝒱 R) * K.matchingHomotopy 𝒱 R
  have hsingle : ∀ z : Σ q : ℕ, K.Cell q, ∃ n : ℕ, (T ^ n) (Finsupp.single z 1) = 0 := by
    rintro ⟨q, σ₀⟩
    have : Finite (K.Cell (q + 1)) :=
      (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q + 1}) hfin fun _ hc ↦ hc.1).to_subtype
    let _ : Fintype (K.Cell (q + 1)) := Fintype.ofFinite _
    exact ⟨Fintype.card (K.Cell (q + 1)) + 1,
      delta_mul_homotopy_pow_eq_zero K 𝒱 R hfin hgrad q σ₀⟩
  intro x
  choose n hn using hsingle
  have hle_all : ∀ z ∈ x.support, n z ≤ x.support.sup n := fun z hz ↦ Finset.le_sup hz
  generalize hN : x.support.sup n = N at hle_all ⊢
  refine ⟨N, ?_⟩
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hle_all z hz)
  rw [add_comm] at hm
  have hpow : (T ^ N) (Finsupp.single z 1) = 0 := by
    rw [hm, pow_add, mul_apply_eq_comp, hn z, map_zero]
  rw [← Finsupp.smul_single_one, map_smul, hpow, smul_zero]

private def extCons {K : SimplotopalComplex V} {𝒱 : DiscreteVectorField K}
    {q : ℕ} {τ τ₁ : K.Cell (q + 1)} {σ₁ σ : K.Cell q}
    (hle : σ₁.1 ≤ τ.1) (hnp : (σ₁.1, τ.1) ∉ 𝒱.pairs) (hp : (σ₁.1, τ₁.1) ∈ 𝒱.pairs)
    (P' : ExtTrajectory K 𝒱 q τ₁ σ) : ExtTrajectory K 𝒱 q τ σ where
  len := P'.len + 1
  up := Fin.cons τ P'.up
  down := Fin.cons σ₁ P'.down
  up_zero := rfl
  down_last := by
    have h1 : (⟨P'.len + 1, Nat.lt_succ_self _⟩ : Fin (P'.len + 2)) =
        (⟨P'.len, Nat.lt_succ_self _⟩ : Fin (P'.len + 1)).succ := rfl
    rw [h1, Fin.cons_succ]
    exact P'.down_last
  paired i := by
    refine Fin.cases ?_ ?_ i
    · simpa [P'.up_zero] using hp
    · intro j; exact P'.paired j
  step_le i := by
    refine Fin.cases ?_ ?_ i
    · exact hle
    · intro j; exact P'.step_le j
  step_not_paired i := by
    refine Fin.cases ?_ ?_ i
    · exact hnp
    · intro j; exact P'.step_not_paired j

private theorem extCons_weight {K : SimplotopalComplex V} {𝒱 : DiscreteVectorField K}
    {q : ℕ} {τ τ₁ : K.Cell (q + 1)} {σ₁ σ : K.Cell q}
    (hle : σ₁.1 ≤ τ.1) (hnp : (σ₁.1, τ.1) ∉ 𝒱.pairs) (hp : (σ₁.1, τ₁.1) ∈ 𝒱.pairs)
    (P' : ExtTrajectory K 𝒱 q τ₁ σ) :
    (extCons hle hnp hp P').weight =
      (-1 : ℤ) * Simplotope.incidence τ.1 σ₁.1 *
        Simplotope.incidence τ₁.1 σ₁.1 * P'.weight := by
  dsimp only [extCons]
  rw [ExtTrajectory.weight_def, ExtTrajectory.weight_def]
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ, P'.up_zero]
  have hlast_up : (Fin.cons τ P'.up : Fin (P'.len + 2) → K.Cell (q + 1))
      ⟨P'.len + 1, Nat.lt_succ_self _⟩ = P'.up ⟨P'.len, Nat.lt_succ_self _⟩ := rfl
  have hlast_down : (Fin.cons σ₁ P'.down : Fin (P'.len + 2) → K.Cell q)
      ⟨P'.len + 1, Nat.lt_succ_self _⟩ = P'.down ⟨P'.len, Nat.lt_succ_self _⟩ := rfl
  rw [hlast_up, hlast_down]
  ring

private def extTail {K : SimplotopalComplex V} {𝒱 : DiscreteVectorField K}
    {q : ℕ} {τ τ₁ : K.Cell (q + 1)} {σ₁ σ : K.Cell q}
    (P : ExtTrajectory K 𝒱 q τ σ) (hlen : P.len ≠ 0) (hd0 : P.down 0 = σ₁)
    (hp : (σ₁.1, τ₁.1) ∈ 𝒱.pairs) : ExtTrajectory K 𝒱 q τ₁ σ where
  len := P.len - 1
  up i := P.up ⟨i.1 + 1, by omega⟩
  down i := P.down ⟨i.1 + 1, by omega⟩
  up_zero := by
    have h0pos : 0 < P.len := Nat.pos_of_ne_zero hlen
    have hp0 := P.paired ⟨0, h0pos⟩
    have hd0' : P.down (⟨0, h0pos⟩ : Fin P.len).castSucc = σ₁ := hd0
    rw [hd0'] at hp0
    exact Subtype.ext (𝒱.left_unique hp0 hp)
  down_last := by
    convert P.down_last using 2
    ext; simp; omega
  paired i := by
    have h0pos : 0 < P.len := Nat.pos_of_ne_zero hlen
    have h1 : (⟨i.succ.1 + 1, by omega⟩ : Fin (P.len + 1)) =
        (⟨i.1 + 1, by omega⟩ : Fin P.len).succ := by ext; simp
    have h2 : (⟨i.castSucc.1 + 1, by omega⟩ : Fin (P.len + 1)) =
        (⟨i.1 + 1, by omega⟩ : Fin P.len).castSucc := by ext; simp
    rw [h1, h2]
    exact P.paired ⟨i.1 + 1, by omega⟩
  step_le i := P.step_le ⟨i.1 + 1, by omega⟩
  step_not_paired i := P.step_not_paired ⟨i.1 + 1, by omega⟩

omit [∀ j, LinearOrder (V j)] in
private theorem extTail_extCons {K : SimplotopalComplex V} {𝒱 : DiscreteVectorField K}
    {q : ℕ} {τ τ₁ : K.Cell (q + 1)} {σ₁ σ : K.Cell q}
    (hle : σ₁.1 ≤ τ.1) (hnp : (σ₁.1, τ.1) ∉ 𝒱.pairs) (hp : (σ₁.1, τ₁.1) ∈ 𝒱.pairs)
    (P' : ExtTrajectory K 𝒱 q τ₁ σ) :
    extTail (extCons hle hnp hp P') (Nat.succ_ne_zero _) rfl hp = P' := by
  ext
  · rfl
  · refine heq_of_eq (funext fun i ↦ ?_); dsimp only [extTail, extCons]; rfl
  · refine heq_of_eq (funext fun i ↦ ?_); dsimp only [extTail, extCons]; rfl

omit [∀ j, LinearOrder (V j)] in
private theorem extCons_extTail {K : SimplotopalComplex V} {𝒱 : DiscreteVectorField K}
    {q : ℕ} {τ τ₁ : K.Cell (q + 1)} {σ₁ σ : K.Cell q}
    (P : ExtTrajectory K 𝒱 q τ σ) (hlen : P.len ≠ 0) (hd0 : P.down 0 = σ₁)
    (hp : (σ₁.1, τ₁.1) ∈ 𝒱.pairs) :
    extCons (by simpa [P.up_zero, hd0] using P.step_le 0)
      (by simpa [P.up_zero, hd0] using P.step_not_paired 0) hp
      (extTail P hlen hd0 hp) = P := by
  rcases P with ⟨plen, pup, pdown, pup0, pdown_last, ppaired, pstep_le, pstep_np⟩
  dsimp at hlen hd0
  cases plen with
  | zero => exact absurd rfl hlen
  | succ m =>
    ext
    · rfl
    · refine heq_of_eq (funext fun i ↦ ?_)
      cases i using Fin.cases with
      | zero => dsimp only [extCons, Fin.cons_zero]; exact pup0.symm
      | succ k => dsimp only [extCons, extTail, Fin.cons_succ]; rfl
    · refine heq_of_eq (funext fun i ↦ ?_)
      cases i using Fin.cases with
      | zero => dsimp only [extCons, Fin.cons_zero]; exact hd0.symm
      | succ k => dsimp only [extCons, extTail, Fin.cons_succ]; rfl

/-- The homologically perturbed differential agrees with the total Thom--Smale boundary. -/
theorem perturb_diff_eq_totalThomSmale (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) :
    (K.unperturbedContraction 𝒱 R).perturbedDifferential
      (K.totalBoundary R - K.matchingDiff 𝒱 R) =
    K.totalThomSmaleBoundary 𝒱 R hfin hgrad := by
  classical
  let c := K.unperturbedContraction 𝒱 R
  let δ := K.totalBoundary R - K.matchingDiff 𝒱 R
  let W : ∀ {q : ℕ}, K.Cell (q + 1) → K.TotalThomSmaleChain 𝒱 R := fun {q} τ ↦
    have : Finite (K.Cell q) :=
      (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q}) hfin fun _ hx ↦ hx.1).to_subtype
    let _ : Fintype (K.CritCell 𝒱 q) := Fintype.ofFinite _
    ∑ σ : K.CritCell 𝒱 q,
      have : Finite (ExtTrajectory K 𝒱 q τ σ.1) := ExtTrajectory.finite_of_finite hfin hgrad
      let _ : Fintype (ExtTrajectory K 𝒱 q τ σ.1) := Fintype.ofFinite _
      (∑ P : ExtTrajectory K 𝒱 q τ σ.1, (P.weight : R)) • Finsupp.single ⟨q, σ⟩ 1
  have hW_rec : ∀ {q : ℕ} (τ : K.Cell (q + 1)),
      W τ = c.proj (δ (Finsupp.single ⟨q + 1, τ⟩ 1)) -
        ∑ σ₁ ∈ K.facetCells τ with (σ₁.1, τ.1) ∉ 𝒱.pairs,
          if hpair : ∃ τ₁ : K.Cell (q + 1), (σ₁.1, τ₁.1) ∈ 𝒱.pairs then
            let τ₁ := Classical.choose hpair
            ((Simplotope.incidence τ.1 σ₁.1 : R) *
              (Simplotope.incidence τ₁.1 σ₁.1 : R)) • W τ₁
          else 0 := by
    intro q τ
    have : Finite (K.Cell q) :=
      (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q}) hfin fun _ hx ↦ hx.1).to_subtype
    let _ : Fintype (K.CritCell 𝒱 q) := Fintype.ofFinite _
    have hsplit : ∀ σ : K.CritCell 𝒱 q,
        have : Finite (ExtTrajectory K 𝒱 q τ σ.1) := ExtTrajectory.finite_of_finite hfin hgrad
        let _ : Fintype (ExtTrajectory K 𝒱 q τ σ.1) := Fintype.ofFinite _
        ∑ P : ExtTrajectory K 𝒱 q τ σ.1, (P.weight : R) =
        (if σ.1 ∈ K.facetCells τ ∧ (σ.1.1, τ.1) ∉ 𝒱.pairs then
          (Simplotope.incidence τ.1 σ.1.1 : R) else 0) -
        ∑ σ₁ ∈ K.facetCells τ with (σ₁.1, τ.1) ∉ 𝒱.pairs,
          if hpair : ∃ τ₁ : K.Cell (q + 1), (σ₁.1, τ₁.1) ∈ 𝒱.pairs then
            let τ₁ := Classical.choose hpair
            have : Finite (ExtTrajectory K 𝒱 q τ₁ σ.1) :=
              ExtTrajectory.finite_of_finite hfin hgrad
            let _ : Fintype (ExtTrajectory K 𝒱 q τ₁ σ.1) := Fintype.ofFinite _
            (Simplotope.incidence τ.1 σ₁.1 : R) *
              (Simplotope.incidence τ₁.1 σ₁.1 : R) *
              ∑ P' : ExtTrajectory K 𝒱 q τ₁ σ.1, (P'.weight : R)
          else 0 := by
      intro σ
      have : Finite (ExtTrajectory K 𝒱 q τ σ.1) := ExtTrajectory.finite_of_finite hfin hgrad
      let _ : Fintype (ExtTrajectory K 𝒱 q τ σ.1) := Fintype.ofFinite _
      dsimp only
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun P : ExtTrajectory K 𝒱 q τ σ.1 ↦ P.len = 0), sub_eq_add_neg]
      congr 1
      · by_cases h0 : σ.1 ∈ K.facetCells τ ∧ (σ.1.1, τ.1) ∉ 𝒱.pairs
        · rw [ite_eq_left h0]
          have hfac_le : σ.1.1 ≤ τ.1 := (K.mem_facetCells_iff.mp h0.1).1
          let P₀ : ExtTrajectory K 𝒱 q τ σ.1 :=
            { len := 0, up := fun _ ↦ τ, down := fun _ ↦ σ.1, up_zero := rfl, down_last := rfl,
              paired := fun i ↦ Fin.elim0 i, step_le := fun _ ↦ hfac_le,
              step_not_paired := fun _ ↦ h0.2 }
          have huniq : Finset.univ.filter (fun P : ExtTrajectory K 𝒱 q τ σ.1 ↦ P.len = 0) =
              {P₀} := by
            ext P
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            refine ⟨fun hlen ↦ ?_, fun h ↦ by subst h; rfl⟩
            rcases P with ⟨plen, pup, pdown, pup0, pdown_last, ppaired, pstep_le, pstep_np⟩
            dsimp at hlen
            subst hlen
            have hup_eq : pup = P₀.up := funext fun i ↦ by
              have hi0 : i = 0 := by omega
              subst hi0; exact pup0
            have hdn_eq : pdown = P₀.down := funext fun i ↦ by
              have hi0 : i = 0 := by omega
              subst hi0; exact pdown_last
            subst hup_eq; subst hdn_eq; rfl
          rw [huniq, Finset.sum_singleton, ExtTrajectory.weight_def]
          simp [P₀]
        · rw [ite_eq_right h0]
          have hemp : Finset.univ.filter (fun P : ExtTrajectory K 𝒱 q τ σ.1 ↦ P.len = 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro P hP
            have hlen := (Finset.mem_filter.mp hP).2
            have hdown0 : P.down 0 = σ.1 := by
              convert P.down_last using 2; ext; simp [hlen]
            have hup0 : P.up 0 = τ := P.up_zero
            have hnp : (σ.1.1, τ.1) ∉ 𝒱.pairs := by
              simpa [hdown0, hup0] using P.step_not_paired 0
            apply h0
            refine ⟨?_, hnp⟩
            have hle0 : σ.1.1 ≤ τ.1 := by simpa [hdown0, hup0] using P.step_le 0
            have hfac : σ.1.1.IsFacet τ.1 := ⟨hle0, by have := τ.2.2; have := σ.1.2.2; omega⟩
            exact K.mem_facetCells_of_incidence_ne_zero
              (Simplotope.incidence_ne_zero_of_isFacet hfac)
          rw [hemp, Finset.sum_empty]
      · symm
        calc
          -(∑ σ₁ ∈ K.facetCells τ with (σ₁.1, τ.1) ∉ 𝒱.pairs,
              if hpair : ∃ τ₁ : K.Cell (q + 1), (σ₁.1, τ₁.1) ∈ 𝒱.pairs then
                let τ₁ := Classical.choose hpair
                have : Finite (ExtTrajectory K 𝒱 q τ₁ σ.1) :=
                  ExtTrajectory.finite_of_finite hfin hgrad
                let _ : Fintype (ExtTrajectory K 𝒱 q τ₁ σ.1) := Fintype.ofFinite _
                (Simplotope.incidence τ.1 σ₁.1 : R) * (Simplotope.incidence τ₁.1 σ₁.1 : R) *
                  ∑ P' : ExtTrajectory K 𝒱 q τ₁ σ.1, (P'.weight : R)
              else 0)
            = ∑ σ₁ ∈ K.facetCells τ with (σ₁.1, τ.1) ∉ 𝒱.pairs,
                if hpair : ∃ τ₁ : K.Cell (q + 1), (σ₁.1, τ₁.1) ∈ 𝒱.pairs then
                  let τ₁ := Classical.choose hpair
                  have : Finite (ExtTrajectory K 𝒱 q τ₁ σ.1) :=
                    ExtTrajectory.finite_of_finite hfin hgrad
                  let _ : Fintype (ExtTrajectory K 𝒱 q τ₁ σ.1) := Fintype.ofFinite _
                  ∑ P' : ExtTrajectory K 𝒱 q τ₁ σ.1,
                    ((-1 : R) * (Simplotope.incidence τ.1 σ₁.1 : R) *
                      (Simplotope.incidence τ₁.1 σ₁.1 : R) * (P'.weight : R))
                else 0 := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
              split_ifs with hpair
              · simp [Finset.mul_sum, neg_mul, mul_assoc]
              · simp
          _ = ∑ P ∈ Finset.univ.filter (fun P : ExtTrajectory K 𝒱 q τ σ.1 ↦ ¬ P.len = 0),
                (P.weight : R) := by
              let F : K.Cell q → Finset (ExtTrajectory K 𝒱 q τ σ.1) := fun σ₁ ↦
                Finset.univ.filter fun P ↦ P.len ≠ 0 ∧ P.down 0 = σ₁
              have hdisj :
                  (((K.facetCells τ).filter
                    (fun σ₁ ↦ (σ₁.1, τ.1) ∉ 𝒱.pairs)) : Set (K.Cell q)).PairwiseDisjoint F := by
                intro a _ b _ hab
                change Disjoint (F a) (F b)
                rw [Finset.disjoint_left]
                intro P hPa hPb
                exact hab
                  ((Finset.mem_filter.mp hPa).2.2.symm.trans (Finset.mem_filter.mp hPb).2.2)
              have hcov : ((K.facetCells τ).filter (fun σ₁ ↦ (σ₁.1, τ.1) ∉ 𝒱.pairs)).biUnion F =
                  Finset.univ.filter (fun P : ExtTrajectory K 𝒱 q τ σ.1 ↦ ¬ P.len = 0) := by
                ext P
                simp only [F, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨_, _, hlen, _⟩; exact hlen
                · intro hlen
                  refine ⟨P.down 0, ⟨?_, by simpa [P.up_zero] using P.step_not_paired 0⟩,
                    hlen, rfl⟩
                  have hle0 : (P.down 0).1 ≤ τ.1 := by simpa [P.up_zero] using P.step_le 0
                  have hfac : (P.down 0).1.IsFacet τ.1 :=
                    ⟨hle0, by have := τ.2.2; have := (P.down 0).2.2; omega⟩
                  exact K.mem_facetCells_of_incidence_ne_zero
                    (Simplotope.incidence_ne_zero_of_isFacet hfac)
              rw [← hcov, Finset.sum_biUnion hdisj]
              refine Finset.sum_congr rfl fun σ₁ hσ₁_mem ↦ ?_
              have hσ₁_le : σ₁.1 ≤ τ.1 :=
                (K.mem_facetCells_iff.mp (Finset.mem_filter.mp hσ₁_mem).1).1
              split_ifs with hpair
              · set τ₁ := Classical.choose hpair
                have hτ₁ : (σ₁.1, τ₁.1) ∈ 𝒱.pairs := Classical.choose_spec hpair
                have : Finite (ExtTrajectory K 𝒱 q τ₁ σ.1) :=
                  ExtTrajectory.finite_of_finite hfin hgrad
                let _ : Fintype (ExtTrajectory K 𝒱 q τ₁ σ.1) := Fintype.ofFinite _
                refine Finset.sum_nbij
                  (fun P' ↦ extCons hσ₁_le (Finset.mem_filter.mp hσ₁_mem).2 hτ₁ P')
                  (fun P' _ ↦ by simp [F, extCons])
                  (fun P₁ _ P₂ _ heq ↦ by
                    have hlen : P₁.len = P₂.len := Nat.succ.inj (congrArg ExtTrajectory.len heq)
                    rcases P₁ with ⟨l1, u1, d1, uz1, dl1, p1, sl1, np1⟩
                    rcases P₂ with ⟨l2, u2, d2, uz2, dl2, p2, sl2, np2⟩
                    dsimp at hlen; subst hlen
                    have hinj := ExtTrajectory.mk.inj heq
                    have hup : u1 = u2 := funext fun i ↦ by
                      have h := congrFun (eq_of_heq hinj.2.1) i.succ
                      simpa [extCons] using h
                    have hdn : d1 = d2 := funext fun i ↦ by
                      have h := congrFun (eq_of_heq hinj.2.2) i.succ
                      simpa [extCons] using h
                    subst hup; subst hdn; rfl)
                  (fun P hP ↦ by
                    have h := (Finset.mem_filter.mp hP).2
                    exact ⟨extTail P h.1 h.2 hτ₁, Finset.mem_univ _,
                      extCons_extTail P h.1 h.2 hτ₁⟩)
                  (fun P' _ ↦ by
                    rw [extCons_weight]
                    push_cast
                    simp only [mul_assoc])
              · have hemp_F : F σ₁ = ∅ := Finset.eq_empty_of_forall_notMem fun P hP ↦ by
                  have h := (Finset.mem_filter.mp hP).2
                  have h0pos : 0 < P.len := Nat.pos_of_ne_zero h.1
                  have hp0 := P.paired ⟨0, h0pos⟩
                  have hd0 : (P.down (⟨0, h0pos⟩ : Fin P.len).castSucc).1 = σ₁.1 :=
                    congrArg Subtype.val h.2
                  rw [hd0] at hp0
                  exact hpair ⟨P.up ⟨1, by omega⟩, hp0⟩
                rw [hemp_F, Finset.sum_empty]
    have hproj_δ : c.proj (δ (Finsupp.single ⟨q + 1, τ⟩ 1)) =
        ∑ σ : K.CritCell 𝒱 q,
          (if σ.1 ∈ K.facetCells τ ∧ (σ.1.1, τ.1) ∉ 𝒱.pairs then
            (Simplotope.incidence τ.1 σ.1.1 : R) else 0) • Finsupp.single ⟨q, σ⟩ 1 := by
      have hmd_proj : c.proj (K.matchingDiff 𝒱 R (Finsupp.single ⟨q + 1, τ⟩ 1)) = 0 := by
        simp only [c, unperturbedContraction_proj, matchingDiff_single_succ]
        split_ifs with hp_tau
        · set σ₀ := Classical.choose hp_tau
          have hσ₀ : (σ₀.1, τ.1) ∈ 𝒱.pairs := Classical.choose_spec hp_tau
          have hnc0 : ¬ IsCritical K 𝒱 σ₀.1 := fun hc ↦ hc.2 τ.1 hσ₀
          simp only [map_smul, critProj_single]
          rw [dite_eq_right hnc0, smul_zero]
        · simp
      rw [show δ (Finsupp.single ⟨q + 1, τ⟩ 1) =
          K.totalBoundary R (Finsupp.single ⟨q + 1, τ⟩ 1) -
            K.matchingDiff 𝒱 R (Finsupp.single ⟨q + 1, τ⟩ 1) from rfl,
        map_sub, hmd_proj, sub_zero, totalBoundary_single_succ, map_sum]
      ext ⟨d, ρ⟩
      simp only [c, unperturbedContraction_proj, map_smul, critProj_single,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hd : d = q
      · subst hd
        rw [Finset.sum_eq_single ρ]
        · rw [Finsupp.single_apply, ite_eq_left rfl, mul_one]
          by_cases hρ_mem : ρ.1 ∈ K.facetCells τ
          · rw [Finset.sum_eq_single ρ.1]
            · rw [dite_eq_left ρ.2, Finsupp.single_apply, ite_eq_left rfl, mul_one,
                ite_eq_left ⟨hρ_mem, ρ.2.2 τ.1⟩]
            · intro σ₁ _ hne
              split_ifs with hcrit
              · rw [Finsupp.single_eq_of_ne (fun heq ↦ by
                    have hσ_eq : (⟨σ₁, hcrit⟩ : K.CritCell 𝒱 d) = ρ :=
                      eq_of_heq (Sigma.mk.inj_iff.mp heq).2.symm
                    exact hne (congrArg Subtype.val hσ_eq)), mul_zero]
              · simp
            · intro hnot; exact absurd hρ_mem hnot
          · rw [ite_eq_right (fun h ↦ hρ_mem h.1)]
            refine Finset.sum_eq_zero fun σ₁ hσ₁_mem ↦ ?_
            split_ifs with hcrit
            · rw [Finsupp.single_eq_of_ne (fun heq ↦ by
                  have hσ_eq : (⟨σ₁, hcrit⟩ : K.CritCell 𝒱 d) = ρ :=
                    eq_of_heq (Sigma.mk.inj_iff.mp heq).2.symm
                  exact hρ_mem (hσ_eq ▸ hσ₁_mem)), mul_zero]
            · simp
        · intro ρ' _ hne
          rw [Finsupp.single_apply, ite_eq_right
            (fun heq : (⟨d, ρ'⟩ : Σ n : ℕ, K.CritCell 𝒱 n) = ⟨d, ρ⟩ ↦
              hne (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ ρ) hnot
      · have hlhs : ∑ σ₁ ∈ K.facetCells τ,
            (Simplotope.incidence τ.1 σ₁.1 : R) *
              (if h : IsCritical K 𝒱 σ₁.1 then
                Finsupp.single (⟨q, ⟨σ₁, h⟩⟩ : Σ n : ℕ, K.CritCell 𝒱 n) 1 else 0) ⟨d, ρ⟩ = 0 := by
          refine Finset.sum_eq_zero fun σ₁ _ ↦ ?_
          split_ifs with hcrit
          · rw [Finsupp.single_apply,
              ite_eq_right (fun heq ↦ hd (congrArg Sigma.fst heq).symm), mul_zero]
          · simp
        have hrhs : ∑ σ : K.CritCell 𝒱 q,
            (if σ.1 ∈ K.facetCells τ ∧ (σ.1.1, τ.1) ∉ 𝒱.pairs then
              (Simplotope.incidence τ.1 σ.1.1 : R) else 0) *
              Finsupp.single (⟨q, σ⟩ : Σ n : ℕ, K.CritCell 𝒱 n) 1 ⟨d, ρ⟩ = 0 := by
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          rw [Finsupp.single_apply,
            ite_eq_right (fun heq ↦ hd (congrArg Sigma.fst heq).symm), mul_zero]
        rw [hlhs, hrhs]
    simp only [W, hsplit, sub_smul, Finset.sum_sub_distrib, ← hproj_δ]
    congr 1
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    split_ifs with hpair
    · simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    · simp
  have hseries_eq : ∀ (k : ℕ) (q : ℕ) (τ : K.Cell (q + 1)),
      (∀ P : Trajectory K 𝒱 q, P.up 0 = τ → P.len < k) →
      c.proj (c.perturbationSeries δ (Finsupp.single ⟨q + 1, τ⟩ 1)) = W τ := by
    intro k
    induction k with
    | zero =>
      intro q τ hbound
      exfalso
      have h0 := hbound ⟨0, fun _ ↦ τ, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩ rfl
      omega
    | succ k ih =>
      intro q τ hbound
      have hcomm_ser : ∀ u : K.TotalChain R,
          c.perturbationSeries δ u = δ u - c.perturbationSeries δ (c.homotopy (δ u)) := by
        intro u
        have hu_isUnit : IsUnit (1 + δ * c.homotopy) :=
          Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _
            (delta_mul_homotopy_nilpotent K 𝒱 R hfin hgrad)
        have h1 : (1 + δ * c.homotopy) (δ u - c.perturbationSeries δ (c.homotopy (δ u))) = δ u := by
          simp only [LinearMap.add_apply, one_apply_eq_self, map_sub, mul_apply_eq_comp]
          have h2 := DFunLike.congr_fun (c.one_add_mul_perturbationSeries δ hu_isUnit)
            (c.homotopy (δ u))
          simp only [LinearMap.add_apply, one_apply_eq_self, mul_apply_eq_comp] at h2
          calc
            δ u + δ (c.homotopy (δ u)) -
                (c.perturbationSeries δ (c.homotopy (δ u)) +
                  δ (c.homotopy (c.perturbationSeries δ (c.homotopy (δ u)))))
              = δ u + (δ (c.homotopy (δ u)) -
                  (c.perturbationSeries δ (c.homotopy (δ u)) +
                    δ (c.homotopy (c.perturbationSeries δ (c.homotopy (δ u)))))) := by abel
            _ = δ u := by rw [h2, sub_self, add_zero]
        have hinv := DFunLike.congr_fun (c.one_add_mul_perturbationSeries δ hu_isUnit) u
        have hinv' : (1 + δ * c.homotopy) (c.perturbationSeries δ u) = δ u := by
          simpa [mul_apply_eq_comp] using hinv
        let uInv : Module.End R (K.TotalChain R) := (hu_isUnit.unit⁻¹).val
        have hcancel : ∀ x : K.TotalChain R, uInv ((1 + δ * c.homotopy) x) = x := by
          intro x
          change ((hu_isUnit.unit⁻¹).val * hu_isUnit.unit.val) x = x
          rw [Units.inv_mul, one_apply_eq_self]
        have hinv_eq := congrArg uInv (hinv'.trans h1.symm)
        rwa [hcancel, hcancel] at hinv_eq
      rw [hcomm_ser, map_sub, hW_rec]
      congr 1
      have h_hδ : c.homotopy (δ (Finsupp.single ⟨q + 1, τ⟩ 1)) =
          ∑ σ₁ ∈ K.facetCells τ with (σ₁.1, τ.1) ∉ 𝒱.pairs,
            if hpair : ∃ τ₁ : K.Cell (q + 1), (σ₁.1, τ₁.1) ∈ 𝒱.pairs then
              let τ₁ := Classical.choose hpair
              ((Simplotope.incidence τ.1 σ₁.1 : R) * (Simplotope.incidence τ₁.1 σ₁.1 : R)) •
                Finsupp.single ⟨q + 1, τ₁⟩ 1
            else 0 := by
        rw [show δ (Finsupp.single ⟨q + 1, τ⟩ 1) =
            K.totalBoundary R (Finsupp.single ⟨q + 1, τ⟩ 1) -
              K.matchingDiff 𝒱 R (Finsupp.single ⟨q + 1, τ⟩ 1) from rfl,
          map_sub, totalBoundary_single_succ, map_sum]
        have hmd_part : c.homotopy (K.matchingDiff 𝒱 R (Finsupp.single ⟨q + 1, τ⟩ 1)) =
            ∑ σ₁ ∈ K.facetCells τ with (σ₁.1, τ.1) ∈ 𝒱.pairs,
              c.homotopy ((Simplotope.incidence τ.1 σ₁.1 : R) • Finsupp.single ⟨q, σ₁⟩ 1) := by
          rw [matchingDiff_single_succ]
          split_ifs with hp_tau
          · set σ₀ := Classical.choose hp_tau
            have hσ₀ : (σ₀.1, τ.1) ∈ 𝒱.pairs := Classical.choose_spec hp_tau
            have hσ₀_mem : σ₀ ∈ K.facetCells τ := K.mem_facetCells_of_incidence_ne_zero
              (Simplotope.incidence_ne_zero_of_isFacet (𝒱.isFacet hσ₀))
            have hfilt : (K.facetCells τ).filter (fun σ₁ ↦ (σ₁.1, τ.1) ∈ 𝒱.pairs) = {σ₀} := by
              ext σ₁; simp only [Finset.mem_filter, Finset.mem_singleton]
              refine ⟨fun ⟨_, h'⟩ ↦ Subtype.ext (𝒱.right_unique h' hσ₀),
                fun h ↦ h ▸ ⟨hσ₀_mem, hσ₀⟩⟩
            rw [hfilt, Finset.sum_singleton]
          · have hfilt : (K.facetCells τ).filter (fun σ₁ ↦ (σ₁.1, τ.1) ∈ 𝒱.pairs) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro σ₁ hσ₁
              exact hp_tau ⟨σ₁, (Finset.mem_filter.mp hσ₁).2⟩
            rw [hfilt, Finset.sum_empty, map_zero]
        rw [hmd_part, ← Finset.sum_filter_add_sum_filter_not (K.facetCells τ)
          (fun σ₁ ↦ (σ₁.1, τ.1) ∈ 𝒱.pairs), add_sub_cancel_left]
        refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
        simp only [c, unperturbedContraction_homotopy, map_smul, matchingHomotopy_single]
        split_ifs with hpair
        · simp
        · simp
      rw [h_hδ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ₁ hσ₁_mem ↦ ?_
      split_ifs with hpair
      · set τ₁ := Classical.choose hpair
        have hτ₁ : (σ₁.1, τ₁.1) ∈ 𝒱.pairs := Classical.choose_spec hpair
        rw [map_smul, map_smul]
        congr 1
        refine ih q τ₁ fun P' hP'0 ↦ ?_
        have hσ₁_le : σ₁.1 ≤ τ.1 :=
          (K.mem_facetCells_iff.mp (Finset.mem_filter.mp hσ₁_mem).1).1
        let P : Trajectory K 𝒱 q :=
          { len := P'.len + 1
            up := Fin.cons τ P'.up
            down := Fin.cons σ₁ P'.down
            paired i := Fin.cases (by simpa [hP'0] using hτ₁) P'.paired i
            step_le i := Fin.cases hσ₁_le P'.step_le i
            step_not_paired i :=
              Fin.cases (Finset.mem_filter.mp hσ₁_mem).2 P'.step_not_paired i }
        have hlt := hbound P rfl
        simp only [P] at hlt
        omega
      · simp
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  rcases x with ⟨q, τ⟩
  have hcell_fin : Finite (K.Cell (q + 1)) :=
    (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q + 1}) hfin fun _ hc ↦ hc.1).to_subtype
  cases q with
  | zero =>
    rw [LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply, Function.comp_apply,
      Finsupp.lsingle_apply, TauCeti.LinearSpecialContraction.perturbedDifferential_def,
      zero_add, LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply, Function.comp_apply]
    have hincl0 : (K.unperturbedContraction 𝒱 R).incl (Finsupp.single ⟨0, τ⟩ 1) =
        Finsupp.single ⟨0, τ.1⟩ 1 := by
      simp only [unperturbedContraction_incl, critIncl_single]
    rw [hincl0]
    have hu_isUnit : IsUnit (1 + δ * c.homotopy) :=
      Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _
        (delta_mul_homotopy_nilpotent K 𝒱 R hfin hgrad)
    have hfix := DFunLike.congr_fun (c.one_add_mul_perturbationSeries δ hu_isUnit)
      (Finsupp.single ⟨0, τ.1⟩ 1)
    have hδ0 : δ (Finsupp.single ⟨0, τ.1⟩ 1) = 0 := by
      simp only [δ, LinearMap.sub_apply, totalBoundary_single_zero, matchingDiff_single_zero,
        sub_self]
    rw [hδ0] at hfix
    have hfix' : (1 + δ * c.homotopy) (c.perturbationSeries δ (Finsupp.single ⟨0, τ.1⟩ 1)) = 0 := by
      simpa [mul_apply_eq_comp] using hfix
    have hser0 : c.perturbationSeries δ (Finsupp.single ⟨0, τ.1⟩ 1) = 0 := by
      let uInv : Module.End R (K.TotalChain R) := (hu_isUnit.unit⁻¹).val
      have hcancel : ∀ x : K.TotalChain R, uInv ((1 + δ * c.homotopy) x) = x := by
        intro x
        change ((hu_isUnit.unit⁻¹).val * hu_isUnit.unit.val) x = x
        rw [Units.inv_mul, one_apply_eq_self]
      have h0 := congrArg uInv hfix'
      rw [hcancel, map_zero] at h0
      exact h0
    rw [hser0, map_zero, totalThomSmaleBoundary_single_zero]
  | succ n =>
    rw [LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply, Function.comp_apply,
      Finsupp.lsingle_apply, TauCeti.LinearSpecialContraction.perturbedDifferential_def,
      zero_add, LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply, Function.comp_apply]
    have hincl : (K.unperturbedContraction 𝒱 R).incl (Finsupp.single ⟨n + 1, τ⟩ 1) =
        Finsupp.single ⟨n + 1, τ.1⟩ 1 := by
      simp only [unperturbedContraction_incl, critIncl_single]
    have : Finite (K.Cell (n + 1)) :=
      (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = n + 1}) hfin fun _ hc ↦ hc.1).to_subtype
    let _ : Fintype (K.Cell (n + 1)) := Fintype.ofFinite _
    rw [hincl, hseries_eq (Fintype.card (K.Cell (n + 1)) + 1) n τ.1 (fun P _ ↦ by
      have hcard := Fintype.card_le_of_injective P.up (hgrad.up_injective P)
      rw [Fintype.card_fin] at hcard
      omega), totalThomSmaleBoundary_single_succ]

/-- **Forman--Kozlov Special Contraction**: on any finite simplotopal complex `K` with a gradient
vector field `𝒱`, the total simplotopal chain complex admits a special contraction onto the
total Thom--Smale chain complex. -/
def thomSmaleSpecialContraction (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) :
    TauCeti.LinearSpecialContraction (K.totalBoundary R)
      (K.totalThomSmaleBoundary 𝒱 R hfin hgrad) :=
  ((K.unperturbedContraction 𝒱 R).perturbOfLocallyNilpotent
    (by
      have hsum : K.matchingDiff 𝒱 R + (K.totalBoundary R - K.matchingDiff 𝒱 R) =
          K.totalBoundary R := add_sub_cancel _ _
      rw [hsum, totalBoundary_comp_self K R, matchingDiff_comp_self K 𝒱 R])
    (delta_mul_homotopy_nilpotent K 𝒱 R hfin hgrad)).copy
    (add_sub_cancel _ _)
    (perturb_diff_eq_totalThomSmale K 𝒱 R hfin hgrad)

/-- **Thom--Smale Chain Complex Property**: `∂_q^𝒱 ∘ ∂_{q+1}^𝒱 = 0` on every finite
simplotopal complex equipped with a gradient vector field. -/
theorem thomSmaleBoundary_comp_self (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) (q : ℕ) :
    K.thomSmaleBoundary 𝒱 R hfin hgrad q ∘ₗ K.thomSmaleBoundary 𝒱 R hfin hgrad (q + 1) = 0 := by
  have htot := (K.thomSmaleSpecialContraction 𝒱 R hfin hgrad).dN_comp_dN_eq_zero
    (totalBoundary_comp_self K R)
  refine Finsupp.lhom_ext' fun τ ↦ LinearMap.ext_ring ?_
  have h1 := DFunLike.congr_fun htot (Finsupp.single ⟨q + 2, τ⟩ 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearMap.zero_apply, totalThomSmaleBoundary_single_succ, map_sum, map_smul] at h1 ⊢
  let prj : K.TotalThomSmaleChain 𝒱 R →ₗ[R] K.ThomSmaleChain 𝒱 R q :=
    Finsupp.linearCombination R fun z ↦
      if h : z.1 = q then Finsupp.single (h ▸ z.2) 1 else 0
  have h2 := congrArg prj h1
  simp only [map_sum, map_smul, map_zero, prj, Finsupp.linearCombination_single,
    one_smul] at h2
  have : Finite (K.Cell q) :=
    (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q}) hfin fun _ hx ↦ hx.1).to_subtype
  let _ : Fintype (K.CritCell 𝒱 q) := Fintype.ofFinite _
  have : Finite (K.Cell (q + 1)) :=
    (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = q + 1}) hfin fun _ hx ↦ hx.1).to_subtype
  let _ : Fintype (K.CritCell 𝒱 (q + 1)) := Fintype.ofFinite _
  simp only [thomSmaleBoundary_single, map_sum, map_smul]
  simpa only [dite_true] using h2

/-- Every term in the `k`-th perturbation summand `((∂ - d₀) * h₀)^k * (∂ - d₀)` lowers degree
by `1`. -/
theorem degree_perturbationSeries_sub_one (R : Type v) [Ring R] :
    ∀ (k : ℕ) (u w : Σ d : ℕ, K.Cell d),
      w ∈ ((((K.totalBoundary R - K.matchingDiff 𝒱 R) * K.matchingHomotopy 𝒱 R) ^ k *
        (K.totalBoundary R - K.matchingDiff 𝒱 R)) (Finsupp.single u 1)).support →
      w.1 + 1 = u.1 := by
  classical
  let δ := K.totalBoundary R - K.matchingDiff 𝒱 R
  let h := K.matchingHomotopy 𝒱 R
  have hδ_deg : ∀ (a b : Σ d : ℕ, K.Cell d),
      b ∈ (δ (Finsupp.single a 1)).support → b.1 + 1 = a.1 := by
    rintro ⟨ad, τa⟩ b hb
    cases ad with
    | zero =>
      simp only [δ, LinearMap.sub_apply, totalBoundary_single_zero, matchingDiff_single_zero,
        sub_self, Finsupp.support_zero, Finset.notMem_empty] at hb
    | succ m =>
      rw [show δ (Finsupp.single ⟨m + 1, τa⟩ 1) =
          K.totalBoundary R (Finsupp.single ⟨m + 1, τa⟩ 1) -
            K.matchingDiff 𝒱 R (Finsupp.single ⟨m + 1, τa⟩ 1) from rfl,
        totalBoundary_single_succ] at hb
      rcases Finset.mem_union.mp (Finset.mem_of_subset Finsupp.support_sub hb) with ha | ha
      · obtain ⟨σ', _, ha'⟩ := Finset.mem_biUnion.mp
          (Finset.mem_of_subset (support_finset_sum_subset _ _) ha)
        have hmem := Finset.mem_singleton.mp
          (Finset.mem_of_subset Finsupp.support_single_subset (Finsupp.support_smul ha'))
        rw [hmem]
      · rw [matchingDiff_single_succ] at ha
        split_ifs at ha with hp
        · have hmem := Finset.mem_singleton.mp
            (Finset.mem_of_subset Finsupp.support_single_subset (Finsupp.support_smul ha))
          rw [hmem]
        · simp at ha
  have hh_deg : ∀ (a b : Σ d : ℕ, K.Cell d),
      b ∈ (h (Finsupp.single a 1)).support → b.1 = a.1 + 1 := by
    intro a b hb
    rcases a with ⟨ad, σa⟩
    simp only [h, matchingHomotopy_single] at hb
    split_ifs at hb with hp
    · have hmem := Finset.mem_singleton.mp
        (Finset.mem_of_subset Finsupp.support_single_subset (Finsupp.support_smul hb))
      rw [hmem]
    · simp at hb
  intro k
  induction k with
  | zero =>
    intro u w hw
    simp only [pow_zero, one_mul] at hw
    exact hδ_deg u w hw
  | succ k ih =>
    intro u w hw
    rw [pow_succ', mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp] at hw
    rw [← Finsupp.sum_single (((δ * h) ^ k * δ) (Finsupp.single u 1)), Finsupp.sum,
      map_sum, map_sum] at hw
    obtain ⟨v, hv_supp, hw_v⟩ := Finset.mem_biUnion.mp
      (Finset.mem_of_subset (support_finset_sum_subset _ _) hw)
    have hv_deg := ih u v hv_supp
    rw [← Finsupp.smul_single_one, map_smul, map_smul] at hw_v
    replace hw_v := Finset.mem_of_subset Finsupp.support_smul hw_v
    rw [← Finsupp.sum_single (h (Finsupp.single v 1)), Finsupp.sum, map_sum] at hw_v
    obtain ⟨z, hz_supp, hw_z⟩ := Finset.mem_biUnion.mp
      (Finset.mem_of_subset (support_finset_sum_subset _ _) hw_v)
    have hz_deg := hh_deg v z hz_supp
    rw [← Finsupp.smul_single_one, map_smul] at hw_z
    have hw_deg := hδ_deg z w (Finset.mem_of_subset Finsupp.support_smul hw_z)
    omega

private theorem perturbationSeries_degree_sub_one (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) (u w : Σ d : ℕ, K.Cell d)
    (hw : w ∈ ((K.unperturbedContraction 𝒱 R).perturbationSeries
      (K.totalBoundary R - K.matchingDiff 𝒱 R) (Finsupp.single u 1)).support) :
    w.1 + 1 = u.1 := by
  classical
  let c := K.unperturbedContraction 𝒱 R
  let δ := K.totalBoundary R - K.matchingDiff 𝒱 R
  have : Finite (K.Cell u.1) :=
    (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = u.1}) hfin fun _ ha ↦ ha.1).to_subtype
  let _ : Fintype (K.Cell u.1) := Fintype.ofFinite _
  let N := Fintype.card (K.Cell u.1) + 1
  have hnil_u : ((δ * c.homotopy) ^ N) (δ (Finsupp.single u 1)) = 0 := by
    rw [← Finsupp.sum_single (δ (Finsupp.single u 1)), Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv_deg : v.1 + 1 = u.1 :=
      degree_perturbationSeries_sub_one K 𝒱 R 0 u v (by simpa only [pow_zero, one_mul] using hv)
    rcases v with ⟨vd, σv⟩
    dsimp at hv_deg
    rw [← Finsupp.smul_single_one, map_smul]
    have h0 : ((δ * c.homotopy) ^ N) (Finsupp.single ⟨vd, σv⟩ 1) = 0 := by
      have : Finite (K.Cell (vd + 1)) :=
        (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = vd + 1}) hfin fun _ ha ↦ ha.1).to_subtype
      let _ : Fintype (K.Cell (vd + 1)) := Fintype.ofFinite _
      have hbase := delta_mul_homotopy_pow_eq_zero K 𝒱 R hfin hgrad vd σv
      have hN_eq : Fintype.card (K.Cell (vd + 1)) + 1 = N := by
        dsimp [N]
        congr 1
        exact Fintype.card_congr (Equiv.cast (congrArg K.Cell hv_deg))
      rw [← hN_eq]
      exact hbase
    rw [h0, smul_zero]
  have hsum_eq : c.perturbationSeries δ (Finsupp.single u 1) =
      ∑ k ∈ Finset.range N,
        (-1 : R) ^ k • (((δ * c.homotopy) ^ k * δ) (Finsupp.single u 1)) := by
    have h1 : (1 + δ * c.homotopy)
        (∑ k ∈ Finset.range N,
          (-1 : R) ^ k • (((δ * c.homotopy) ^ k * δ) (Finsupp.single u 1))) =
        δ (Finsupp.single u 1) := by
      rw [LinearMap.add_apply, one_apply_eq_self, map_sum]
      have hstep : ∀ k : ℕ,
          (δ * c.homotopy)
            ((-1 : R) ^ k • (((δ * c.homotopy) ^ k * δ) (Finsupp.single u 1))) =
            (-1 : R) ^ k • (((δ * c.homotopy) ^ (k + 1) * δ) (Finsupp.single u 1)) := by
        intro k
        rw [map_smul, ← mul_apply_eq_comp, ← mul_assoc, ← pow_succ']
      rw [Finset.sum_congr rfl fun k _ ↦ hstep k]
      have htele : ∑ k ∈ Finset.range N,
          ((-1 : R) ^ k • (((δ * c.homotopy) ^ k * δ) (Finsupp.single u 1)) -
           (-1 : R) ^ (k + 1) • (((δ * c.homotopy) ^ (k + 1) * δ) (Finsupp.single u 1))) =
          (-1 : R) ^ 0 • (((δ * c.homotopy) ^ 0 * δ) (Finsupp.single u 1)) -
            (-1 : R) ^ N • (((δ * c.homotopy) ^ N * δ) (Finsupp.single u 1)) :=
        Finset.sum_range_sub'
          (fun k ↦ (-1 : R) ^ k • (((δ * c.homotopy) ^ k * δ) (Finsupp.single u 1))) N
      have hadd_sub : ∑ k ∈ Finset.range N,
          ((-1 : R) ^ k • (((δ * c.homotopy) ^ k * δ) (Finsupp.single u 1)) +
           (-1 : R) ^ k • (((δ * c.homotopy) ^ (k + 1) * δ) (Finsupp.single u 1))) =
          ∑ k ∈ Finset.range N,
          ((-1 : R) ^ k • (((δ * c.homotopy) ^ k * δ) (Finsupp.single u 1)) -
           (-1 : R) ^ (k + 1) • (((δ * c.homotopy) ^ (k + 1) * δ) (Finsupp.single u 1))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hneg :
            -((-1 : R) ^ (k + 1) • (((δ * c.homotopy) ^ (k + 1) * δ) (Finsupp.single u 1))) =
              (-1 : R) ^ k • (((δ * c.homotopy) ^ (k + 1) * δ) (Finsupp.single u 1)) := by
          rw [pow_succ', neg_one_mul, neg_smul, neg_neg]
        rw [sub_eq_add_neg, hneg]
      rw [← Finset.sum_add_distrib, hadd_sub, htele, pow_zero, one_smul, pow_zero, one_mul,
        mul_apply_eq_comp, hnil_u, smul_zero, sub_zero]
    have hu_isUnit : IsUnit (1 + δ * c.homotopy) :=
      Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _
        (delta_mul_homotopy_nilpotent K 𝒱 R hfin hgrad)
    have hinv := DFunLike.congr_fun (c.one_add_mul_perturbationSeries δ hu_isUnit)
      (Finsupp.single u 1)
    have hinv' : (1 + δ * c.homotopy) (c.perturbationSeries δ (Finsupp.single u 1)) =
        δ (Finsupp.single u 1) := by
      simpa [mul_apply_eq_comp] using hinv
    let uInv : Module.End R (K.TotalChain R) := (hu_isUnit.unit⁻¹).val
    have hcancel : ∀ x : K.TotalChain R, uInv ((1 + δ * c.homotopy) x) = x := by
      intro x
      change ((hu_isUnit.unit⁻¹).val * hu_isUnit.unit.val) x = x
      rw [Units.inv_mul, one_apply_eq_self]
    have hinv_eq := congrArg uInv (hinv'.trans h1.symm)
    rwa [hcancel, hcancel] at hinv_eq
  rw [hsum_eq] at hw
  obtain ⟨k, _, hw_k⟩ :=
    Finset.mem_biUnion.mp (Finset.mem_of_subset (support_finset_sum_subset _ _) hw)
  exact degree_perturbationSeries_sub_one K 𝒱 R k u w
    (Finset.mem_of_subset (Finsupp.support_smul) hw_k)

/-- Every basis element in the support of the perturbed inclusion has the same dimension. -/
theorem thomSmaleSpecialContraction_incl_degree (R : Type v) [Ring R]
    (hfin : K.faces.Finite) (hgrad : IsGradientVectorField K 𝒱) {n : ℕ}
    (y : K.CritCell 𝒱 n) (z : Σ d : ℕ, K.Cell d)
    (hz : z ∈ ((K.thomSmaleSpecialContraction 𝒱 R hfin hgrad).incl
      (Finsupp.single ⟨n, y⟩ 1)).support) :
    z.1 = n := by
  classical
  have hδ_sq : (K.matchingDiff 𝒱 R + (K.totalBoundary R - K.matchingDiff 𝒱 R)) ∘ₗ
      (K.matchingDiff 𝒱 R + (K.totalBoundary R - K.matchingDiff 𝒱 R)) =
      K.matchingDiff 𝒱 R ∘ₗ K.matchingDiff 𝒱 R := by
    rw [add_sub_cancel, totalBoundary_comp_self K R, matchingDiff_comp_self K 𝒱 R]
  have heq_incl : (K.thomSmaleSpecialContraction 𝒱 R hfin hgrad).incl =
      (K.unperturbedContraction 𝒱 R).incl -
        (K.unperturbedContraction 𝒱 R).homotopy ∘ₗ
          (K.unperturbedContraction 𝒱 R).perturbationSeries
            (K.totalBoundary R - K.matchingDiff 𝒱 R) ∘ₗ
          (K.unperturbedContraction 𝒱 R).incl := by
    have hcopy := TauCeti.LinearSpecialContraction.copy_incl
      (c := (K.unperturbedContraction 𝒱 R).perturbOfLocallyNilpotent hδ_sq
        (delta_mul_homotopy_nilpotent K 𝒱 R hfin hgrad))
      (add_sub_cancel _ _)
      (perturb_diff_eq_totalThomSmale K 𝒱 R hfin hgrad)
    exact hcopy.trans (TauCeti.LinearSpecialContraction.perturbOfLocallyNilpotent_incl
      (c := K.unperturbedContraction 𝒱 R) (δ := K.totalBoundary R - K.matchingDiff 𝒱 R)
      hδ_sq (delta_mul_homotopy_nilpotent K 𝒱 R hfin hgrad))
  rw [heq_incl, LinearMap.sub_apply] at hz
  rcases Finset.mem_union.mp (Finset.mem_of_subset Finsupp.support_sub hz) with ha | ha
  · simp only [unperturbedContraction_incl, critIncl_single] at ha
    have hmem := Finset.mem_singleton.mp (Finset.mem_of_subset Finsupp.support_single_subset ha)
    subst hmem; rfl
  · simp only [LinearMap.comp_apply] at ha
    have hincl_y : (K.unperturbedContraction 𝒱 R).incl (Finsupp.single ⟨n, y⟩ 1) =
        Finsupp.single ⟨n, y.1⟩ 1 := by
      simp only [unperturbedContraction_incl, critIncl_single]
    rw [hincl_y] at ha
    let s := (K.unperturbedContraction 𝒱 R).perturbationSeries
      (K.totalBoundary R - K.matchingDiff 𝒱 R) (Finsupp.single ⟨n, y.1⟩ 1)
    change z ∈ ((K.unperturbedContraction 𝒱 R).homotopy s).support at ha
    rw [← Finsupp.sum_single s, Finsupp.sum, map_sum] at ha
    obtain ⟨w, hw_supp, hz_w⟩ := Finset.mem_biUnion.mp
      (Finset.mem_of_subset (support_finset_sum_subset _ _) ha)
    have hw_deg := perturbationSeries_degree_sub_one K 𝒱 R hfin hgrad ⟨n, y.1⟩ w hw_supp
    rw [← Finsupp.smul_single_one, map_smul] at hz_w
    replace hz_w := Finset.mem_of_subset Finsupp.support_smul hz_w
    rcases w with ⟨wd, σw⟩
    simp only [unperturbedContraction_homotopy, matchingHomotopy_single] at hz_w
    split_ifs at hz_w with hp
    · have hmem := Finset.mem_singleton.mp
        (Finset.mem_of_subset Finsupp.support_single_subset
          (Finset.mem_of_subset Finsupp.support_smul hz_w))
      subst hmem; dsimp at hw_deg ⊢; omega
    · simp at hz_w

/-- Every basis element in the support of the perturbed projection has the same dimension. -/
theorem thomSmaleSpecialContraction_proj_degree (R : Type v) [Ring R]
    (hfin : K.faces.Finite) (hgrad : IsGradientVectorField K 𝒱) {n : ℕ}
    (x : K.Cell n) (z : Σ d : ℕ, K.CritCell 𝒱 d)
    (hz : z ∈ ((K.thomSmaleSpecialContraction 𝒱 R hfin hgrad).proj
      (Finsupp.single ⟨n, x⟩ 1)).support) :
    z.1 = n := by
  classical
  have hδ_sq : (K.matchingDiff 𝒱 R + (K.totalBoundary R - K.matchingDiff 𝒱 R)) ∘ₗ
      (K.matchingDiff 𝒱 R + (K.totalBoundary R - K.matchingDiff 𝒱 R)) =
      K.matchingDiff 𝒱 R ∘ₗ K.matchingDiff 𝒱 R := by
    rw [add_sub_cancel, totalBoundary_comp_self K R, matchingDiff_comp_self K 𝒱 R]
  have heq_proj : (K.thomSmaleSpecialContraction 𝒱 R hfin hgrad).proj =
      (K.unperturbedContraction 𝒱 R).proj -
        (K.unperturbedContraction 𝒱 R).proj ∘ₗ
          (K.unperturbedContraction 𝒱 R).perturbationSeries
            (K.totalBoundary R - K.matchingDiff 𝒱 R) ∘ₗ
          (K.unperturbedContraction 𝒱 R).homotopy := by
    have hcopy := TauCeti.LinearSpecialContraction.copy_proj
      (c := (K.unperturbedContraction 𝒱 R).perturbOfLocallyNilpotent hδ_sq
        (delta_mul_homotopy_nilpotent K 𝒱 R hfin hgrad))
      (add_sub_cancel _ _)
      (perturb_diff_eq_totalThomSmale K 𝒱 R hfin hgrad)
    exact hcopy.trans (TauCeti.LinearSpecialContraction.perturbOfLocallyNilpotent_proj
      (c := K.unperturbedContraction 𝒱 R) (δ := K.totalBoundary R - K.matchingDiff 𝒱 R)
      hδ_sq (delta_mul_homotopy_nilpotent K 𝒱 R hfin hgrad))
  rw [heq_proj, LinearMap.sub_apply] at hz
  rcases Finset.mem_union.mp (Finset.mem_of_subset Finsupp.support_sub hz) with ha | ha
  · simp only [unperturbedContraction_proj, critProj_single] at ha
    split_ifs at ha with hc
    · have hmem := Finset.mem_singleton.mp (Finset.mem_of_subset Finsupp.support_single_subset ha)
      subst hmem; rfl
    · simp at ha
  · simp only [LinearMap.comp_apply] at ha
    have hhom_x : (K.unperturbedContraction 𝒱 R).homotopy (Finsupp.single ⟨n, x⟩ 1) =
        if h : ∃ τ : K.Cell (n + 1), (x.1, τ.1) ∈ 𝒱.pairs then
          let τ := Classical.choose h
          (Simplotope.incidence τ.1 x.1 : R) • Finsupp.single ⟨n + 1, τ⟩ 1
        else 0 := by
      simp only [unperturbedContraction_homotopy, matchingHomotopy_single]
    rw [hhom_x] at ha
    split_ifs at ha with hp
    · set τ := Classical.choose hp
      rw [map_smul, map_smul] at ha
      replace ha := Finset.mem_of_subset Finsupp.support_smul ha
      set s := (K.unperturbedContraction 𝒱 R).perturbationSeries
        (K.totalBoundary R - K.matchingDiff 𝒱 R) (Finsupp.single ⟨n + 1, τ⟩ 1)
      rw [← Finsupp.sum_single s, Finsupp.sum, map_sum] at ha
      obtain ⟨w, hw_supp, hz_w⟩ := Finset.mem_biUnion.mp
        (Finset.mem_of_subset (support_finset_sum_subset _ _) ha)
      have hw_deg := perturbationSeries_degree_sub_one K 𝒱 R hfin hgrad ⟨n + 1, τ⟩ w hw_supp
      rw [← Finsupp.smul_single_one, map_smul] at hz_w
      replace hz_w := Finset.mem_of_subset Finsupp.support_smul hz_w
      rcases w with ⟨wd, σw⟩
      simp only [unperturbedContraction_proj, critProj_single] at hz_w
      split_ifs at hz_w with hc
      · have hmem := Finset.mem_singleton.mp
          (Finset.mem_of_subset Finsupp.support_single_subset hz_w)
        subst hmem; dsimp at hw_deg ⊢; omega
      · simp at hz_w
    · simp at ha

/-- Every basis element in the support of the perturbed homotopy raises dimension by `1`. -/
theorem thomSmaleSpecialContraction_homotopy_degree (R : Type v) [Ring R]
    (hfin : K.faces.Finite) (hgrad : IsGradientVectorField K 𝒱) {n : ℕ}
    (x : K.Cell n) (z : Σ d : ℕ, K.Cell d)
    (hz : z ∈ ((K.thomSmaleSpecialContraction 𝒱 R hfin hgrad).homotopy
      (Finsupp.single ⟨n, x⟩ 1)).support) :
    z.1 = n + 1 := by
  classical
  have hδ_sq : (K.matchingDiff 𝒱 R + (K.totalBoundary R - K.matchingDiff 𝒱 R)) ∘ₗ
      (K.matchingDiff 𝒱 R + (K.totalBoundary R - K.matchingDiff 𝒱 R)) =
      K.matchingDiff 𝒱 R ∘ₗ K.matchingDiff 𝒱 R := by
    rw [add_sub_cancel, totalBoundary_comp_self K R, matchingDiff_comp_self K 𝒱 R]
  have heq_h : (K.thomSmaleSpecialContraction 𝒱 R hfin hgrad).homotopy =
      (K.unperturbedContraction 𝒱 R).homotopy -
        (K.unperturbedContraction 𝒱 R).homotopy ∘ₗ
          (K.unperturbedContraction 𝒱 R).perturbationSeries
            (K.totalBoundary R - K.matchingDiff 𝒱 R) ∘ₗ
          (K.unperturbedContraction 𝒱 R).homotopy := by
    have hcopy := TauCeti.LinearSpecialContraction.copy_homotopy
      (c := (K.unperturbedContraction 𝒱 R).perturbOfLocallyNilpotent hδ_sq
        (delta_mul_homotopy_nilpotent K 𝒱 R hfin hgrad))
      (add_sub_cancel _ _)
      (perturb_diff_eq_totalThomSmale K 𝒱 R hfin hgrad)
    exact hcopy.trans (TauCeti.LinearSpecialContraction.perturbOfLocallyNilpotent_homotopy
      (c := K.unperturbedContraction 𝒱 R) (δ := K.totalBoundary R - K.matchingDiff 𝒱 R)
      hδ_sq (delta_mul_homotopy_nilpotent K 𝒱 R hfin hgrad))
  rw [heq_h, LinearMap.sub_apply] at hz
  rcases Finset.mem_union.mp (Finset.mem_of_subset Finsupp.support_sub hz) with ha | ha
  · simp only [unperturbedContraction_homotopy, matchingHomotopy_single] at ha
    split_ifs at ha with hp
    · have hmem := Finset.mem_singleton.mp
        (Finset.mem_of_subset Finsupp.support_single_subset (Finsupp.support_smul ha))
      subst hmem; rfl
    · simp at ha
  · simp only [LinearMap.comp_apply] at ha
    have hhom_x : (K.unperturbedContraction 𝒱 R).homotopy (Finsupp.single ⟨n, x⟩ 1) =
        if h : ∃ τ : K.Cell (n + 1), (x.1, τ.1) ∈ 𝒱.pairs then
          let τ := Classical.choose h
          (Simplotope.incidence τ.1 x.1 : R) • Finsupp.single ⟨n + 1, τ⟩ 1
        else 0 := by
      simp only [unperturbedContraction_homotopy, matchingHomotopy_single]
    rw [hhom_x] at ha
    split_ifs at ha with hp
    · set τ := Classical.choose hp
      rw [map_smul, map_smul] at ha
      replace ha := Finset.mem_of_subset Finsupp.support_smul ha
      set s := (K.unperturbedContraction 𝒱 R).perturbationSeries
        (K.totalBoundary R - K.matchingDiff 𝒱 R) (Finsupp.single ⟨n + 1, τ⟩ 1)
      rw [← Finsupp.sum_single s, Finsupp.sum, map_sum] at ha
      obtain ⟨w, hw_supp, hz_w⟩ := Finset.mem_biUnion.mp
        (Finset.mem_of_subset (support_finset_sum_subset _ _) ha)
      have hw_deg := perturbationSeries_degree_sub_one K 𝒱 R hfin hgrad ⟨n + 1, τ⟩ w hw_supp
      rw [← Finsupp.smul_single_one, map_smul] at hz_w
      replace hz_w := Finset.mem_of_subset Finsupp.support_smul hz_w
      rcases w with ⟨wd, σw⟩
      simp only [unperturbedContraction_homotopy, matchingHomotopy_single] at hz_w
      split_ifs at hz_w with hp2
      · have hmem := Finset.mem_singleton.mp
          (Finset.mem_of_subset Finsupp.support_single_subset
            (Finset.mem_of_subset Finsupp.support_smul hz_w))
        subst hmem; dsimp at hw_deg ⊢; omega
      · simp at hz_w
    · simp at ha

/-- **Forman--Kozlov Homology Equivalence**: for any finite simplotopal complex `K` with a
gradient vector field `𝒱`, the `q`-th simplotopal homology `ℍ_q(K; R)` is canonically `R`-linearly
isomorphic to the `q`-th Thom--Smale homology `ℍ_q^𝒱(K; R)`. -/
def thomSmaleHomologyEquiv (R : Type v) [Ring R] (hfin : K.faces.Finite)
    (hgrad : IsGradientVectorField K 𝒱) (q : ℕ) :
    K.Homology R q ≃ₗ[R] K.ThomSmaleHomology 𝒱 R hfin hgrad q := by
  classical
  let cTot := K.thomSmaleSpecialContraction 𝒱 R hfin hgrad
  let embC (n : ℕ) : K.Chain R n →ₗ[R] K.TotalChain R :=
    Finsupp.linearCombination R fun σ ↦ Finsupp.single ⟨n, σ⟩ 1
  let prjC (n : ℕ) : K.TotalChain R →ₗ[R] K.Chain R n :=
    Finsupp.linearCombination R fun z ↦
      if h : z.1 = n then Finsupp.single (h ▸ z.2) 1 else 0
  let embT (n : ℕ) : K.ThomSmaleChain 𝒱 R n →ₗ[R] K.TotalThomSmaleChain 𝒱 R :=
    Finsupp.linearCombination R fun σ ↦ Finsupp.single ⟨n, σ⟩ 1
  let prjT (n : ℕ) : K.TotalThomSmaleChain 𝒱 R →ₗ[R] K.ThomSmaleChain 𝒱 R n :=
    Finsupp.linearCombination R fun z ↦
      if h : z.1 = n then Finsupp.single (h ▸ z.2) 1 else 0
  have hdeg_incl := @thomSmaleSpecialContraction_incl_degree _ _ _ K 𝒱 R _ hfin hgrad
  have hdeg_proj := @thomSmaleSpecialContraction_proj_degree _ _ _ K 𝒱 R _ hfin hgrad
  have hdeg_homotopy := @thomSmaleSpecialContraction_homotopy_degree _ _ _ K 𝒱 R _ hfin hgrad
  have hembC_prjC : ∀ (n : ℕ) (u : K.TotalChain R),
      (∀ z ∈ u.support, z.1 = n) → embC n (prjC n u) = u := by
    intro n u hu
    conv_lhs => rw [← Finsupp.sum_single u]
    conv_rhs => rw [← Finsupp.sum_single u, Finsupp.sum]
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzn := hu z hz
    simp only [prjC, embC, Finsupp.linearCombination_single, one_smul, dite_eq_left hzn, map_smul]
    rcases z with ⟨d, c⟩; dsimp at hzn; subst hzn; exact Finsupp.smul_single_one _ _
  have hembT_prjT : ∀ (n : ℕ) (u : K.TotalThomSmaleChain 𝒱 R),
      (∀ z ∈ u.support, z.1 = n) → embT n (prjT n u) = u := by
    intro n u hu
    conv_lhs => rw [← Finsupp.sum_single u]
    conv_rhs => rw [← Finsupp.sum_single u, Finsupp.sum]
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzn := hu z hz
    simp only [prjT, embT, Finsupp.linearCombination_single, one_smul, dite_eq_left hzn, map_smul]
    rcases z with ⟨d, c⟩; dsimp at hzn; subst hzn; exact Finsupp.smul_single_one _ _
  have hprjC_embC : ∀ (n : ℕ) (x : K.Chain R n), prjC n (embC n x) = x := by
    intro n x
    conv_lhs => rw [← Finsupp.sum_single x]
    conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum]
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [prjC, embC]
  have hprjT_embT : ∀ (n : ℕ) (x : K.ThomSmaleChain 𝒱 R n), prjT n (embT n x) = x := by
    intro n x
    conv_lhs => rw [← Finsupp.sum_single x]
    conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum]
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [prjT, embT]
  have hembC_inj : ∀ n : ℕ, Function.Injective (embC n) := fun n x y hxy ↦
    (hprjC_embC n x).symm.trans ((congrArg (prjC n) hxy).trans (hprjC_embC n y))
  have hembT_inj : ∀ n : ℕ, Function.Injective (embT n) := fun n x y hxy ↦
    (hprjT_embT n x).symm.trans ((congrArg (prjT n) hxy).trans (hprjT_embT n y))
  let incl_n (n : ℕ) : K.ThomSmaleChain 𝒱 R n →ₗ[R] K.Chain R n :=
    prjC n ∘ₗ cTot.incl ∘ₗ embT n
  let proj_n (n : ℕ) : K.Chain R n →ₗ[R] K.ThomSmaleChain 𝒱 R n :=
    prjT n ∘ₗ cTot.proj ∘ₗ embC n
  let h_n (n : ℕ) : K.Chain R n →ₗ[R] K.Chain R (n + 1) :=
    prjC (n + 1) ∘ₗ cTot.homotopy ∘ₗ embC n
  have hincl_lift : ∀ n : ℕ, embC n ∘ₗ incl_n n = cTot.incl ∘ₗ embT n := by
    intro n
    refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, incl_n, embT,
      Finsupp.linearCombination_single, one_smul]
    exact hembC_prjC n _ (hdeg_incl y)
  have hproj_lift : ∀ n : ℕ, embT n ∘ₗ proj_n n = cTot.proj ∘ₗ embC n := by
    intro n
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, proj_n, embC,
      Finsupp.linearCombination_single, one_smul]
    exact hembT_prjT n _ (hdeg_proj x)
  have hh_lift : ∀ n : ℕ, embC (n + 1) ∘ₗ h_n n = cTot.homotopy ∘ₗ embC n := by
    intro n
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, h_n, embC,
      Finsupp.linearCombination_single, one_smul]
    exact hembC_prjC (n + 1) _ (hdeg_homotopy x)
  have hdC_lift : ∀ n : ℕ, embC n ∘ₗ K.boundary R n = K.totalBoundary R ∘ₗ embC (n + 1) := by
    intro n
    refine Finsupp.lhom_ext' fun τ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, embC,
      Finsupp.linearCombination_single, one_smul, boundary_single, one_mul, map_sum, map_smul,
      totalBoundary_single_succ K R]
  have hdT_lift : ∀ n : ℕ,
      embT n ∘ₗ K.thomSmaleBoundary 𝒱 R hfin hgrad n =
        K.totalThomSmaleBoundary 𝒱 R hfin hgrad ∘ₗ embT (n + 1) := by
    intro n
    refine Finsupp.lhom_ext' fun τ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, embT,
      Finsupp.linearCombination_single, one_smul,
      totalThomSmaleBoundary_single_succ K 𝒱 R hfin hgrad]
    have : Finite (K.Cell n) :=
      (Set.Finite.subset (t := {x | x ∈ K ∧ x.dim = n}) hfin fun _ hx ↦ hx.1).to_subtype
    let _ : Fintype (K.CritCell 𝒱 n) := Fintype.ofFinite _
    rw [thomSmaleBoundary_single, map_sum]
    simp
  have hchain_incl : ∀ n : ℕ, K.boundary R n ∘ₗ incl_n (n + 1) =
      incl_n n ∘ₗ K.thomSmaleBoundary 𝒱 R hfin hgrad n := by
    intro n
    refine LinearMap.ext fun y ↦ hembC_inj n ?_
    calc
      embC n (K.boundary R n (incl_n (n + 1) y))
        = K.totalBoundary R (embC (n + 1) (incl_n (n + 1) y)) :=
          DFunLike.congr_fun (hdC_lift n) _
      _ = K.totalBoundary R (cTot.incl (embT (n + 1) y)) := by
          rw [show embC (n + 1) (incl_n (n + 1) y) = cTot.incl (embT (n + 1) y) from
            DFunLike.congr_fun (hincl_lift (n + 1)) y]
      _ = cTot.incl (K.totalThomSmaleBoundary 𝒱 R hfin hgrad (embT (n + 1) y)) :=
          DFunLike.congr_fun cTot.dM_comp_incl _
      _ = cTot.incl (embT n (K.thomSmaleBoundary 𝒱 R hfin hgrad n y)) := by
          rw [← show embT n (K.thomSmaleBoundary 𝒱 R hfin hgrad n y) =
            K.totalThomSmaleBoundary 𝒱 R hfin hgrad (embT (n + 1) y) from
            DFunLike.congr_fun (hdT_lift n) y]
      _ = embC n (incl_n n (K.thomSmaleBoundary 𝒱 R hfin hgrad n y)) :=
          (DFunLike.congr_fun (hincl_lift n) _).symm
  have hchain_proj : ∀ n : ℕ, K.thomSmaleBoundary 𝒱 R hfin hgrad n ∘ₗ proj_n (n + 1) =
      proj_n n ∘ₗ K.boundary R n := by
    intro n
    refine LinearMap.ext fun x ↦ hembT_inj n ?_
    calc
      embT n (K.thomSmaleBoundary 𝒱 R hfin hgrad n (proj_n (n + 1) x))
        = K.totalThomSmaleBoundary 𝒱 R hfin hgrad
            (embT (n + 1) (proj_n (n + 1) x)) :=
          DFunLike.congr_fun (hdT_lift n) _
      _ = K.totalThomSmaleBoundary 𝒱 R hfin hgrad (cTot.proj (embC (n + 1) x)) := by
          rw [show embT (n + 1) (proj_n (n + 1) x) = cTot.proj (embC (n + 1) x) from
            DFunLike.congr_fun (hproj_lift (n + 1)) x]
      _ = cTot.proj (K.totalBoundary R (embC (n + 1) x)) :=
          (DFunLike.congr_fun cTot.proj_comp_dM _).symm
      _ = cTot.proj (embC n (K.boundary R n x)) := by
          rw [← show embC n (K.boundary R n x) = K.totalBoundary R (embC (n + 1) x) from
            DFunLike.congr_fun (hdC_lift n) x]
      _ = embT n (proj_n n (K.boundary R n x)) :=
          (DFunLike.congr_fun (hproj_lift n) _).symm
  have hproj_incl_n : ∀ n : ℕ, proj_n n ∘ₗ incl_n n = LinearMap.id := by
    intro n
    refine LinearMap.ext fun y ↦ hembT_inj n ?_
    calc
      embT n (proj_n n (incl_n n y)) = cTot.proj (embC n (incl_n n y)) :=
        DFunLike.congr_fun (hproj_lift n) _
      _ = cTot.proj (cTot.incl (embT n y)) := by
        rw [show embC n (incl_n n y) = cTot.incl (embT n y) from
          DFunLike.congr_fun (hincl_lift n) y]
      _ = embT n y := DFunLike.congr_fun cTot.proj_comp_incl _
  have hhomotopy_n : ∀ (n : ℕ) (x : K.Chain R n),
      x - incl_n n (proj_n n x) =
        K.boundary R n (h_n n x) +
          match (motive := ∀ k, K.Chain R k → K.Chain R k) n, x with
          | 0, _ => 0
          | m + 1, x => h_n m (K.boundary R m x) := by
    intro n x
    refine hembC_inj n ?_
    have h1 := DFunLike.congr_fun cTot.dM_comp_homotopy_add_homotopy_comp_dM (embC n x)
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.add_apply] at h1
    rw [map_sub,
      show embC n (incl_n n (proj_n n x)) = cTot.incl (embT n (proj_n n x)) from
        DFunLike.congr_fun (hincl_lift n) _,
      show embT n (proj_n n x) = cTot.proj (embC n x) from
        DFunLike.congr_fun (hproj_lift n) x,
      ← h1, map_add,
      show embC n (K.boundary R n (h_n n x)) = K.totalBoundary R (embC (n + 1) (h_n n x)) from
        DFunLike.congr_fun (hdC_lift n) _,
      show embC (n + 1) (h_n n x) = cTot.homotopy (embC n x) from
        DFunLike.congr_fun (hh_lift n) x]
    congr 1
    cases n with
    | zero =>
      have hd0 : K.totalBoundary R (embC 0 x) = 0 := by
        conv_lhs => rw [← Finsupp.sum_single x]
        rw [Finsupp.sum, map_sum, map_sum]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        simp only [embC, Finsupp.linearCombination_single, map_smul,
          totalBoundary_single_zero, smul_zero]
      rw [hd0, map_zero, map_zero]
    | succ m =>
      rw [← show embC m (K.boundary R m x) = K.totalBoundary R (embC (m + 1) x) from
        DFunLike.congr_fun (hdC_lift m) x,
        show embC (m + 1) (h_n m (K.boundary R m x)) =
          cTot.homotopy (embC m (K.boundary R m x)) from
          DFunLike.congr_fun (hh_lift m) _]
  have hker_proj : ∀ x ∈ LinearMap.ker (K.outBoundary R q),
      proj_n q x ∈ LinearMap.ker (K.thomSmaleOutBoundary 𝒱 R hfin hgrad q) := by
    intro x hx; cases q with
    | zero => simp only [thomSmaleOutBoundary_zero, LinearMap.mem_ker, LinearMap.zero_apply]
    | succ m =>
      have h1 := DFunLike.congr_fun (hchain_proj m) x
      simp only [LinearMap.coe_comp, Function.comp_apply] at h1
      rw [LinearMap.mem_ker] at hx ⊢
      exact h1.trans ((congrArg (proj_n m) hx).trans (map_zero _))
  have hker_incl : ∀ y ∈ LinearMap.ker (K.thomSmaleOutBoundary 𝒱 R hfin hgrad q),
      incl_n q y ∈ LinearMap.ker (K.outBoundary R q) := by
    intro y hy; cases q with
    | zero => simp only [outBoundary_zero, LinearMap.mem_ker, LinearMap.zero_apply]
    | succ m =>
      have h1 := DFunLike.congr_fun (hchain_incl m) y
      simp only [LinearMap.coe_comp, Function.comp_apply] at h1
      rw [LinearMap.mem_ker] at hy ⊢
      exact h1.trans ((congrArg (incl_n m) hy).trans (map_zero _))
  let φ : LinearMap.ker (K.outBoundary R q) →ₗ[R]
      LinearMap.ker (K.thomSmaleOutBoundary 𝒱 R hfin hgrad q) :=
    { toFun := fun x ↦ ⟨proj_n q x.1, hker_proj x.1 x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let ψ : LinearMap.ker (K.thomSmaleOutBoundary 𝒱 R hfin hgrad q) →ₗ[R]
      LinearMap.ker (K.outBoundary R q) :=
    { toFun := fun y ↦ ⟨incl_n q y.1, hker_incl y.1 y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let toFun : K.Homology R q →ₗ[R] K.ThomSmaleHomology 𝒱 R hfin hgrad q :=
    Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ φ) (by
      rintro ⟨x, hx⟩ hmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hmem
      obtain ⟨z, rfl⟩ := hmem
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range, φ, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨proj_n (q + 1) z, DFunLike.congr_fun (hchain_proj q) z⟩)
  let invFun : K.ThomSmaleHomology 𝒱 R hfin hgrad q →ₗ[R] K.Homology R q :=
    Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ ψ) (by
      rintro ⟨y, hy⟩ hmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hmem
      obtain ⟨z, rfl⟩ := hmem
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range, ψ, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨incl_n (q + 1) z, DFunLike.congr_fun (hchain_incl q) z⟩)
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · ext ⟨y, hy⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, toFun, invFun, Submodule.liftQ_apply,
      Submodule.mkQ_apply, LinearMap.id_apply, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.coe_subtype, φ, ψ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub]
    have h1 := DFunLike.congr_fun (hproj_incl_n q) y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at h1
    rw [h1, sub_self]; exact Submodule.zero_mem _
  · ext ⟨x, hx⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, toFun, invFun, Submodule.liftQ_apply,
      Submodule.mkQ_apply, LinearMap.id_apply, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.coe_subtype, LinearMap.mem_range, φ, ψ, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_sub]
    refine ⟨-h_n q x, ?_⟩
    have hh := hhomotopy_n q x
    have hb_zero :
        (match (motive := ∀ k, K.Chain R k → K.Chain R k) q, x with
          | 0, _ => 0 | m + 1, x => h_n m (K.boundary R m x)) = 0 := by
      cases q with
      | zero => rfl
      | succ m =>
        have hxm : K.boundary R m x = 0 := LinearMap.mem_ker.mp hx
        dsimp only; rw [hxm, map_zero]
    rw [hb_zero, add_zero] at hh; rw [map_neg, ← hh]; abel
end FormanKozlov
end SimplotopalComplex
end Simplotopal
