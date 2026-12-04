module

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.IPSet.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

import PaperLib.Combinatorics.Ramsey.Folkman

/-!
# Additive Sums and Products of Sums in Multiplicatively Central Sets

This module develops additive finite-sum configurations inside multiplicatively piecewise syndetic
sets in `ℕ+` and Bowen's products-of-sums structure theorem for multiplicatively central sets in
`ℕ+`:

1. **Positive-integer nonempty finite sums (`PNat.finsetSum`)**: Nonempty `Finset`-sums in `ℕ+`
   together with natural-number coercion and singleton evaluation.
2. **Additive finite sums in multiplicatively piecewise syndetic sets**: Combining the structural
   characterization of `Set.IsPiecewiseSyndeticSet` with the quantitative multicolor Folkman bound
   (`Combinatorics.exists_folkman_bound_fin`), every multiplicatively piecewise syndetic set
   `D ⊆ ℕ+` contains arbitrarily large finite sets above any prescribed lower bound whose nonempty
   subset sums all lie in `D` (`Set.IsPiecewiseSyndeticSet.exists_finset_card_fs_subset_pnat`),
   and hence contains additive `IP_n`-sets of every length
   (`Set.IsPiecewiseSyndeticSet.exists_isIPrSet_subset_pnat`).
3. **Products-of-sums in multiplicatively central sets**: Every multiplicatively central set
   `C ⊆ ℕ+` admits a sequence of pairwise disjoint finite subsets `S i ⊆ ℕ+` of prescribed
   cardinalities such that every nonempty finite product of nonempty subset sums from distinct `S i`
   belongs to `C` (`Set.IsCentralSet.exists_pairwiseDisjoint_finset_nat_prod_sum_mem`,
   `Set.IsCentralSet.exists_pairwiseDisjoint_finset_prod_sum_mem`,
   `Set.IsCentralSet.exists_finset_seq_prod_inter_sum_mem`), yielding sequences of additive
   `IP_{n m}`-sets whose nonempty cross-products lie in `C`
   (`Set.IsCentralSet.exists_isIPrSet_seq_prod_mem`).
4. **Concrete nontrivial witnesses and sharpness**: Even positive integers form a proper
   multiplicatively thick and central subset of `ℕ+` omitting `1` (establishing sharpness of the
   nonemptiness hypothesis on index sets), whereas odd positive integers fail to be multiplicatively
   central.

## Main declarations

- `PNat.finsetSum`, `PNat.finsetSum_def`, `PNat.coe_finsetSum`, `PNat.finsetSum_singleton`.
- `Set.IsPiecewiseSyndeticSet.exists_finset_card_fs_subset_pnat`,
  `Set.IsPiecewiseSyndeticSet.exists_isIPrSet_subset_pnat`.
- `Set.IsCentralSet.exists_pairwiseDisjoint_finset_nat_prod_sum_mem`,
  `Set.IsCentralSet.exists_pairwiseDisjoint_finset_prod_sum_mem`,
  `Set.IsCentralSet.exists_finset_seq_prod_inter_sum_mem`,
  `Set.IsCentralSet.exists_isIPrSet_seq_prod_mem`.
- `Set.isThickSet_even_pnat`, `Set.isCentralSet_even_pnat`,
  `Set.exists_isCentralSet_one_notMem_pnat`, `Set.not_isCentralSet_odd_pnat`.
-/

public section

open scoped Finset

/-! ### 1. Nonempty Finite Sums in `ℕ+` -/

namespace PNat

/-- The sum of a nonempty finite set `F : Finset ℕ+` of positive integers as an element of `ℕ+`. -/
@[expose] def finsetSum (F : Finset ℕ+) (hF : F.Nonempty) : ℕ+ :=
  ⟨∑ x ∈ F, (x : ℕ), Finset.sum_pos (fun x _ ↦ x.2) hF⟩

/-- Definitional unfolding of `PNat.finsetSum`. -/
theorem finsetSum_def (F : Finset ℕ+) (hF : F.Nonempty) :
    finsetSum F hF = ⟨∑ x ∈ F, (x : ℕ), Finset.sum_pos (fun x _ ↦ x.2) hF⟩ := rfl

@[simp, grind =]
theorem coe_finsetSum (F : Finset ℕ+) (hF : F.Nonempty) :
    ((finsetSum F hF : ℕ+) : ℕ) = ∑ x ∈ F, (x : ℕ) := rfl

@[simp, grind =]
theorem finsetSum_singleton (a : ℕ+) (hF : ({a} : Finset ℕ+).Nonempty) :
    finsetSum {a} hF = a :=
  PNat.coe_inj.mp (by simp)

end PNat

namespace Set

open PaperLib.Set (IsCentralSet isCentralSet_iff_exists_mem_minimalIdeal_idempotent
  isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal)

/-! ### 2. Additive Finite Sums Inside Multiplicatively Piecewise Syndetic Sets -/

section PiecewiseSyndeticSums

private lemma isIPrSet_of_card_fs_subset {D : Set ℕ+} {S : Finset ℕ+} {n : ℕ}
    (hcard : S.card = n)
    (hsum : ∀ (F : Finset ℕ+) (hF : F.Nonempty), F ⊆ S → PNat.finsetSum F hF ∈ D) :
    ∃ I : Set ℕ+, I.IsIPrSet n ∧ I ⊆ D := by
  let e : Fin n ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let emb : Fin n ↪ ℕ+ := ⟨fun j ↦ (e j).1, fun i j hij ↦ e.injective (Subtype.ext hij)⟩
  refine ⟨{y : ℕ+ | Hindman.FSFin emb y}, ⟨emb, fun _ hs ↦ hs⟩, fun y hy ↦ ?_⟩
  obtain ⟨H, hH, hH_eq⟩ := Hindman.fsFin_pnat_iff_exists_finsetSum.mp hy
  have hsub : H.map emb ⊆ S := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    exact (e j).2
  have hyeq : y = PNat.finsetSum (H.map emb) hH.map :=
    PNat.coe_inj.mp (by rw [PNat.coe_finsetSum, Finset.sum_map, ← hH_eq])
  exact hyeq ▸ hsum (H.map emb) hH.map hsub

/-- Every multiplicatively piecewise syndetic subset `D ⊆ ℕ+` contains, for any cardinality `n : ℕ`
and lower bound `M : ℕ`, a finite subset `S : Finset ℕ+` of cardinality `n` with all elements
strictly greater than `M` whose nonempty subset sums all belong to `D`. -/
theorem IsPiecewiseSyndeticSet.exists_finset_card_fs_subset_pnat {D : Set ℕ+}
    (hD : D.IsPiecewiseSyndeticSet) (n M : ℕ) :
    ∃ S : Finset ℕ+, S.card = n ∧ (∀ x ∈ S, M < (x : ℕ)) ∧
      ∀ (F : Finset ℕ+) (hF : F.Nonempty), F ⊆ S → PNat.finsetSum F hF ∈ D := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | _
  · refine ⟨∅, Finset.card_empty, fun _ hx ↦ absurd hx (Finset.notMem_empty _),
      fun F hF hsub ↦ absurd (Finset.subset_empty.mp hsub) hF.ne_empty⟩
  · obtain ⟨G, hGne, hT⟩ := isPiecewiseSyndeticSet_iff.mp hD
    have _ : Finite G := G.finite_toSet
    obtain ⟨N, _, hFolk⟩ := Combinatorics.exists_folkman_bound_fin (κ := G) n
    let scale : {m : ℕ // m ∈ Finset.Icc 1 N} → ℕ+ := fun m ↦
      ⟨(M + 1) * m.1, Nat.mul_pos (Nat.succ_pos M) (Finset.mem_Icc.mp m.2).1⟩
    let K : Finset ℕ+ := (Finset.Icc 1 N).attach.image scale
    obtain ⟨s, hs⟩ := isThickSet_iff.mp hT K
    have hmem : ∀ (m : ℕ) (hm : 1 ≤ m ∧ m ≤ N),
        ∃ g : G, g.1 * (⟨(M + 1) * m, Nat.mul_pos (Nat.succ_pos M) hm.1⟩ * s) ∈ D := by
      intro m hm
      have hkK : (⟨(M + 1) * m, Nat.mul_pos (Nat.succ_pos M) hm.1⟩ : ℕ+) ∈ K :=
        Finset.mem_image.mpr ⟨⟨m, Finset.mem_Icc.mpr hm⟩, Finset.mem_attach _ _, rfl⟩
      obtain ⟨g, hgG, hgs⟩ := Set.mem_iUnion₂.mp (hs _ hkK)
      exact ⟨⟨g, hgG⟩, mem_leftPreimageSet_iff.mp hgs⟩
    let gDef : G := ⟨hGne.choose, hGne.choose_spec⟩
    let c : ℕ → G := fun m ↦ if hm : 1 ≤ m ∧ m ≤ N then Classical.choose (hmem m hm) else gDef
    obtain ⟨gStar, u, hu_pos, hu_mono, hu_sum⟩ := hFolk c
    let term : Fin n → ℕ+ := fun j ↦
      gStar.1 * (⟨(M + 1) * u j, Nat.mul_pos (Nat.succ_pos M) (hu_pos j)⟩ * s)
    have hterm_inj : Function.Injective term := by
      intro i j hij
      have hval : (gStar.1 : ℕ) * (((M + 1) * u i) * (s : ℕ)) =
          (gStar.1 : ℕ) * (((M + 1) * u j) * (s : ℕ)) := congrArg PNat.val hij
      have h1 : ((M + 1) * u i) * (s : ℕ) = ((M + 1) * u j) * (s : ℕ) :=
        Nat.eq_of_mul_eq_mul_left gStar.1.pos hval
      have h2 : (M + 1) * u i = (M + 1) * u j := Nat.eq_of_mul_eq_mul_right s.pos h1
      exact hu_mono.injective (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos M) h2)
    let emb : Fin n ↪ ℕ+ := ⟨term, hterm_inj⟩
    refine ⟨Finset.univ.map emb, by simp, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      change M < (gStar.1 : ℕ) * (((M + 1) * u j) * (s : ℕ))
      have h1 : M + 1 ≤ (M + 1) * u j := Nat.le_mul_of_pos_right (M + 1) (hu_pos j)
      have h2 : (M + 1) * u j ≤ ((M + 1) * u j) * (s : ℕ) :=
        Nat.le_mul_of_pos_right _ s.pos
      have h3 : ((M + 1) * u j) * (s : ℕ) ≤ (gStar.1 : ℕ) * (((M + 1) * u j) * (s : ℕ)) :=
        Nat.le_mul_of_pos_left _ gStar.1.pos
      omega
    · intro F hF hFsub
      let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ emb j ∈ F
      have hJmap : J.map emb = F := by
        ext x
        dsimp only [J]
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun hxF ↦ ?_⟩
        · rintro ⟨_, hjF, rfl⟩; exact hjF
        · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hFsub hxF)
          exact ⟨j, hxF, rfl⟩
      have hJne : J.Nonempty := by
        obtain ⟨x, hxF⟩ := hF
        rw [← hJmap, Finset.mem_map] at hxF
        obtain ⟨j, hjJ, _⟩ := hxF
        exact ⟨j, hjJ⟩
      have hm_pos : 0 < ∑ j ∈ J, u j := Finset.sum_pos (fun j _ ↦ hu_pos j) hJne
      obtain ⟨hm_le, hcol⟩ := hu_sum J hJne
      have hm_bounds : 1 ≤ ∑ j ∈ J, u j ∧ ∑ j ∈ J, u j ≤ N := ⟨hm_pos, hm_le⟩
      have hc_eq : Classical.choose (hmem (∑ j ∈ J, u j) hm_bounds) = gStar := by
        simpa only [c, hm_bounds, and_self, ↓reduceDIte] using hcol
      have hDmem : gStar.1 * (⟨(M + 1) * ∑ j ∈ J, u j,
          Nat.mul_pos (Nat.succ_pos M) hm_pos⟩ * s) ∈ D := by
        rw [← hc_eq]
        exact Classical.choose_spec (hmem (∑ j ∈ J, u j) hm_bounds)
      have hsum_eq : PNat.finsetSum F hF =
          gStar.1 * (⟨(M + 1) * ∑ j ∈ J, u j, Nat.mul_pos (Nat.succ_pos M) hm_pos⟩ * s) := by
        apply PNat.coe_inj.mp
        rw [PNat.coe_finsetSum, ← hJmap, Finset.sum_map]
        change ∑ j ∈ J, (gStar.1 : ℕ) * (((M + 1) * u j) * (s : ℕ)) =
          (gStar.1 : ℕ) * (((M + 1) * ∑ j ∈ J, u j) * (s : ℕ))
        rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
      exact hsum_eq ▸ hDmem

/-- Every multiplicatively piecewise syndetic subset `D ⊆ ℕ+` contains an additive `IP_n`-set for
every `n : ℕ`. -/
theorem IsPiecewiseSyndeticSet.exists_isIPrSet_subset_pnat {D : Set ℕ+}
    (hD : D.IsPiecewiseSyndeticSet) (n : ℕ) :
    ∃ I : Set ℕ+, I.IsIPrSet n ∧ I ⊆ D := by
  obtain ⟨S, hcard, _, hsum⟩ := hD.exists_finset_card_fs_subset_pnat n 0
  exact isIPrSet_of_card_fs_subset hcard hsum

end PiecewiseSyndeticSums

/-! ### 3. Bowen's Products-of-Sums Theorem on Multiplicatively Central Sets -/

section ProductsOfSums

open scoped PaperLib.UltrafilterSemigroup

private def nonemptySubsetSums (A : Finset ℕ+) : Finset ℕ+ :=
  (A.powerset.filter Finset.Nonempty).attach.image fun F ↦
    PNat.finsetSum F.1 (Finset.mem_filter.mp F.2).2

private lemma mem_nonemptySubsetSums_iff {A : Finset ℕ+} {x : ℕ+} :
    x ∈ nonemptySubsetSums A ↔
      ∃ (F : Finset ℕ+) (hF : F.Nonempty), F ⊆ A ∧ x = PNat.finsetSum F hF := by
  simp only [nonemptySubsetSums, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨F, ⟨hFA, hFne⟩, hEq⟩ ↦ ⟨F, hFne, hFA, hEq.symm⟩,
    fun ⟨F, hFne, hFA, hEq⟩ ↦ ⟨F, ⟨hFA, hFne⟩, hEq.symm⟩⟩

private def prefixProdsOfSums : (k : ℕ) → (Fin k → Finset ℕ+) → Finset ℕ+
  | 0, _ => ∅
  | k + 1, S =>
    let P := prefixProdsOfSums k (Fin.init S)
    let W := nonemptySubsetSums (S (Fin.last k))
    P ∪ W ∪ (P ×ˢ W).image fun pq ↦ pq.1 * pq.2

private lemma filter_map_castSuccEmb_fin {k : ℕ} (I : Finset (Fin (k + 1)))
    (hlast : Fin.last k ∉ I) :
    (Finset.univ.filter fun j : Fin k ↦ j.castSucc ∈ I).map Fin.castSuccEmb = I := by
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine Fin.lastCases ⟨?_, fun h ↦ absurd h hlast⟩ (fun j' ↦ ?_) j
  · rintro ⟨q, _, hq⟩; exact absurd hq (Fin.castSucc_ne_last q)
  · exact ⟨fun ⟨q, hq, hqj⟩ ↦ Fin.castSucc_injective k hqj ▸ hq, fun hj ↦ ⟨j', hj, rfl⟩⟩

private lemma prod_mem_prefixProdsOfSums {k : ℕ} (S : Fin k → Finset ℕ+)
    (I : Finset (Fin k)) (hI : I.Nonempty) (a : Fin k → ℕ+)
    (ha : ∀ j ∈ I, a j ∈ nonemptySubsetSums (S j)) :
    ∏ j ∈ I, a j ∈ prefixProdsOfSums k S := by
  induction k with
  | zero =>
    obtain ⟨j, _⟩ := hI
    exact Fin.elim0 j
  | succ k ih =>
    let P := prefixProdsOfSums k (Fin.init S)
    let W := nonemptySubsetSums (S (Fin.last k))
    change ∏ j ∈ I, a j ∈ P ∪ W ∪ (P ×ˢ W).image fun pq ↦ pq.1 * pq.2
    let I' : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.castSucc ∈ I
    have ha' : ∀ j ∈ I', a j.castSucc ∈ nonemptySubsetSums (Fin.init S j) := fun j hj ↦
      ha j.castSucc (Finset.mem_filter.mp hj).2
    by_cases hlast : Fin.last k ∈ I
    · rcases I'.eq_empty_or_nonempty with hI'0 | hI'ne
      · have hIeq : I = {Fin.last k} := by
          ext j
          simp only [Finset.mem_singleton]
          refine Fin.lastCases (by simp [hlast]) (fun j' ↦ ?_) j
          simp only [Fin.castSucc_ne_last, iff_false]
          intro hj'
          have : j' ∈ I' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
          rw [hI'0] at this
          exact Finset.notMem_empty j' this
        rw [hIeq, Finset.prod_singleton]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (ha (Fin.last k) hlast))
      · have herase : I'.map Fin.castSuccEmb = I.erase (Fin.last k) := by
          have hfilt : (Finset.univ.filter fun j : Fin k ↦
              j.castSucc ∈ I.erase (Fin.last k)) = I' := by
            ext j; simp [I', Fin.castSucc_ne_last]
          rw [← hfilt]
          exact filter_map_castSuccEmb_fin (I.erase (Fin.last k)) (Finset.notMem_erase _ _)
        have hpP : ∏ j ∈ I', a j.castSucc ∈ P := ih (Fin.init S) I' hI'ne (fun j ↦ a j.castSucc) ha'
        have hwW : a (Fin.last k) ∈ W := ha (Fin.last k) hlast
        have hprod_eq : ∏ j ∈ I, a j = (∏ j ∈ I', a j.castSucc) * a (Fin.last k) := by
          rw [← Finset.mul_prod_erase I a hlast, ← herase, Finset.prod_map, mul_comm]
          rfl
        rw [hprod_eq]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(∏ j ∈ I', a j.castSucc, a (Fin.last k)), Finset.mem_product.mpr ⟨hpP, hwW⟩, rfl⟩)
    · have hIeq : I'.map Fin.castSuccEmb = I := filter_map_castSuccEmb_fin I hlast
      have hI'ne : I'.Nonempty := by
        obtain ⟨j, hj⟩ := hI
        rw [← hIeq, Finset.mem_map] at hj
        obtain ⟨q, hq, _⟩ := hj
        exact ⟨q, hq⟩
      rw [← hIeq, Finset.prod_map]
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (ih (Fin.init S) I' hI'ne (fun j ↦ a j.castSucc) ha'))

private structure StepState (n : ℕ → ℕ) (Cstar : Set ℕ+) (k : ℕ) where
  sets : Fin k → Finset ℕ+
  card_eq : ∀ j : Fin k, (sets j).card = n j.1
  pairDisj : Pairwise fun i j : Fin k ↦ Disjoint (sets i) (sets j)
  prods_subset : (prefixProdsOfSums k sets : Set ℕ+) ⊆ Cstar

private noncomputable def stepStateNext {n : ℕ → ℕ} {C : Set ℕ+} {e : Ultrafilter ℕ+}
    (heK : e ∈ Semigroup.minimalIdeal (Ultrafilter ℕ+)) (he_mul : e * e = e) (hCe : C ∈ e)
    {k : ℕ} (st : StepState n (Ultrafilter.betaStar e C) k) :
    StepState n (Ultrafilter.betaStar e C) (k + 1) :=
  let Cstar := Ultrafilter.betaStar e C
  let P := prefixProdsOfSums k st.sets
  let D : Set ℕ+ := Cstar ∩ ⋂ p ∈ P, leftPreimageSet p Cstar
  have hD_ps : D.IsPiecewiseSyndeticSet :=
    isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨e, heK,
      Filter.inter_mem (Ultrafilter.betaStar_mem_of_isIdempotentElem he_mul hCe) <|
        (Filter.biInter_finset_mem P).mpr fun p hp ↦
          Ultrafilter.leftPreimageSet_betaStar_mem he_mul (st.prods_subset hp)⟩
  let U : Finset ℕ+ := Finset.univ.biUnion st.sets
  let M : ℕ := U.sup PNat.val
  let hex := hD_ps.exists_finset_card_fs_subset_pnat (n k) M
  let T : Finset ℕ+ := Classical.choose hex
  have hT := Classical.choose_spec hex
  { sets := Fin.snoc st.sets T
    card_eq := fun j ↦
      Fin.lastCases (by simpa using hT.1) (fun j₀ ↦ by simpa using st.card_eq j₀) j
    pairDisj := by
      intro i j hij
      have hdisj_last : ∀ j₀ : Fin k, Disjoint (st.sets j₀) T := by
        intro j₀
        rw [Finset.disjoint_left]
        intro x hx₀ hxT
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hx₀⟩
        have hle : (x : ℕ) ≤ M := Finset.le_sup (f := PNat.val) hxU
        have hgt : M < (x : ℕ) := hT.2.1 x hxT
        omega
      revert hij
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j₀ _ ↦ ?_) j
        simpa using (hdisj_last j₀).symm
      · refine Fin.lastCases (fun _ ↦ by simpa using hdisj_last i₀) (fun j₀ hne ↦ ?_) j
        have hne₀ : i₀ ≠ j₀ := fun h ↦ hne (congrArg Fin.castSucc h)
        simpa using st.pairDisj hne₀
    prods_subset := by
      intro z hz
      have hinit : Fin.init (Fin.snoc (α := fun _ ↦ Finset ℕ+) st.sets T) = st.sets := by
        ext j; simp
      have hlast : Fin.snoc (α := fun _ ↦ Finset ℕ+) st.sets T (Fin.last k) = T := by
        simp
      change z ∈ prefixProdsOfSums (k + 1) (Fin.snoc st.sets T) at hz
      dsimp only [prefixProdsOfSums] at hz
      rw [hinit, hlast] at hz
      rcases Finset.mem_union.mp hz with hzPW | hzProd
      · rcases Finset.mem_union.mp hzPW with hzP | hzW
        · exact st.prods_subset hzP
        · obtain ⟨F, hF, hFT, rfl⟩ := mem_nonemptySubsetSums_iff.mp hzW
          exact (hT.2.2 F hF hFT).1
      · obtain ⟨⟨p, w⟩, hpw, rfl⟩ := Finset.mem_image.mp hzProd
        obtain ⟨hpP, hwW⟩ := Finset.mem_product.mp hpw
        obtain ⟨F, hF, hFT, rfl⟩ := mem_nonemptySubsetSums_iff.mp hwW
        have hwD := (hT.2.2 F hF hFT).2
        rw [Set.mem_iInter₂] at hwD
        exact mem_leftPreimageSet_iff.mp (hwD p hpP) }

/-- General products-of-sums theorem for arbitrary sequence cardinalities `n : ℕ → ℕ`: for every
multiplicatively central subset `C ⊆ ℕ+`, there exists a sequence of pairwise disjoint finite
subsets `S : ℕ → Finset ℕ+` with `(S k).card = n k` such that every nonempty product of nonempty
subset sums drawn from distinct `S k` belongs to `C`. -/
theorem IsCentralSet.exists_pairwiseDisjoint_finset_nat_prod_sum_mem {C : Set ℕ+}
    (hC : IsCentralSet C) (n : ℕ → ℕ) :
    ∃ S : ℕ → Finset ℕ+,
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ k : ℕ, (S k).card = n k) ∧
      ∀ (I : Finset ℕ), I.Nonempty → ∀ (a : ℕ → ℕ+),
        (∀ k ∈ I, ∃ (F : Finset ℕ+) (hF : F.Nonempty),
          F ⊆ S k ∧ a k = PNat.finsetSum F hF) →
        ∏ k ∈ I, a k ∈ C := by
  obtain ⟨e, heK, he_mul, hCe⟩ := isCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hC
  let st : (k : ℕ) → StepState n (Ultrafilter.betaStar e C) k :=
    Nat.rec ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun {i} ↦ Fin.elim0 i,
        fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
      fun _ ih ↦ stepStateNext heK he_mul hCe ih
  let S : ℕ → Finset ℕ+ := fun m ↦ (st (m + 1)).sets (Fin.last m)
  have hcoh : ∀ (k : ℕ) (j : Fin k), (st k).sets j = S j.1 := by
    intro k
    induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j
      refine Fin.lastCases rfl (fun j₀ ↦ ?_) j
      change Fin.snoc (α := fun _ ↦ Finset ℕ+) (st k).sets _ j₀.castSucc = S j₀.1
      rw [Fin.snoc_castSucc, ih j₀]
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i j hij
    let K : ℕ := max i j + 1
    have hi : i < K := Nat.lt_succ_of_le (le_max_left i j)
    have hj : j < K := Nat.lt_succ_of_le (le_max_right i j)
    have hne : (⟨i, hi⟩ : Fin K) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
    have hdisj : Disjoint ((st K).sets ⟨i, hi⟩) ((st K).sets ⟨j, hj⟩) := (st K).pairDisj hne
    rwa [hcoh K ⟨i, hi⟩, hcoh K ⟨j, hj⟩] at hdisj
  · intro k
    exact (st (k + 1)).card_eq (Fin.last k)
  · intro I hIne a ha
    let K : ℕ := I.sup id + 1
    let Ifin : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ j.1 ∈ I
    have hmap : Ifin.map ⟨Fin.val, Fin.val_injective⟩ = I := by
      ext m
      dsimp only [Ifin]
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, fun hmI ↦ ?_⟩
      · rintro ⟨j, hjI, rfl⟩; exact hjI
      · exact ⟨⟨m, Nat.lt_succ_of_le (Finset.le_sup (f := id) hmI)⟩, hmI, rfl⟩
    have hIfin_ne : Ifin.Nonempty := by
      obtain ⟨m, hmI⟩ := hIne
      exact ⟨⟨m, Nat.lt_succ_of_le (Finset.le_sup (f := id) hmI)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmI⟩⟩
    have ha_fin : ∀ j ∈ Ifin, a j.1 ∈ nonemptySubsetSums ((st K).sets j) := by
      intro j hj
      rw [hcoh K j, mem_nonemptySubsetSums_iff]
      exact ha j.1 (Finset.mem_filter.mp hj).2
    have hmem_prods : ∏ j ∈ Ifin, a j.1 ∈ prefixProdsOfSums K (st K).sets :=
      prod_mem_prefixProdsOfSums (st K).sets Ifin hIfin_ne (fun j ↦ a j.1) ha_fin
    have hprod_eq : ∏ k ∈ I, a k = ∏ j ∈ Ifin, a j.1 := by
      rw [← hmap, Finset.prod_map]
      rfl
    rw [hprod_eq]
    exact Ultrafilter.betaStar_subset e C ((st K).prods_subset hmem_prods)

/-- **Products-of-sums theorem for multiplicatively central sets**: every multiplicatively central
subset `C ⊆ ℕ+` admits a sequence of pairwise disjoint finite subsets `S : ℕ+ → Finset ℕ+` with
`(S i).card = (i : ℕ)` such that for every nonempty index set `I : Finset ℕ+` and choice of
nonempty subset sums `a i` from `S i` (`i ∈ I`), the product `∏ i ∈ I, a i` belongs to `C`. -/
theorem IsCentralSet.exists_pairwiseDisjoint_finset_prod_sum_mem {C : Set ℕ+}
    (hC : IsCentralSet C) :
    ∃ S : ℕ+ → Finset ℕ+,
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : ℕ+, (S i).card = (i : ℕ)) ∧
      ∀ (I : Finset ℕ+), I.Nonempty → ∀ (a : ℕ+ → ℕ+),
        (∀ i ∈ I, ∃ (F : Finset ℕ+) (hF : F.Nonempty),
          F ⊆ S i ∧ a i = PNat.finsetSum F hF) →
        ∏ i ∈ I, a i ∈ C := by
  obtain ⟨S₀, hdisj₀, hcard₀, hprod₀⟩ :=
    IsCentralSet.exists_pairwiseDisjoint_finset_nat_prod_sum_mem hC (fun k ↦ k + 1)
  refine ⟨fun i ↦ S₀ i.natPred, fun i j hij ↦ hdisj₀ (fun h ↦ hij (PNat.natPred_injective h)),
    fun i ↦ ?_, fun I hIne a ha ↦ ?_⟩
  · rw [hcard₀ i.natPred]
    have hi := i.pos
    change (i : ℕ) - 1 + 1 = (i : ℕ)
    omega
  · let emb : ℕ+ ↪ ℕ := ⟨PNat.natPred, PNat.natPred_injective⟩
    let a₀ : ℕ → ℕ+ := fun k ↦ a k.succPNat
    have hsec : ∀ i : ℕ+, i.natPred.succPNat = i := Equiv.pnatEquivNat.left_inv
    have ha₀ : ∀ k ∈ I.map emb, ∃ (F : Finset ℕ+) (hF : F.Nonempty),
        F ⊆ S₀ k ∧ a₀ k = PNat.finsetSum F hF := by
      intro k hk
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_map.mp hk
      obtain ⟨F, hF, hFS, hai⟩ := ha i hiI
      exact ⟨F, hF, hFS, by simpa only [a₀, emb, Function.Embedding.coeFn_mk, hsec i] using hai⟩
    have hmem := hprod₀ (I.map emb) hIne.map a₀ ha₀
    rw [Finset.prod_map] at hmem
    have hcongr : ∏ i ∈ I, a₀ (emb i) = ∏ i ∈ I, a i :=
      Finset.prod_congr rfl fun i _ ↦ by simp only [a₀, emb, Function.Embedding.coeFn_mk, hsec i]
    rwa [hcongr] at hmem

/-- Single-finite-set formulation of the products-of-sums theorem: for every multiplicatively
central subset `C ⊆ ℕ+`, there exists a sequence of pairwise disjoint finite subsets
`S : ℕ+ → Finset ℕ+` with `(S i).card = (i : ℕ)` such that every nonempty finite subset
`F ⊆ ⋃ i, S i` determines a nonempty active index set `I = {i | (S i ∩ F).Nonempty}` whose
product of block sums `∏ i ∈ I, ∑ f ∈ S i ∩ F, f` belongs to `C`. -/
theorem IsCentralSet.exists_finset_seq_prod_inter_sum_mem {C : Set ℕ+}
    (hC : IsCentralSet C) :
    ∃ S : ℕ+ → Finset ℕ+,
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : ℕ+, (S i).card = (i : ℕ)) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i : ℕ+, (S i : Set ℕ+) →
        ∃ (I : Finset ℕ+) (hI : ∀ i : ℕ+, i ∈ I ↔ (S i ∩ F).Nonempty),
          I.Nonempty ∧
          (⟨∏ i ∈ I, ∑ f ∈ S i ∩ F, (f : ℕ),
            Finset.prod_pos fun i hi ↦
              Finset.sum_pos (fun f _ ↦ f.2) ((hI i).mp hi)⟩ : ℕ+) ∈ C := by
  classical
  obtain ⟨S, hdisj, hcard, hprod⟩ := IsCentralSet.exists_pairwiseDisjoint_finset_prod_sum_mem hC
  refine ⟨S, hdisj, hcard, fun F hFne hFsub ↦ ?_⟩
  have hex : ∀ f : F, ∃ i : ℕ+, f.1 ∈ S i := fun f ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hFsub f.2)
    exact ⟨i, Finset.mem_coe.mp hi⟩
  let idx : F → ℕ+ := fun f ↦ Classical.choose (hex f)
  have hidx : ∀ f : F, f.1 ∈ S (idx f) := fun f ↦ Classical.choose_spec (hex f)
  let I : Finset ℕ+ := F.attach.image idx
  have hI : ∀ i : ℕ+, i ∈ I ↔ (S i ∩ F).Nonempty := by
    intro i
    constructor
    · intro hi
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨f.1, Finset.mem_inter.mpr ⟨hidx f, f.2⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨hxS, hxF⟩ := Finset.mem_inter.mp hx
      have heq : idx ⟨x, hxF⟩ = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (hidx ⟨x, hxF⟩) hxS
      exact heq ▸ Finset.mem_image_of_mem idx (Finset.mem_attach F ⟨x, hxF⟩)
  obtain ⟨x₀, hx₀⟩ := hFne
  have hIne : I.Nonempty := ⟨idx ⟨x₀, hx₀⟩, Finset.mem_image_of_mem idx (Finset.mem_attach F _)⟩
  let a : ℕ+ → ℕ+ := fun i ↦
    if h : (S i ∩ F).Nonempty then PNat.finsetSum (S i ∩ F) h else 1
  have ha : ∀ i ∈ I, ∃ (B : Finset ℕ+) (hB : B.Nonempty),
      B ⊆ S i ∧ a i = PNat.finsetSum B hB := by
    intro i hiI
    have hne : (S i ∩ F).Nonempty := (hI i).mp hiI
    exact ⟨S i ∩ F, hne, Finset.inter_subset_left, by simp [a, hne]⟩
  have hmem : ∏ i ∈ I, a i ∈ C := hprod I hIne a ha
  have hval_eq : (⟨∏ i ∈ I, ∑ f ∈ S i ∩ F, (f : ℕ),
      Finset.prod_pos fun i hi ↦ Finset.sum_pos (fun f _ ↦ f.2) ((hI i).mp hi)⟩ : ℕ+) =
      ∏ i ∈ I, a i := by
    apply PNat.coe_inj.mp
    change ∏ i ∈ I, ∑ f ∈ S i ∩ F, (f : ℕ) = PNat.coeMonoidHom (∏ i ∈ I, a i)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : (S i ∩ F).Nonempty := (hI i).mp hi
    simp only [PNat.coe_coeMonoidHom, a, hne, ↓reduceDIte, PNat.coe_finsetSum]
  exact ⟨I, hI, hIne, hval_eq.symm ▸ hmem⟩

/-- Sequence of additive `IP_{n m}`-sets whose cross-products lie in a multiplicatively central
set: for every multiplicatively central subset `C ⊆ ℕ+` and sequence `n : ℕ → ℕ`, there exists
`I : ℕ → Set ℕ+` such that each `I m` is an additive `IP_{n m}`-set and `∏ m ∈ F, a m ∈ C`
whenever `F : Finset ℕ` is nonempty and `a m ∈ I m` for all `m ∈ F`. -/
theorem IsCentralSet.exists_isIPrSet_seq_prod_mem {C : Set ℕ+}
    (hC : IsCentralSet C) (n : ℕ → ℕ) :
    ∃ I : ℕ → Set ℕ+,
      (∀ m : ℕ, (I m).IsIPrSet (n m)) ∧
      ∀ (F : Finset ℕ), F.Nonempty → ∀ (a : ℕ → ℕ+),
        (∀ m ∈ F, a m ∈ I m) → ∏ m ∈ F, a m ∈ C := by
  obtain ⟨S, _, hcard, hprod⟩ :=
    IsCentralSet.exists_pairwiseDisjoint_finset_nat_prod_sum_mem hC n
  let e : (m : ℕ) → Fin (n m) ≃ S m := fun m ↦ (Finset.equivFinOfCardEq (hcard m)).symm
  let emb : (m : ℕ) → Fin (n m) ↪ ℕ+ := fun m ↦
    ⟨fun j ↦ (e m j).1, fun i j hij ↦ (e m).injective (Subtype.ext hij)⟩
  let I : ℕ → Set ℕ+ := fun m ↦ {y : ℕ+ | Hindman.FSFin (emb m) y}
  refine ⟨I, fun m ↦ ⟨emb m, fun _ hs ↦ hs⟩, fun F hFne a ha ↦ hprod F hFne a fun m hmF ↦ ?_⟩
  obtain ⟨H, hH, hH_eq⟩ := Hindman.fsFin_pnat_iff_exists_finsetSum.mp (ha m hmF)
  refine ⟨H.map (emb m), hH.map, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    exact (e m j).2
  · exact PNat.coe_inj.mp (by rw [PNat.coe_finsetSum, Finset.sum_map, ← hH_eq])

end ProductsOfSums

/-! ### 4. Concrete Nontrivial Witnesses and Sharpness -/

section ConcreteWitnesses

/-- The set `{x : ℕ+ | Even (x : ℕ)}` of even positive integers is multiplicatively thick in
`ℕ+`. -/
theorem isThickSet_even_pnat : IsThickSet {x : ℕ+ | Even (x : ℕ)} := by
  rw [isThickSet_iff]
  exact fun _ ↦ ⟨2, fun t _ ↦ ⟨(t : ℕ), by rw [PNat.mul_coe, PNat.val_ofNat]; ring⟩⟩

/-- The set `{x : ℕ+ | Even (x : ℕ)}` of even positive integers is multiplicatively central in
`ℕ+`. -/
theorem isCentralSet_even_pnat : IsCentralSet {x : ℕ+ | Even (x : ℕ)} :=
  PaperLib.Set.IsThickSet.isCentralSet isThickSet_even_pnat

/-- Sharpness of the nonemptiness hypothesis on the product index set: there exists a
multiplicatively central subset `C ⊆ ℕ+` (namely `{x : ℕ+ | Even (x : ℕ)}`) not containing the
empty product `(1 : ℕ+)`. -/
theorem exists_isCentralSet_one_notMem_pnat :
    ∃ C : Set ℕ+, IsCentralSet C ∧ (1 : ℕ+) ∉ C := by
  refine ⟨{x : ℕ+ | Even (x : ℕ)}, isCentralSet_even_pnat, ?_⟩
  rintro ⟨k, hk⟩
  rw [PNat.one_coe] at hk
  omega

/-- The set `{x : ℕ+ | Odd (x : ℕ)}` of odd positive integers is not multiplicatively central in
`ℕ+`. -/
theorem not_isCentralSet_odd_pnat : ¬ IsCentralSet {x : ℕ+ | Odd (x : ℕ)} := by
  intro h
  obtain ⟨I, hI_ip, hI_prod⟩ := IsCentralSet.exists_isIPrSet_seq_prod_mem h (fun _ ↦ 2)
  obtain ⟨x, hx⟩ := hI_ip 0
  have hodd_of_mem : ∀ y ∈ I 0, Odd (y : ℕ) := by
    intro y hy
    have hmem := hI_prod {0} (Finset.singleton_nonempty 0) (fun _ ↦ y)
      (fun m hm ↦ (Finset.mem_singleton.mp hm) ▸ hy)
    simpa using hmem
  have h0 : Odd (x 0 : ℕ) := hodd_of_mem (x 0) (hx (x 0) (Hindman.FSFin.singleton x 0))
  have h1 : Odd (x 1 : ℕ) := hodd_of_mem (x 1) (hx (x 1) (Hindman.FSFin.singleton x 1))
  have hsum_fs : Hindman.FSFin x (x 0 + x 1) :=
    Hindman.FSFin.cons x (Hindman.FSFin.head (Fin.tail x))
  have h01 : Odd ((x 0 + x 1 : ℕ+) : ℕ) := hodd_of_mem (x 0 + x 1) (hx (x 0 + x 1) hsum_fs)
  rw [PNat.add_coe] at h01
  rcases h0 with ⟨a, ha⟩
  rcases h1 with ⟨b, hb⟩
  rcases h01 with ⟨c, hc⟩
  omega

end ConcreteWitnesses

end Set
