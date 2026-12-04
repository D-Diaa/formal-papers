module

public import PaperLib.RingTheory.MvPolynomial.PolymatroidalStability
public import PaperLib.RingTheory.Ideal.PrimaryDecomposition

/-!
# Herzog–Vladoiu Component Criteria for Stability Indices `= 1` of Matroidal Ideals

Over a field `k` and finite variable set `V`, this module proves the Herzog–Vladoiu linear-relation
exchange lemma, strict depth drop at `I ^ 2` whenever `linearRelationComponentCount I < d`, the
product-to-intersection reduction for powers of disjoint coordinate prime ideals, and the
characterizations `depthStabilityIndex I = 1 ↔ linearRelationComponentCount I = d` and
`assStabilityIndex I = 1 ↔ linearRelationComponentCount I = d`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MvPolynomial.IsMatroidalIdeal.exists_adj_mul_dvd_of_linearRelationComponentCount_lt`
* `MvPolynomial.IsMatroidalIdeal.depth_sq_lt_depth_of_linearRelationComponentCount_lt`
* `MvPolynomial.IsMatroidalIdeal.depthStabilityIndex_eq_one_iff`
* `MvPolynomial.prod_coordVarIdeal_pow_eq_iInf`
* `MvPolynomial.IsMatroidalIdeal.pow_eq_iInf_coordVarIdeal_pow_of_card_connectedComponent_eq`
* `MvPolynomial.isMinimalPrimaryDecomposition_prod_coordVarIdeal_pow`
* `MvPolynomial.IsMatroidalIdeal.assStabilityIndex_eq_one_of_card_connectedComponent_eq`
* `MvPolynomial.IsMatroidalIdeal.assStabilityIndex_eq_one_iff`
-/

public section

universe v u

namespace MvPolynomial

private lemma pow_ne_top_of_ne_top {A : Type*} [CommRing A] {I : Ideal A}
    (hne : I ≠ ⊤) {t : ℕ} (ht : 1 ≤ t) : I ^ t ≠ ⊤ :=
  fun htop ↦ hne (top_unique (htop ▸ Ideal.pow_le_self (by omega : t ≠ 0)))

private noncomputable def expDist {V : Type*} [Fintype V] (α β : V →₀ ℕ) : ℕ :=
  ∑ v : V, ((α v : ℤ) - (β v : ℤ)).natAbs

private lemma expDist_elemStep {V : Type*} [Fintype V] (α β : V →₀ ℕ) {i j : V}
    (hi : β i < α i) (hj : α j < β j) :
    expDist α (β - Finsupp.single j 1 + Finsupp.single i 1) + 2 = expDist α β := by
  classical
  let β' : V →₀ ℕ := β - Finsupp.single j 1 + Finsupp.single i 1
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [expDist, expDist,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
  have hrest : ∑ v ∈ (Finset.univ.erase i).erase j, ((α v : ℤ) - (β' v : ℤ)).natAbs =
      ∑ v ∈ (Finset.univ.erase i).erase j, ((α v : ℤ) - (β v : ℤ)).natAbs :=
    Finset.sum_congr rfl fun v hv ↦ by
      simp [β', (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1]
  have hβ'i : β' i = β i + 1 := by simp [β', hij]
  have hβ'j : β' j = β j - 1 := by simp [β', hij.symm]
  rw [hrest, hβ'i, hβ'j]
  omega

private lemma walk_exists_adj_mul_dvd {V R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) :
    ∀ {i j : V}, (linearRelationGraph I).Walk i j → i ≠ j →
      ∀ γ ∈ minimalMonomialExponents I, 1 ≤ γ i → 1 ≤ γ j →
        ∃ (i' j' : V) (α β γ' : V →₀ ℕ),
          i' ≠ j' ∧ α ∈ minimalMonomialExponents I ∧ β ∈ minimalMonomialExponents I ∧
            γ' ∈ minimalMonomialExponents I ∧
            α + Finsupp.single i' 1 = β + Finsupp.single j' 1 ∧ 1 ≤ γ' i' ∧ 1 ≤ γ' j'
  | _, _, .nil, hij, _, _, _, _ => absurd rfl hij
  | i, j, @SimpleGraph.Walk.cons _ _ _ u _ hadj q, hij, γ, hγ, hγi, hγj => by
    by_cases huj : u = j
    · subst huj
      obtain ⟨_, α, hα, β, hβ, heq⟩ := linearRelationGraph_adj.mp hadj
      exact ⟨i, u, α, β, γ, hij, hα, hβ, hγ, heq, hγi, hγj⟩
    · by_cases hγu : 1 ≤ γ u
      · exact walk_exists_adj_mul_dvd hI q huj γ hγ hγu hγj
      · obtain ⟨hiu, α₁, hα₁, β₁, hβ₁, heq₁⟩ := linearRelationGraph_adj.mp hadj.symm
        have hβ₁u : 1 ≤ β₁ u := by
          have := congrFun (congrArg DFunLike.coe heq₁) u
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hiu, add_zero] at this
          omega
        obtain ⟨k, hβ₁k, _, hγ'⟩ := hI.symmetric_exchange hβ₁ hγ (by omega : γ u < β₁ u)
        let γ' : V →₀ ℕ := γ - Finsupp.single k 1 + Finsupp.single u 1
        have hku : k ≠ u := fun h ↦ by subst h; omega
        have hγ'u : 1 ≤ γ' u := by
          simp only [γ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hku.symm]
          omega
        by_cases hki : k = i
        · have hγ'j : 1 ≤ γ' j := by
            simp only [γ', Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (hki ▸ hij.symm), Finsupp.single_eq_of_ne (Ne.symm huj)]
            omega
          exact walk_exists_adj_mul_dvd hI q huj γ' hγ' hγ'u hγ'j
        · have hγ'i : 1 ≤ γ' i := by
            simp only [γ', Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (Ne.symm hki), Finsupp.single_eq_of_ne hiu.symm]
            omega
          exact ⟨u, i, α₁, β₁, γ', hiu, hα₁, hβ₁, hγ', heq₁, hγ'u, hγ'i⟩

/-- **Herzog–Vladoiu Exchange Lemma (`[L3]`)**: when a fully supported gcd-free proper matroidal
ideal `I` of degree `d` has fewer than `d` active linear-relation components, some adjacent edge
`(i, j)` in `linearRelationGraph I` has both endpoints dividing a minimal generator `γ`. -/
theorem IsMatroidalIdeal.exists_adj_mul_dvd_of_linearRelationComponentCount_lt
    {V : Type v} {R : Type u} [CommSemiring R] [Nontrivial R] [Finite V]
    {I : Ideal (MvPolynomial V R)} (hI : IsMatroidalIdeal I) (hfull : IsFullSupported I)
    (hgcd : IsGcdFree I) (_hne_top : I ≠ ⊤) {d : ℕ} (hd : IsGeneratedInSingleDegree I d)
    (hs : linearRelationComponentCount I < d) :
    ∃ (i j : V) (α β γ : V →₀ ℕ),
      i ≠ j ∧ α ∈ minimalMonomialExponents I ∧ β ∈ minimalMonomialExponents I ∧
        γ ∈ minimalMonomialExponents I ∧ α + Finsupp.single i 1 = β + Finsupp.single j 1 ∧
        1 ≤ γ i ∧ 1 ≤ γ j := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (linearRelationGraph I).ConnectedComponent := Fintype.ofFinite _
  have huniv := linearRelationVertices_eq_univ_of_isPolymatroidalIdeal
    hI.isPolymatroidalIdeal hfull hgcd
  have hcc : Fintype.card (linearRelationGraph I).ConnectedComponent =
      linearRelationComponentCount I := by
    rw [linearRelationComponentCount_eq_card_connectedComponent huniv, Nat.card_eq_fintype_card]
  have hsum := hI.isPolymatroidalIdeal.sum_connectedComponentDeg hgcd.ne_bot hd
  have hex_C : ∃ C : (linearRelationGraph I).ConnectedComponent,
      2 ≤ IsPolymatroidalIdeal.connectedComponentDeg I C := by
    by_contra! hle1
    have hle_sum : ∑ C : (linearRelationGraph I).ConnectedComponent,
        IsPolymatroidalIdeal.connectedComponentDeg I C ≤
        Fintype.card (linearRelationGraph I).ConnectedComponent := calc
      ∑ C : (linearRelationGraph I).ConnectedComponent,
          IsPolymatroidalIdeal.connectedComponentDeg I C
          ≤ ∑ _C : (linearRelationGraph I).ConnectedComponent, 1 :=
        Finset.sum_le_sum fun C _ ↦ by have := hle1 C; omega
      _ = Fintype.card (linearRelationGraph I).ConnectedComponent := by simp
    omega
  obtain ⟨C, hC2⟩ := hex_C
  obtain ⟨γ, hγ⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hgcd.ne_bot
  let S : Finset V := Finset.univ.filter fun v ↦ (linearRelationGraph I).connectedComponentMk v = C
  have hS_sum : ∑ v ∈ S, γ v = IsPolymatroidalIdeal.connectedComponentDeg I C :=
    hI.isPolymatroidalIdeal.sum_connectedComponent_eq_connectedComponentDeg C hγ
  have hex_i : ∃ i ∈ S, 1 ≤ γ i := by
    by_contra! hall
    have h0 : ∑ v ∈ S, γ v = 0 := Finset.sum_eq_zero fun v hv ↦ by have := hall v hv; omega
    omega
  obtain ⟨i, hiS, hγi⟩ := hex_i
  have hex_j : ∃ j ∈ S.erase i, 1 ≤ γ j := by
    by_contra! hall
    have hrest : ∑ v ∈ S.erase i, γ v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by have := hall v hv; omega
    have hsplit := (Finset.add_sum_erase S γ hiS).symm
    have hle1 := hI.le_one_of_mem_minimalMonomialExponents hγ i
    omega
  obtain ⟨j, hjS_erase, hγj⟩ := hex_j
  obtain ⟨hij, hjS⟩ := Finset.mem_erase.mp hjS_erase
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact
    ((Finset.mem_filter.mp hiS).2.trans (Finset.mem_filter.mp hjS).2.symm)
  exact walk_exists_adj_mul_dvd hI.isPolymatroidalIdeal w hij.symm γ hγ hγi hγj

private lemma exists_near_step_of_adj_mul_dvd {V R : Type*} [CommSemiring R] [Nontrivial R]
    [Fintype V] {I : Ideal (MvPolynomial V R)} (hI : IsMatroidalIdeal I) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) {i j : V} (hij : i ≠ j)
    {α β : V →₀ ℕ} (hα : α ∈ minimalMonomialExponents I) (hβ : β ∈ minimalMonomialExponents I)
    (heq : α + Finsupp.single i 1 = β + Finsupp.single j 1) :
    ∀ (n : ℕ) (γ : V →₀ ℕ), expDist α γ = n → γ ∈ minimalMonomialExponents I →
      1 ≤ γ i → 1 ≤ γ j →
        ∃ k : V, k ≠ i ∧ k ≠ j ∧ α k = 1 ∧
          α - Finsupp.single k 1 + Finsupp.single i 1 ∈ minimalMonomialExponents I := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro γ hdist hγ hγi hγj
    have hαi : α i = 0 := by
      have := congrFun (congrArg DFunLike.coe heq) i
      have hβi := hI.le_one_of_mem_minimalMonomialExponents hβ i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hij, add_zero] at this
      omega
    have hαj : α j = 1 := by
      have := congrFun (congrArg DFunLike.coe heq) j
      have hαj_le := hI.le_one_of_mem_minimalMonomialExponents hα j
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hij.symm, add_zero] at this
      omega
    have hγi1 : γ i = 1 := le_antisymm (hI.le_one_of_mem_minimalMonomialExponents hγ i) hγi
    have hγj1 : γ j = 1 := le_antisymm (hI.le_one_of_mem_minimalMonomialExponents hγ j) hγj
    have hex_k : ∃ k : V, k ≠ i ∧ k ≠ j ∧ γ k < α k := by
      by_contra! hall
      let U : Finset V := (Finset.univ.erase i).erase j
      have hjU : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hsum_α : ∑ v : V, α v = d := by rw [← Finsupp.degree_eq_sum]; exact hd.2 α hα
      have hsum_γ : ∑ v : V, γ v = d := by rw [← Finsupp.degree_eq_sum]; exact hd.2 γ hγ
      rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) α hjU] at hsum_α
      rw [← Finset.add_sum_erase Finset.univ γ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) γ hjU] at hsum_γ
      have hle_U : ∑ v ∈ U, α v ≤ ∑ v ∈ U, γ v := Finset.sum_le_sum fun v hv ↦
        hall v (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (Finset.mem_erase.mp hv).1
      dsimp only [U] at hle_U
      omega
    obtain ⟨k, hki, hkj, hk⟩ := hex_k
    have hαk : α k = 1 := by have := hI.le_one_of_mem_minimalMonomialExponents hα k; omega
    obtain ⟨l, hl, hα', hγ'⟩ := hI.isPolymatroidalIdeal.symmetric_exchange hα hγ hk
    by_cases hli : l = i
    · subst hli; exact ⟨k, hki, hkj, hαk, hα'⟩
    · have hlj : l ≠ j := fun h ↦ by subst h; omega
      let γ' : V →₀ ℕ := γ - Finsupp.single l 1 + Finsupp.single k 1
      have hγ'i : 1 ≤ γ' i := by
        simp only [γ', Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (Ne.symm hli), Finsupp.single_eq_of_ne (Ne.symm hki)]
        omega
      have hγ'j : 1 ≤ γ' j := by
        simp only [γ', Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (Ne.symm hlj), Finsupp.single_eq_of_ne (Ne.symm hkj)]
        omega
      have hdec := expDist_elemStep α γ hk hl
      change expDist α γ' + 2 = expDist α γ at hdec
      rw [hdist] at hdec
      exact ih (expDist α γ') (by omega) γ' rfl hγ' hγ'i hγ'j

/-- **Herzog–Vladoiu Strict Depth Drop (`[P3]`)**: when a fully supported gcd-free proper
matroidal ideal `I` of degree `d` satisfies `linearRelationComponentCount I < d`, the depth
drops strictly at `I ^ 2`: `depth_𝔪 (k[X_V] ⧸ I ^ 2) < depth_𝔪 (k[X_V] ⧸ I)`. -/
theorem IsMatroidalIdeal.depth_sq_lt_depth_of_linearRelationComponentCount_lt
    {V : Type v} {k : Type u} [Field k] [Finite V] [Nonempty V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMatroidalIdeal I) (hfull : IsFullSupported I)
    (hgcd : IsGcdFree I) (hne_top : I ≠ ⊤) {d : ℕ} (hd : IsGeneratedInSingleDegree I d)
    (hs : linearRelationComponentCount I < d) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I ^ 2)) <
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨i, j, α, β, γ, hij, hα, hβ, hγ, heq, hγi, hγj⟩ :=
    hI.exists_adj_mul_dvd_of_linearRelationComponentCount_lt hfull hgcd hne_top hd hs
  obtain ⟨k₀, hki, hkj, hαk, hγstar⟩ :=
    exists_near_step_of_adj_mul_dvd hI hd hij hα hβ heq _ γ rfl hγ hγi hγj
  have hαi : α i = 0 := by
    have := congrFun (congrArg DFunLike.coe heq) i
    have hβi := hI.le_one_of_mem_minimalMonomialExponents hβ i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij, add_zero] at this
    omega
  have hαj : α j = 1 := by
    have := congrFun (congrArg DFunLike.coe heq) j
    have hαj_le := hI.le_one_of_mem_minimalMonomialExponents hα j
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij.symm, add_zero] at this
    omega
  let γstar : V →₀ ℕ := α - Finsupp.single k₀ 1 + Finsupp.single i 1
  have hβ_eq : α - Finsupp.single j 1 + Finsupp.single i 1 = β := by
    apply add_right_cancel (b := Finsupp.single j 1)
    rw [add_right_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega : 1 ≤ α j)),
      heq]
  have hmin2 : minimalMonomialExponents (I ^ 2) =
      Set.image2 (· + ·) (minimalMonomialExponents I) (minimalMonomialExponents I) := by
    rw [sq, minimalMonomialExponents_mul_of_isGeneratedInSingleDegree hd hd]
  let μ : V →₀ ℕ := α + γstar
  have hμ : μ ∈ minimalMonomialExponents (I ^ 2) := hmin2 ▸ ⟨α, hα, γstar, hγstar, rfl⟩
  let e : V ≃ Fin (Fintype.card V) := (Fintype.truncEquivFin V).out
  let rk : V → Fin 4 := fun v ↦
    if v ∉ α.support ∧ v ≠ i then 0 else if v = i then 1 else if v = k₀ then 2 else 3
  let φ : V → Fin 4 ×ₗ Fin (Fintype.card V) := fun v ↦ toLex (rk v, e v)
  let _ : LinearOrder V := LinearOrder.lift' φ fun _ _ huv ↦
    e.injective (Prod.ext_iff.mp (toLex.injective huv)).2
  have hi_not : i ∉ α.support := Finsupp.notMem_support_iff.mpr hαi
  have hk_supp : k₀ ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
  have hrk_i : rk i = 1 := by simp [rk]
  have hrk_k : rk k₀ = 2 := by simp [rk, hki, hαk]
  have hrk_j : rk j = 3 := by simp [rk, hij.symm, hkj.symm, hαj]
  have h_ik : i < k₀ := by
    change φ i < φ k₀; refine Prod.Lex.lt_iff.mpr (Or.inl ?_)
    simp only [φ, ofLex_toLex, hrk_i, hrk_k]; decide
  have h_kj : k₀ < j := by
    change φ k₀ < φ j; refine Prod.Lex.lt_iff.mpr (Or.inl ?_)
    simp only [φ, ofLex_toLex, hrk_k, hrk_j]; decide
  have hi_col : i ∈ revlexColonSet (I ^ 2) μ := by
    refine mem_revlexColonSet_iff.mpr ⟨k₀, h_ik, ?_, hmin2 ▸ ⟨γstar, hγstar, γstar, hγstar, ?_⟩⟩
    · simp only [μ, γstar, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    · ext v
      simp only [μ, γstar, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
  have hk_col : k₀ ∈ revlexColonSet (I ^ 2) μ := by
    refine mem_revlexColonSet_iff.mpr ⟨j, h_kj, ?_, hmin2 ▸ ⟨α, hα, β, hβ, ?_⟩⟩
    · simp only [μ, γstar, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    · rw [← hβ_eq]
      ext v
      simp only [μ, γstar, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
  let outS : Finset V := Finset.univ \ insert i α.support
  have hout_col : outS ⊆ revlexColonSet (I ^ 2) μ := fun r hr ↦ by
    have hr_not : r ∉ insert i α.support := (Finset.mem_sdiff.mp hr).2
    have hαr : α r = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hr_not (Finset.mem_insert_of_mem h)
    have hri : r ≠ i := fun h ↦ hr_not (h ▸ Finset.mem_insert_self i α.support)
    obtain ⟨δ, hδ, hrδ⟩ := mem_idealVarSupport_iff.mp ((isFullSupported_iff I).mp hfull r)
    have hrδ_pos : 0 < δ r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrδ)
    obtain ⟨b, hb, _, hα'⟩ :=
      hI.isPolymatroidalIdeal.symmetric_exchange hδ hα (by omega : α r < δ r)
    have hαb : 1 ≤ α b := by omega
    have hrk_r : rk r = 0 := by simp [rk, hαr, hri]
    have hrk_b : 2 ≤ (rk b).1 := by
      have hbi : b ≠ i := fun h ↦ by subst h; omega
      by_cases hbk : b = k₀
      · subst hbk; rw [hrk_k]; decide
      · have : rk b = 3 := by simp [rk, hbk, hbi, show α b ≠ 0 by omega]
        rw [this]; decide
    have hrb : r < b := by
      change φ r < φ b; refine Prod.Lex.lt_iff.mpr (Or.inl ?_)
      simp only [φ, ofLex_toLex]; change (rk r).1 < (rk b).1; rw [hrk_r]; omega
    have hμb : 1 ≤ μ b := by simp only [μ, Finsupp.add_apply]; omega
    have hstep_μ : μ - Finsupp.single b 1 + Finsupp.single r 1 =
        (α - Finsupp.single b 1 + Finsupp.single r 1) + γstar := by
      ext v
      simp only [μ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    exact mem_revlexColonSet_iff.mpr
      ⟨b, hrb, hμb, hstep_μ ▸ hmin2 ▸ ⟨_, hα', γstar, hγstar, rfl⟩⟩
  have hsub : insert i (insert k₀ outS) ⊆ revlexColonSet (I ^ 2) μ := fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hi_col
    · rcases Finset.mem_insert.mp hv' with rfl | hv''
      · exact hk_col
      · exact hout_col hv''
  have hi_not_k : i ∉ insert k₀ outS := by simp [outS, hki.symm]
  have hk_not_out : k₀ ∉ outS := by simp [outS, hk_supp]
  have hsupp_card : α.support.card = d := by
    rw [Finset.card_eq_sum_ones, ← hd.2 α hα, Finsupp.degree_apply]
    exact Finset.sum_congr rfl fun v hv ↦ by
      have := hI.le_one_of_mem_minimalMonomialExponents hα v
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      omega
  have h_le_card : Fintype.card V - (d + 1) + 2 ≤ (revlexColonSet (I ^ 2) μ).card := by
    have hins : (insert i α.support).card = d + 1 := by
      rw [Finset.card_insert_of_notMem hi_not, hsupp_card]
    have hout_card : outS.card = Fintype.card V - (d + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hins]
    have hcard_ins : (insert i (insert k₀ outS)).card = Fintype.card V - (d + 1) + 2 := by
      rw [Finset.card_insert_of_notMem hi_not_k, Finset.card_insert_of_notMem hk_not_out, hout_card]
    exact hcard_ins ▸ Finset.card_le_card hsub
  have hd_lt : d < Fintype.card V := (hI.one_le_degree_and_lt_card hgcd hne_top hd.2).2
  have huniv_cc := linearRelationVertices_eq_univ_of_isPolymatroidalIdeal
    hI.isPolymatroidalIdeal hfull hgcd
  have hcc_pos : 1 ≤ linearRelationComponentCount I := by
    rw [linearRelationComponentCount_eq_card_connectedComponent huniv_cc]
    exact Nat.card_pos_iff.mpr
      ⟨⟨(linearRelationGraph I).connectedComponentMk (Classical.arbitrary V)⟩, inferInstance⟩
  have hI2_ne_top : I ^ 2 ≠ ⊤ := pow_ne_top_of_ne_top hne_top (by omega : 1 ≤ 2)
  have hdep2 := ((hI.isPolymatroidalIdeal.pow 2).depth_idealOfVars_quotient_le_of_revlexColonSet
    hI2_ne_top hμ h_le_card)
  rw [hI.depth_idealOfVars_quotient_eq_sub_one hfull hne_top hd]
  exact lt_of_le_of_lt hdep2 (Nat.cast_lt.mpr (by omega))

/-- **Herzog–Vladoiu Depth Stability Index `= 1` Criterion (`[HV 1.1]`)**: a fully supported
gcd-free proper matroidal ideal `I` of degree `d` has `depthStabilityIndex I = 1` if and only if
`linearRelationComponentCount I = d`. -/
theorem IsMatroidalIdeal.depthStabilityIndex_eq_one_iff {V : Type v} {k : Type u} [Field k]
    [Finite V] [Nonempty V] {I : Ideal (MvPolynomial V k)} (hI : IsMatroidalIdeal I)
    (hfull : IsFullSupported I) (hgcd : IsGcdFree I) (hne_top : I ≠ ⊤) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) :
    depthStabilityIndex I = 1 ↔ linearRelationComponentCount I = d := by
  let _ : Fintype (linearRelationGraph I).ConnectedComponent := Fintype.ofFinite _
  have huniv := linearRelationVertices_eq_univ_of_isPolymatroidalIdeal
    hI.isPolymatroidalIdeal hfull hgcd
  have hcc : linearRelationComponentCount I =
      Fintype.card (linearRelationGraph I).ConnectedComponent := by
    rw [linearRelationComponentCount_eq_card_connectedComponent huniv, Nat.card_eq_fintype_card]
  constructor
  · intro h1
    have hle := hI.isPolymatroidalIdeal.linearRelationComponentCount_le hfull hd
    by_contra hne
    have hdrop := hI.depth_sq_lt_depth_of_linearRelationComponentCount_lt hfull hgcd hne_top hd
      (lt_of_le_of_ne hle hne)
    have heq2 := (MvPolynomial.depthStabilityIndex_eq_one_iff
      hI.isPolymatroidalIdeal.exists_depthStability).mp h1 2 (by omega)
    exact ne_of_lt hdrop heq2
  · intro hcard
    refine (MvPolynomial.depthStabilityIndex_eq_one_iff
      hI.isPolymatroidalIdeal.exists_depthStability).mpr fun t ht ↦ ?_
    rw [hI.depth_pow_eq_sub_one_of_card_connectedComponent_eq hfull hne_top hd
      (hcc ▸ hcard) ht, hI.depth_idealOfVars_quotient_eq_sub_one hfull hne_top hd]

/-- A product of powers of coordinate variable ideals over pairwise disjoint sets equals their
intersection. -/
theorem prod_coordVarIdeal_pow_eq_iInf {V R ι : Type*}
    [CommSemiring R] (S : ι → Set V) (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (s : Finset ι) (t : ℕ) :
    ∏ i ∈ s, (coordVarIdeal R (S i)) ^ t = ⨅ i ∈ s, (coordVarIdeal R (S i)) ^ t := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i₀ ↦ le_iInf fun hi₀ ↦ ?_
    rw [← Finset.mul_prod_erase s (fun i ↦ (coordVarIdeal R (S i)) ^ t) hi₀]
    exact Ideal.mul_le_left
  · rcases subsingleton_or_nontrivial R with _ | _
    · exact fun f _ ↦ by rw [Subsingleton.elim f 0]; exact Submodule.zero_mem _
    · intro f hf
      rw [Ideal.mem_iInf] at hf
      have hf_i : ∀ i ∈ s, f ∈ (coordVarIdeal R (S i)) ^ t := fun i hi ↦ by
        have := hf i; rwa [iInf_pos hi] at this
      rw [f.as_sum]
      refine Ideal.sum_mem _ fun m hm ↦ ?_
      have hterm : monomial m (f.coeff m) = C (f.coeff m) * monomial m (1 : R) := by
        rw [C_mul_monomial, mul_one]
      rw [hterm]
      refine Ideal.mul_mem_left _ _ ?_
      let g : ι → V →₀ ℕ := fun i ↦ m.filter (· ∈ S i)
      have hg_deg : ∀ i ∈ s, t ≤ coordVarDeg (S i) (g i) := fun i hi ↦ by
        have hmi := (mem_coordVarIdeal_pow_iff.mp (hf_i i hi)) m hm
        have heq_deg : coordVarDeg (S i) (g i) = coordVarDeg (S i) m := by
          rw [coordVarDeg_def, coordVarDeg_def]
          refine Finset.sum_congr ?_ fun v hv ↦ by
            simp [g, (Finset.mem_filter.mp hv).2]
          ext v
          simp only [Finset.mem_filter, Finsupp.mem_support_iff, g, Finsupp.filter_apply]
          exact ⟨fun ⟨hv, hvS⟩ ↦ ⟨by simpa [hvS] using hv, hvS⟩,
            fun ⟨hv, hvS⟩ ↦ ⟨by simpa [hvS] using hv, hvS⟩⟩
        omega
      have hprod_mem : monomial (∑ i ∈ s, g i) (1 : R) ∈ ∏ i ∈ s, (coordVarIdeal R (S i)) ^ t := by
        have hprod : (∏ i ∈ s, monomial (g i) (1 : R)) = monomial (∑ i ∈ s, g i) (1 : R) := by
          clear hf hf_i hg_deg
          induction s using Finset.induction_on with
          | empty => simp only [Finset.prod_empty, Finset.sum_empty, monomial_zero', C_1]
          | insert a s' ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
        rw [← hprod]
        exact Ideal.prod_mem_prod fun i hi ↦
          monomial_mem_coordVarIdeal_pow_iff.mpr (hg_deg i hi)
      have hle_m : (∑ i ∈ s, g i) ≤ m := fun v ↦ by
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, g, Finsupp.filter_apply]
        by_cases hex : ∃ i ∈ s, v ∈ S i
        · obtain ⟨i₀, hi₀, hvS⟩ := hex
          have hsum : (∑ i ∈ s, if v ∈ S i then m v else 0) = m v := by
            rw [Finset.sum_eq_single (f := fun i ↦ if v ∈ S i then m v else 0) i₀
              (fun i _ hne ↦ ite_eq_right_iff.mpr fun hSi ↦
                False.elim ((Set.disjoint_left.mp (hdisj hne)) hSi hvS))
              (fun h ↦ absurd hi₀ h), ite_eq_left_iff.mpr fun h ↦ absurd hvS h]
          omega
        · push Not at hex
          rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hex i hi)]
          exact Nat.zero_le _
      exact monomial_one_mem_of_le hle_m hprod_mem

/-- **Herzog–Vladoiu Power Intersection Formula (`[HV]`)**: when the component count equals `d`,
every positive power `I ^ t` (`1 ≤ t`) equals the intersection of the `t`-th powers of the
component coordinate variable primes. -/
theorem IsMatroidalIdeal.pow_eq_iInf_coordVarIdeal_pow_of_card_connectedComponent_eq
    {V R : Type*} [CommSemiring R] [Nontrivial R] [Finite V] {I : Ideal (MvPolynomial V R)}
    [Fintype (linearRelationGraph I).ConnectedComponent]
    (hI : IsMatroidalIdeal I) (hfull : IsFullSupported I) (hne_bot : I ≠ ⊥) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d)
    (hcard : Fintype.card (linearRelationGraph I).ConnectedComponent = d)
    {t : ℕ} (_ht : 1 ≤ t) :
    I ^ t = ⨅ C : (linearRelationGraph I).ConnectedComponent,
      (coordVarIdeal R {v : V | (linearRelationGraph I).connectedComponentMk v = C}) ^ t := by
  let S : (linearRelationGraph I).ConnectedComponent → Set V := fun C ↦
    {v : V | (linearRelationGraph I).connectedComponentMk v = C}
  have hdisj : Pairwise fun C₁ C₂ ↦ Disjoint (S C₁) (S C₂) := fun C₁ C₂ hne ↦
    Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)
  conv_lhs =>
    rw [hI.eq_prod_coordVarIdeal_of_card_connectedComponent_eq hfull hne_bot hd hcard,
      ← Finset.prod_pow]
  exact (prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ t).trans
    (by simp only [Finset.mem_univ, iInf_pos]; rfl)

/-- Minimal primary decomposition of a product of `t`-th powers (`1 ≤ t`) of pairwise disjoint
nonempty coordinate variable prime ideals. -/
theorem isMinimalPrimaryDecomposition_prod_coordVarIdeal_pow {V : Type v} {k : Type u}
    {ι : Type*} [Field k] [Fintype ι] (S : ι → Set V)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) (hne : ∀ i : ι, (S i).Nonempty)
    {t : ℕ} (ht : 1 ≤ t) :
    (∏ i : ι, (coordVarIdeal k (S i)) ^ t).IsMinimalPrimaryDecomposition
      (Finset.univ.image fun i : ι ↦ (coordVarIdeal k (S i)) ^ t) := by
  classical
  let Q : ι → Ideal (MvPolynomial V k) := fun i ↦ (coordVarIdeal k (S i)) ^ t
  let u : Finset (Ideal (MvPolynomial V k)) := Finset.univ.image Q
  have hrad : ∀ i : ι, (Q i).radical = coordVarIdeal k (S i) := fun i ↦
    (isPPrimary_coordVarIdeal_pow (R := k) (S i) ht).radical_eq
  refine Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.inf_image, prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ t]
    simp only [Function.comp_apply, id_eq, Finset.mem_univ, iInf_pos, Finset.inf_eq_iInf]
  · intro J hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    exact (isPPrimary_coordVarIdeal_pow (R := k) (S i) ht).isPrimary
  · intro J₁ hJ₁ J₂ hJ₂ hne_J hrad_eq
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hJ₁)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hJ₂)
    have hne_i : i₁ ≠ i₂ := fun h ↦ hne_J (h ▸ rfl)
    rw [hrad i₁, hrad i₂] at hrad_eq
    obtain ⟨v, hv⟩ := hne i₁
    have hv_mem : X (R := k) v ∈ coordVarIdeal k (S i₂) := by
      rw [← hrad_eq, coordVarIdeal_def]
      exact Ideal.subset_span ⟨v, hv, rfl⟩
    rw [X, mem_coordVarIdeal_monomial_one_iff] at hv_mem
    obtain ⟨w, hw, hvw⟩ := hv_mem
    have hweq : w = v := by_contra fun h ↦ by
      rw [Finsupp.single_eq_of_ne h] at hvw; omega
    exact (Set.disjoint_left.mp (hdisj hne_i) hv) (hweq ▸ hw)
  · intro J hJ hle
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hJ
    choose w hw using hne
    let f : MvPolynomial V k := ∏ i ∈ Finset.univ.erase i₀, (X (w i)) ^ t
    have hf_inf : f ∈ (u.erase (Q i₀)).inf id := by
      rw [Submodule.mem_finsetInf]
      intro K hK
      obtain ⟨hK_ne, hK_u⟩ := Finset.mem_erase.mp hK
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hK_u
      have hmem : i ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨fun h ↦ hK_ne (h ▸ rfl), Finset.mem_univ i⟩
      dsimp only [f]
      rw [id_eq, ← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun j ↦ (X (w j) : MvPolynomial V k) ^ t) hmem]
      refine Ideal.mul_mem_right _ (Q i)
        (Ideal.pow_mem_pow (I := coordVarIdeal k (S i)) ?_ t)
      rw [coordVarIdeal_def]
      exact Ideal.subset_span ⟨w i, hw i, rfl⟩
    have hf_Qi₀ : f ∈ Q i₀ := hle hf_inf
    let α : V →₀ ℕ := ∑ i ∈ Finset.univ.erase i₀, Finsupp.single (w i) t
    have hf_mon : f = monomial α (1 : k) := by
      dsimp only [f, α]
      induction (Finset.univ.erase i₀) using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Finset.sum_empty, monomial_zero', C_1]
      | insert a s' ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial,
          monomial_mul_monomial, one_mul]
    rw [hf_mon] at hf_Qi₀
    have hdeg := monomial_mem_coordVarIdeal_pow_iff.mp hf_Qi₀
    have h0 : coordVarDeg (S i₀) α = 0 := (coordVarDeg_eq_zero_iff (S i₀) α).mpr fun v hv ↦ by
      simp only [α, Finsupp.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi ↦ Finsupp.single_eq_of_ne fun heq ↦
        (Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hi).1) (hw i)) (heq ▸ hv)
    omega

/-- When the component count of `linearRelationGraph I` equals the degree `d` of a nonzero
fully supported matroidal ideal `I`, `assStabilityIndex I = 1`. -/
theorem IsMatroidalIdeal.assStabilityIndex_eq_one_of_card_connectedComponent_eq
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    [Fintype (linearRelationGraph I).ConnectedComponent]
    (hI : IsMatroidalIdeal I) (hfull : IsFullSupported I) (hne_bot : I ≠ ⊥) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d)
    (hcard : Fintype.card (linearRelationGraph I).ConnectedComponent = d) :
    assStabilityIndex I = 1 := by
  let S : (linearRelationGraph I).ConnectedComponent → Set V := fun C ↦
    {v : V | (linearRelationGraph I).connectedComponentMk v = C}
  have hdisj : Pairwise fun C₁ C₂ ↦ Disjoint (S C₁) (S C₂) := fun C₁ C₂ hne ↦
    Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)
  refine (MvPolynomial.assStabilityIndex_eq_one_iff
    hI.isPolymatroidalIdeal.exists_assStability).mpr fun t ht ↦ ?_
  have h_eq := hI.eq_prod_coordVarIdeal_of_card_connectedComponent_eq hfull hne_bot hd hcard
  have hass (m : ℕ) (hm : 1 ≤ m) :
      (I ^ m).associatedPrimes = Set.range fun C ↦ coordVarIdeal k (S C) := by
    have hdec := isMinimalPrimaryDecomposition_prod_coordVarIdeal_pow (k := k) S hdisj
      (fun C ↦ C.exists_rep) hm
    conv_lhs => rw [h_eq, ← Finset.prod_pow]
    rw [← Ideal.image_radical_eq_associatedPrimes_ideal hdec]
    ext P
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_range]
    constructor
    · rintro ⟨Q, ⟨C, rfl⟩, rfl⟩
      exact ⟨C, (isPPrimary_coordVarIdeal_pow (R := k) (S C) hm).radical_eq.symm⟩
    · rintro ⟨C, rfl⟩
      exact ⟨coordVarIdeal k (S C) ^ m, ⟨C, rfl⟩,
        (isPPrimary_coordVarIdeal_pow (R := k) (S C) hm).radical_eq⟩
  simpa only [pow_one] using (hass t ht).trans (hass 1 le_rfl).symm

/-- **Herzog–Vladoiu Associated-Prime Stability `= 1` Criterion (`[HV 1.1]`)**: a fully supported
gcd-free proper matroidal ideal `I` of degree `d` has `assStabilityIndex I = 1` if and only if
`linearRelationComponentCount I = d`. -/
theorem IsMatroidalIdeal.assStabilityIndex_eq_one_iff {V : Type v} {k : Type u} [Field k]
    [Finite V] {I : Ideal (MvPolynomial V k)} (hI : IsMatroidalIdeal I)
    (hfull : IsFullSupported I) (hgcd : IsGcdFree I) (hne_top : I ≠ ⊤) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) :
    assStabilityIndex I = 1 ↔ linearRelationComponentCount I = d := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (linearRelationGraph I).ConnectedComponent := Fintype.ofFinite _
  have huniv := linearRelationVertices_eq_univ_of_isPolymatroidalIdeal
    hI.isPolymatroidalIdeal hfull hgcd
  have hcc : linearRelationComponentCount I =
      Fintype.card (linearRelationGraph I).ConnectedComponent := by
    rw [linearRelationComponentCount_eq_card_connectedComponent huniv, Nat.card_eq_fintype_card]
  refine ⟨fun h1 ↦ ?_, fun hcard ↦ hI.assStabilityIndex_eq_one_of_card_connectedComponent_eq
    hfull hgcd.ne_bot hd (hcc ▸ hcard)⟩
  have hle := hI.isPolymatroidalIdeal.linearRelationComponentCount_le hfull hd
  by_contra hne
  obtain ⟨i, j, α, β, γ, hij, hα, hβ, hγ, heq, _, _⟩ :=
    hI.exists_adj_mul_dvd_of_linearRelationComponentCount_lt hfull hgcd hne_top hd
      (lt_of_le_of_ne hle hne)
  have hβi : 1 ≤ β i := by
    have := congrFun (congrArg DFunLike.coe heq) i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij, add_zero] at this
    omega
  let μ : V →₀ ℕ := β - Finsupp.single i 1 + γ
  have hμ_deg : μ.degree = 2 * d - 1 := by
    have hsub := congrArg Finsupp.degree
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hβi))
    rw [map_add, Finsupp.degree_single, hd.2 β hβ] at hsub
    rw [map_add, hd.2 γ hγ]
    omega
  have hμ_not_mem : monomial μ (1 : k) ∉ I ^ 2 := by
    intro hmem
    obtain ⟨η, hη, hημ⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hmem)
    have hmin2 : minimalMonomialExponents (I ^ 2) =
        Set.image2 (· + ·) (minimalMonomialExponents I) (minimalMonomialExponents I) := by
      rw [sq, minimalMonomialExponents_mul_of_isGeneratedInSingleDegree hd hd]
    rw [hmin2] at hη
    obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := hη
    have hle_deg : (α₁ + α₂).degree ≤ μ.degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
      exact Finset.sum_le_sum fun v _ ↦ hημ v
    rw [map_add, hd.2 α₁ hα₁, hd.2 α₂ hα₂] at hle_deg
    omega
  obtain ⟨t, ht⟩ := Ideal.exists_isMinimalPrimaryDecomposition (I ^ 2)
  have hinf_eq : t.inf id = I ^ 2 := (Ideal.isMinimalPrimaryDecomposition_iff_ideal.mp ht).1
  have hex_Q : ∃ Q ∈ t, monomial μ (1 : k) ∉ Q := by
    by_contra! hall
    exact hμ_not_mem (hinf_eq ▸ Submodule.mem_finsetInf.mpr hall)
  obtain ⟨Q, hQt, hμ_notQ⟩ := hex_Q
  let P := Q.radical
  have hQP : Q.IsPPrimary P := ⟨(Ideal.isMinimalPrimaryDecomposition_iff_ideal.mp ht).2.1 hQt, rfl⟩
  have hIQ : I ^ 2 ≤ Q := hinf_eq ▸ Finset.inf_le hQt
  have hP_ass2 : P ∈ (I ^ 2).associatedPrimes := Ideal.radical_mem_associatedPrimes_of_mem ht hQt
  have hass2 : (I ^ 2).associatedPrimes = I.associatedPrimes := by
    simpa only [pow_one] using (MvPolynomial.assStabilityIndex_eq_one_iff
      hI.isPolymatroidalIdeal.exists_assStability).mp h1 2 (by omega)
  have hP_min : P ∈ I.minimalPrimes := by
    rw [hass2, hI.isSquarefreeMonomialIdeal.associatedPrimes_eq_minimalPrimes] at hP_ass2
    exact hP_ass2
  let T : Set V := {v : V | X v ∈ P}
  have hPT : P = coordVarIdeal k T := by
    have hP_ass : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) := by
      rw [← Ideal.ideal_associatedPrimes_eq_quotient, ← hass2]; exact hP_ass2
    exact hI.isPolymatroidalIdeal.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime hP_ass
  have hi_mem : i ∈ T := by
    have hmul : monomial μ (1 : k) * X i = monomial β (1 : k) * monomial γ (1 : k) := by
      rw [X, monomial_mul_monomial, monomial_mul_monomial, mul_one]
      refine congrArg (monomial · (1 : k)) ?_
      ext v
      simp only [μ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> subst_vars <;> omega
    have hmemQ : monomial μ (1 : k) * X i ∈ Q :=
      hIQ (hmul ▸ sq I ▸ Ideal.mul_mem_mul hβ.prop hγ.prop)
    exact (hQP.mem_or_mem hmemQ).resolve_left hμ_notQ
  have hj_mem : j ∈ T := by
    have hmul : monomial μ (1 : k) * X j = monomial α (1 : k) * monomial γ (1 : k) := by
      rw [X, monomial_mul_monomial, monomial_mul_monomial, mul_one]
      refine congrArg (monomial · (1 : k)) ?_
      ext v
      have hv := congrFun (congrArg DFunLike.coe heq) v
      simp only [μ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hv ⊢
      split_ifs at hv ⊢ <;> subst_vars <;> omega
    have hmemQ : monomial μ (1 : k) * X j ∈ Q :=
      hIQ (hmul ▸ sq I ▸ Ideal.mul_mem_mul hα.prop hγ.prop)
    exact (hQP.mem_or_mem hmemQ).resolve_left hμ_notQ
  have hex_only : ∀ u ∈ T, ∃ δ ∈ minimalMonomialExponents I,
      (∀ v ∈ T, v ≠ u → δ v = 0) ∧ 1 ≤ δ u := fun u hu ↦ by
    have hnot_le : ¬ I ≤ coordVarIdeal k (T \ {u}) := fun hle ↦ by
      have hlt : coordVarIdeal k (T \ {u}) < P := by
        refine lt_of_le_of_ne (hPT ▸ coordVarIdeal_mono k Set.sdiff_subset) fun hEq ↦ ?_
        have hXu : X (R := k) u ∈ coordVarIdeal k (T \ {u}) := hEq.symm ▸ hu
        rw [X, mem_coordVarIdeal_monomial_one_iff] at hXu
        obtain ⟨w, ⟨_, hwu⟩, hw1⟩ := hXu
        exact hwu (by_contra fun h ↦ by rw [Finsupp.single_eq_of_ne h] at hw1; omega)
      exact not_le_of_gt hlt (hP_min.2 ⟨inferInstance, hle⟩ hlt.le)
    have hnot_sub : ¬ ∀ δ ∈ minimalMonomialExponents I,
        monomial δ (1 : k) ∈ coordVarIdeal k (T \ {u}) := fun hall ↦ by
      apply hnot_le
      rw [hI.isPolymatroidalIdeal.isMonomialIdeal.eq_span_minimalMonomialExponents, Ideal.span_le]
      rintro _ ⟨δ, hδ, rfl⟩
      exact hall δ hδ
    push Not at hnot_sub
    obtain ⟨δ, hδ, hδ_not⟩ := hnot_sub
    have hδ_zero : ∀ v ∈ T, v ≠ u → δ v = 0 := fun v hvT hvu ↦ by
      by_contra hv0
      exact hδ_not ((mem_coordVarIdeal_monomial_one_iff _ _).mpr ⟨v, ⟨hvT, hvu⟩, by omega⟩)
    obtain ⟨v, hvT, hv1⟩ := (mem_coordVarIdeal_monomial_one_iff _ _).mp (hPT ▸ hP_min.le hδ.prop)
    have hvu : v = u := by_contra fun hne ↦ by have := hδ_zero v hvT hne; omega
    exact ⟨δ, hδ, hδ_zero, hvu ▸ hv1⟩
  obtain ⟨δ₁, hδ₁, hδ₁_zero, _⟩ := hex_only i hi_mem
  obtain ⟨δ₂, hδ₂, hδ₂_zero, _⟩ := hex_only j hj_mem
  let sExp : V →₀ ℕ := (δ₁ + δ₂).filter (· ∉ T)
  have hs_notP : monomial sExp (1 : k) ∉ P := by
    rw [hPT, mem_coordVarIdeal_monomial_one_iff]
    rintro ⟨v, hvT, hv1⟩
    simp [sExp, hvT] at hv1
  have hle_s : δ₁ + δ₂ ≤ sExp + μ := fun v ↦ by
    by_cases hvT : v ∈ T
    · simp only [sExp, Finsupp.add_apply, Finsupp.filter_apply, hvT, not_true_eq_false,
        ite_false, zero_add]
      rcases eq_or_ne v i with rfl | hvi
      · have := hI.le_one_of_mem_minimalMonomialExponents hδ₁ v
        have := hδ₂_zero v hvT hij
        simp only [μ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · rcases eq_or_ne v j with rfl | hvj
        · have := hδ₁_zero v hvT hij.symm
          have := hI.le_one_of_mem_minimalMonomialExponents hδ₂ v
          simp only [μ, Finsupp.add_apply]; omega
        · have := hδ₁_zero v hvT hvi
          have := hδ₂_zero v hvT hvj
          omega
    · simp only [sExp, Finsupp.add_apply, Finsupp.filter_apply, hvT, not_false_eq_true,
        ite_true]; omega
  have hs_mul_mem : monomial μ (1 : k) * monomial sExp (1 : k) ∈ Q := by
    rw [monomial_mul_monomial, mul_one, add_comm μ sExp]
    exact hIQ (monomial_one_mem_of_le hle_s
      (by rw [sq, ← mul_one (1 : k), ← monomial_mul_monomial]
          exact Ideal.mul_mem_mul hδ₁.prop hδ₂.prop))
  exact hs_notP ((hQP.mem_or_mem hs_mul_mem).resolve_left hμ_notQ)

end MvPolynomial
