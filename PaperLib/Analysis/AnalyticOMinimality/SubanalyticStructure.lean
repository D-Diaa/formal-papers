/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.SubanalyticElimination
public import PaperLib.ModelTheory.OMinimality.Basic

/-!
# Quantifier Elimination, Strong O-Minimality, and Term Witnessing for $\mathbb{R}_{\mathrm{an}}^*$

Derives the four Stage 2A theorems for `Real.anInvFamily` ($\mathcal{F}_{\mathrm{an}}(\cdot^{-1})$)
and `Real.anStarFamily` ($\mathcal{F}_{\mathrm{an}}^*$) from
`Real.hasFiberElimination_of_isBasicAnalyticUnit`:

1. `Real.hasQuantifierElimination_anInvFamily` and `Real.hasQuantifierElimination_anStarFamily`:
   full quantifier elimination for `realExpansionTheory anInvFamily` and
   `realExpansionTheory anStarFamily`;
2. `Real.isStronglyOMinimal_anStarFamily`: strong o-minimality of `realExpansion anStarFamily` on
   `ℝ` via uniform interval complexity;
3. `Real.exists_isTermFun_witness_anStar`: global piecewise `Real.anStarFamily`-term witnessing for
   existential projections of quantifier-free definable sets.

## Main declarations

* `Real.hasQuantifierElimination_anInvFamily`
* `Real.hasQuantifierElimination_anStarFamily`
* `Real.isStronglyOMinimal_anStarFamily`
* `Real.exists_isTermFun_witness_anStar`
-/

@[expose] public section

open Filter Topology FirstOrder FirstOrder.Language

namespace Real

/-! ### 1. Quantifier Elimination for `Real.anInvFamily` and `Real.anStarFamily` -/

private lemma isQFDefinableIn_anInv_of_isBoundedSubanalytic {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : IsBoundedSubanalytic S) : IsQFDefinableIn anInvFamily S := by
  rcases hS with ⟨N, k, B, hB, rfl⟩
  exact IsQFDefinableIn.iUnion_finite fun i ↦
    (hasFiberElimination_of_isBasicAnalyticUnit k m (B i) (hB i)).1

/-- **Denef–van den Dries Quantifier Elimination for $\mathbb{R}_{\mathrm{an}}(\cdot^{-1})$**:
the complete theory `realExpansionTheory anInvFamily` admits full quantifier elimination. -/
theorem hasQuantifierElimination_anInvFamily :
    (realExpansionTheory anInvFamily).HasQuantifierElimination := by
  refine hasQuantifierElimination_realExpansionTheory_of_proj_snoc fun n S hS ↦ ?_
  refine isQFDefinableIn_of_coordInv_inter_unitCube (fun _ ↦ subset_rfl) fun εx ↦ ?_
  exact isQFDefinableIn_anInv_of_isBoundedSubanalytic
    (isBoundedSubanalytic_coordInv_proj_snoc (hS.mono anInvFamily_subset_anStarFamily) εx)

/-- **Quantifier Elimination for $\mathbb{R}_{\mathrm{an}}^*$**: the complete theory
`realExpansionTheory anStarFamily` admits full quantifier elimination. -/
theorem hasQuantifierElimination_anStarFamily :
    (realExpansionTheory anStarFamily).HasQuantifierElimination := by
  refine hasQuantifierElimination_realExpansionTheory_of_proj_snoc fun n S hS ↦ ?_
  refine isQFDefinableIn_of_coordInv_inter_unitCube anInvFamily_subset_anStarFamily fun εx ↦ ?_
  exact (isQFDefinableIn_anInv_of_isBoundedSubanalytic
    (isBoundedSubanalytic_coordInv_proj_snoc hS εx)).mono anInvFamily_subset_anStarFamily

/-! ### 2. Strong O-Minimality of $\mathbb{R}_{\mathrm{an}}^*$ -/

private lemma hasUniformConnectedCover_of_isBoundedSubanalytic_snoc {n : ℕ}
    {T : Set (Fin (n + 1) → ℝ)} (hT : IsBoundedSubanalytic T) :
    HasUniformConnectedCover T := by
  rcases hT with ⟨N, k, B, hB, rfl⟩
  let e : Fin ((n + 1) + k) ≃ Fin (n + (1 + k)) := finCongr (Nat.add_assoc n 1 k)
  refine HasUniformConnectedCover.iUnion_fin fun i ↦ ?_
  let B' : Set (Fin (n + (1 + k)) → ℝ) := {z | z ∈ unitCube (n + (1 + k)) ∧ z ∘ e ∈ B i}
  have hB'_cov : HasUniformConnectedCover B' :=
    (hasFiberElimination_of_isBasicAnalyticUnit (1 + k) n B' ((hB i).preimage_coord e)).2.1
  let Ψ : (Fin n → ℝ) → (Fin (1 + k) → ℝ) → (Fin 1 → ℝ) := fun _ y _ ↦ y 0
  have hΨ_cont : ∀ x : Fin n → ℝ,
      ContinuousOn (Ψ x) {y : Fin (1 + k) → ℝ | Fin.append x y ∈ B'} :=
    fun _ ↦ (continuous_pi fun _ ↦ continuous_apply 0).continuousOn
  refine (hB'_cov.image_fiber Ψ hΨ_cont).of_eq ?_
  ext z
  simp only [Set.mem_ofPred_eq, B', Ψ]
  constructor
  · rintro ⟨y, ⟨_, hyB⟩, hzy⟩
    let w : Fin k → ℝ := fun r ↦ y (Fin.natAdd 1 r)
    refine ⟨w, ?_⟩
    have hcomp : Fin.append (z ∘ Fin.castAdd 1) y ∘ e = Fin.append z w := by
      ext idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · refine Fin.lastCases ?_ (fun c ↦ ?_) a
        · have he : e (Fin.castAdd k (Fin.last n)) = Fin.natAdd n (0 : Fin (1 + k)) := by
            ext; simp [e]
          have hz0 : z (Fin.last n) = y 0 := by
            have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
            rw [hlast]
            exact congrFun hzy 0
          simp only [Function.comp_apply, he, Fin.append_left, Fin.append_right, hz0]
        · have he : e (Fin.castAdd k c.castSucc) = Fin.castAdd (1 + k) c := by ext; simp [e]
          simp only [Function.comp_apply, he, Fin.append_left]
          rfl
      · have he : e (Fin.natAdd (n + 1) b) = Fin.natAdd n (Fin.natAdd 1 b) := by
          ext; simp [e, Nat.add_assoc]
        simp only [Function.comp_apply, he, Fin.append_right, w]
    rwa [hcomp] at hyB
  · rintro ⟨w, hwB⟩
    let y : Fin (1 + k) → ℝ := Fin.append ![z (Fin.last n)] w
    have hcomp : Fin.append (z ∘ Fin.castAdd 1) y ∘ e = Fin.append z w := by
      ext idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · refine Fin.lastCases ?_ (fun c ↦ ?_) a
        · have he : e (Fin.castAdd k (Fin.last n)) = Fin.natAdd n (0 : Fin (1 + k)) := by
            ext; simp [e]
          simp only [Function.comp_apply, he, Fin.append_left, Fin.append_right, y]
          rfl
        · have he : e (Fin.castAdd k c.castSucc) = Fin.castAdd (1 + k) c := by ext; simp [e]
          simp only [Function.comp_apply, he, Fin.append_left]
          rfl
      · have he : e (Fin.natAdd (n + 1) b) = Fin.natAdd n (Fin.natAdd 1 b) := by
          ext; simp [e, Nat.add_assoc]
        simp only [Function.comp_apply, he, Fin.append_right, y]
    have hcube : Fin.append (z ∘ Fin.castAdd 1) y ∈ unitCube (n + (1 + k)) :=
      mem_unitCube_iff.mpr fun idx ↦ by
        have hmem := mem_unitCube_iff.mp ((hB i).subset_unitCube hwB) (e.symm idx)
        have hval := congrFun hcomp (e.symm idx)
        rw [← hval] at hmem
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hmem
    refine ⟨y, ⟨hcube, hcomp.symm ▸ hwB⟩, ?_⟩
    ext j
    fin_cases j
    simp only [Function.comp_apply, y]
    rfl

private lemma hasIntervalComplexityLe_inv_image_of_hasUniformConnectedCover {n : ℕ}
    {T : Set (Fin (n + 1) → ℝ)} (hT : HasUniformConnectedCover T) :
    ∃ M : ℕ, ∀ u : Fin n → ℝ,
      ({y : ℝ | 1 < y ∧ Fin.snoc u y⁻¹ ∈ T}.HasIntervalComplexityLe M ∧
        {y : ℝ | y < -1 ∧ Fin.snoc u y⁻¹ ∈ T}.HasIntervalComplexityLe M) := by
  rcases hT with ⟨M, C, hC, hEq⟩
  refine ⟨2 * M, fun u ↦ ?_⟩
  let D : Fin M → Set ℝ := fun i ↦ (fun v : Fin 1 → ℝ ↦ v 0) '' C i u
  have hfib_eq : {t : ℝ | Fin.snoc u t ∈ T} = ⋃ i : Fin M, D i := by
    ext t
    have hsnoc : Fin.snoc u t = Fin.append u ![t] := by
      ext idx
      refine Fin.lastCases ?_ (fun j ↦ ?_) idx
      · have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by ext; simp
        rw [Fin.snoc_last, hlast, Fin.append_right]; rfl
      · rw [Fin.snoc_castSucc]; exact (Fin.append_left u ![t] j).symm
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, D]
    rw [hsnoc]
    constructor
    · intro ht
      have ht' : (![t] : Fin 1 → ℝ) ∈ ⋃ i : Fin M, C i u := (hEq u) ▸ ht
      rcases Set.mem_iUnion.mp ht' with ⟨i, hi⟩
      exact ⟨i, ![t], hi, rfl⟩
    · rintro ⟨i, v, hv, rfl⟩
      have hv_eq : ![v 0] = v := by ext j; fin_cases j; rfl
      rw [hv_eq]
      have hv_mem : v ∈ {y : Fin 1 → ℝ | Fin.append u y ∈ T} :=
        (hEq u).symm ▸ Set.mem_iUnion.mpr ⟨i, hv⟩
      exact hv_mem
  have hinv_Ioo : ∀ (a b : ℝ), (0 ∉ Set.Ioo a b) →
      ((fun t : ℝ ↦ t⁻¹) ''
        (⋃ i : Fin M, D i ∩ Set.Ioo a b)).HasIntervalComplexityLe (2 * M) := by
    intro a b h0
    rw [Set.image_iUnion]
    have hpiece : ∀ i : Fin M,
        ((fun t : ℝ ↦ t⁻¹) '' (D i ∩ Set.Ioo a b)).HasIntervalComplexityLe 2 := by
      intro i
      have hconn1 : IsPreconnected (D i) :=
        (hC i u).image _ (continuous_apply 0).continuousOn
      have hconn2 : IsPreconnected (D i ∩ Set.Ioo a b) :=
        isPreconnected_iff_ordConnected.mpr
          ((isPreconnected_iff_ordConnected.mp hconn1).inter Set.ordConnected_Ioo)
      have hcont_inv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (D i ∩ Set.Ioo a b) := fun t ht ↦
        (continuousAt_inv₀ fun ht0 ↦ h0 (ht0 ▸ ht.2)).continuousWithinAt
      exact hasIntervalComplexityLe_two_of_isPreconnected (hconn2.image _ hcont_inv)
    have haux : ∀ (m : ℕ) (S : Fin m → Set ℝ), (∀ i, (S i).HasIntervalComplexityLe 2) →
        (⋃ i, S i).HasIntervalComplexityLe (2 * m) := by
      intro m S hS
      induction m with
      | zero => exact Set.hasIntervalComplexityLe_zero_iff.mpr (by ext; simp)
      | succ m ih =>
        have hU : (⋃ i : Fin (m + 1), S i) = S 0 ∪ ⋃ i : Fin m, S i.succ := by
          ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
        rw [hU, show 2 * (m + 1) = 2 + 2 * m by ring]
        exact hasIntervalComplexityLe_union (hS 0) (ih (fun i ↦ S i.succ) fun i ↦ hS i.succ)
    exact haux M _ hpiece
  constructor
  · have heq : {y : ℝ | 1 < y ∧ Fin.snoc u y⁻¹ ∈ T} =
        (fun t : ℝ ↦ t⁻¹) '' (⋃ i : Fin M, D i ∩ Set.Ioo 0 1) := by
      rw [← Set.iUnion_inter, ← hfib_eq]
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨hy1, hyT⟩
        have hpos : 0 < y⁻¹ := inv_pos.mpr (by linarith)
        exact ⟨y⁻¹, ⟨hyT, hpos, inv_lt_one_of_one_lt₀ hy1⟩, inv_inv y⟩
      · rintro ⟨t, ⟨htT, ht0, ht1⟩, rfl⟩
        exact ⟨(one_lt_inv₀ ht0).mpr ht1, by simpa only [inv_inv] using htT⟩
    rw [heq]
    exact hinv_Ioo 0 1 (fun h ↦ lt_irrefl (0 : ℝ) h.1)
  · have heq : {y : ℝ | y < -1 ∧ Fin.snoc u y⁻¹ ∈ T} =
        (fun t : ℝ ↦ t⁻¹) '' (⋃ i : Fin M, D i ∩ Set.Ioo (-1) 0) := by
      rw [← Set.iUnion_inter, ← hfib_eq]
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨hy1, hyT⟩
        have hinv_lt : (-y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        rw [inv_neg] at hinv_lt
        exact ⟨y⁻¹, ⟨hyT, by linarith, inv_lt_zero.mpr (by linarith)⟩, inv_inv y⟩
      · rintro ⟨t, ⟨htT, ht1, ht0⟩, rfl⟩
        have hneg : 0 < -t := by linarith
        have hinv_gt : 1 < (-t)⁻¹ := (one_lt_inv₀ hneg).mpr (by linarith)
        rw [inv_neg] at hinv_gt
        exact ⟨by linarith, by simpa only [inv_inv] using htT⟩
    rw [heq]
    exact hinv_Ioo (-1) 0 (fun h ↦ lt_irrefl (0 : ℝ) h.2)

/-- **Strong O-Minimality of $\mathbb{R}_{\mathrm{an}}^*$**: `realExpansion anStarFamily` is
strongly o-minimal on `ℝ` (every model of `realExpansionTheory anStarFamily` is o-minimal). -/
theorem isStronglyOMinimal_anStarFamily :
    (realExpansion anStarFamily).IsStronglyOMinimal ℝ := by
  rw [isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn]
  intro n φ
  rw [Formula.hasUniformIntervalComplexityIn_iff]
  let S : Set (Fin (n + 1) → ℝ) := {z | φ.Realize (Sum.elim (Fin.init z) ![z (Fin.last n)])}
  have hS_def : (Set.univ : Set ℝ).Definable (realExpansion anStarFamily) S := by
    let rel : Fin n ⊕ Fin 1 → Fin (n + 1) := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
    refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel (Sum.inr ∘ rel), ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq, S, Formula.realize_relabel]
    refine iff_of_eq (congrArg φ.Realize (funext fun idx ↦ ?_))
    rcases idx with i | j
    · simp [rel, Fin.init]
    · fin_cases j; simp [rel]
  have hS_qf : IsQFDefinableIn anStarFamily S :=
    (isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory
      hasQuantifierElimination_anStarFamily).mp hS_def
  let T : (Fin (n + 1) → Bool) → Set (Fin (n + 1) → ℝ) :=
    fun ε ↦ (coordInv ε ⁻¹' S) ∩ unitCube (n + 1)
  have hT_cov : ∀ ε : Fin (n + 1) → Bool, HasUniformConnectedCover (T ε) := fun ε ↦
    hasUniformConnectedCover_of_isBoundedSubanalytic_snoc
      (isBoundedSubanalytic_inter_unitCube_of_isQFDefinableIn_anStar
        (hS_qf.preimage_termVec fun i ↦
          (isTermFun_coordInv_anInv ε i).mono anInvFamily_subset_anStarFamily)).1
  choose M_mid hM_mid using fun εx : Fin n → Bool ↦
    hasIntervalComplexityLe_of_hasUniformConnectedCover_one (hT_cov (Fin.snoc εx false))
  choose M_out hM_out using fun εx : Fin n → Bool ↦
    hasIntervalComplexityLe_inv_image_of_hasUniformConnectedCover (hT_cov (Fin.snoc εx true))
  let M_tot : ℕ :=
    Finset.univ.sup fun εx : Fin n → Bool ↦ M_mid εx + (M_out εx + M_out εx)
  refine ⟨M_tot, fun a ↦ ?_⟩
  obtain ⟨εx, hεx⟩ := exists_mem_coordInvRegion a
  let u : Fin n → ℝ := coordInv εx a
  have hu : u ∈ unitCube n := coordInv_mem_unitCube_of_mem_region hεx
  have hcoord_snoc : ∀ (εy : Bool) (y : ℝ),
      coordInv (Fin.snoc εx εy) (Fin.snoc u y) = Fin.snoc a (if εy then y⁻¹ else y) := by
    intro εy y
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [coordInv_apply, Fin.snoc_last]
    · simp only [coordInv_apply, Fin.snoc_castSucc, u]
      have hinv := congrFun (coordInv_involutive εx a) j
      simpa only [coordInv_apply] using hinv
  have hfib_split : {y : ℝ | φ.Realize (Sum.elim a ![y])} =
      {y : ℝ | Fin.snoc u y ∈ T (Fin.snoc εx false)} ∪
        ({y : ℝ | 1 < y ∧ Fin.snoc u y⁻¹ ∈ T (Fin.snoc εx true)} ∪
          {y : ℝ | y < -1 ∧ Fin.snoc u y⁻¹ ∈ T (Fin.snoc εx true)}) := by
    ext y
    have hS_snoc : Fin.snoc a y ∈ S ↔ φ.Realize (Sum.elim a ![y]) := by
      simp only [S, Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    simp only [Set.mem_union, Set.mem_ofPred_eq, T, Set.mem_inter_iff, Set.mem_preimage,
      hcoord_snoc, Bool.false_eq_true, ↓reduceIte, inv_inv, finSnoc_mem_unitCube_iff, hu,
      true_and, ← hS_snoc]
    constructor
    · intro hyS
      by_cases hgt : 1 < y
      · right; left
        exact ⟨hgt, hyS, (inv_pos.mpr (by linarith)).le.trans' (by norm_num),
          (inv_lt_one_of_one_lt₀ hgt).le⟩
      · by_cases hlt : y < -1
        · right; right
          have hinv_le : (-y)⁻¹ ≤ 1 := by
            simpa using inv_anti₀ zero_lt_one (by linarith : (1 : ℝ) ≤ -y)
          rw [inv_neg] at hinv_le
          exact ⟨hlt, hyS, by linarith, (inv_lt_zero.mpr (by linarith)).le.trans zero_le_one⟩
        · left
          exact ⟨hyS, not_lt.mp hlt, not_lt.mp hgt⟩
    · rintro (⟨hyS, _⟩ | ⟨_, hyS, _⟩ | ⟨_, hyS, _⟩) <;> exact hyS
  rw [hfib_split]
  have hle : M_mid εx + (M_out εx + M_out εx) ≤ M_tot :=
    Finset.le_sup (f := fun εx : Fin n → Bool ↦ M_mid εx + (M_out εx + M_out εx))
      (Finset.mem_univ εx)
  exact (hasIntervalComplexityLe_union (hM_mid εx u)
    (hasIntervalComplexityLe_union (hM_out εx u).1 (hM_out εx u).2)).mono hle

/-! ### 3. Global Piecewise Term Witnessing for $\mathbb{R}_{\mathrm{an}}^*$ -/

/-- **Global Piecewise Term Witnessing for $\mathbb{R}_{\mathrm{an}}^*$**: every quantifier-free
definable subset `S ⊆ ℝ^{m+1}` in `Real.anStarFamily` admits finitely many
`Real.anStarFamily`-term functions selecting a witness `y` whenever `∃ y, Fin.snoc x y ∈ S`. -/
theorem exists_isTermFun_witness_anStar {m : ℕ} {S : Set (Fin (m + 1) → ℝ)}
    (hS : IsQFDefinableIn anStarFamily S) :
    ∃ (N : ℕ) (t : Fin N → (Fin m → ℝ) → ℝ),
      (∀ i, IsTermFun anStarFamily (t i)) ∧
      ∀ x : Fin m → ℝ, (∃ y : ℝ, Fin.snoc x y ∈ S) →
        ∃ i, Fin.snoc x (t i x) ∈ S :=
  exists_isTermFun_witness_of_basicAnalytic
    (fun m k B hB ↦
      let ⟨_, _, N, τ, hτ_term, hτ_wit⟩ :=
        hasFiberElimination_of_isBasicAnalyticUnit k m B hB
      ⟨N, τ, hτ_term, fun x _ hx ↦ hτ_wit x hx⟩)
    hS

end Real
