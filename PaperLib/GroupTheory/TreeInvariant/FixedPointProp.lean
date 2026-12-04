module

public import PaperLib.GroupTheory.GroupAction.WreathSign.LeafFixing
public import PaperLib.GroupTheory.TreeInvariant.Topology

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Fixed-Point Proportion on Rooted Tree Automorphisms

Develops the fixed-point proportion (`TreeAut.fixedPointProp`) for subsets and subgroups of
`TreeAut X`, levelwise leaf-fixing ratios (`TreeAut.levelLeafFixingRatio`), antitonicity and
convergence for subgroups and iterated wreath sets `W_S`, topological closure invariance, the
finite-index bound (`TreeAut.fixedPointProp_le_relIndex_mul`) and null-FPP inheritance
(`TreeAut.fixedPointProp_eq_zero_of_le_of_relIndex_ne_zero`), ray stabilizers
(`TreeAut.rayStabilizer`), monotone-chain upper semicontinuity and Baire-category continuity
(`TreeAut.limsup_fixedPointProp_le_iSup`, `TreeAut.tendsto_fixedPointProp_of_isClosed`), and
positive/negative `[Nontrivial]` `Fin 2` witnesses.

## Main declarations

- `TreeAut.levelLeafFixingRatio`, `TreeAut.fixedPointProp`,
  `TreeAut.levelLeafFixingRatio_subgroup_eq`, `TreeAut.antitone_levelLeafFixingRatio_subgroup`,
  `TreeAut.tendsto_levelLeafFixingRatio_subgroup`, `TreeAut.fixedPointProp_subgroup_eq_iInf`,
  `TreeAut.antitone_levelLeafFixingRatio_iteratedWreathSet`,
  `TreeAut.tendsto_levelLeafFixingRatio_iteratedWreathSet`,
  `TreeAut.fixedPointProp_iteratedWreathSet_eq_iInf`, `TreeAut.levelLeafFixingRatio_closure`,
  `TreeAut.fixedPointProp_topologicalClosure`,
  `TreeAut.fixedPointProp_subgroup_topologicalClosure`, `TreeAut.fixedPointProp_le_relIndex_mul`,
  `TreeAut.fixedPointProp_eq_zero_of_le_of_relIndex_ne_zero`, `TreeAut.rayStabilizer`,
  `TreeAut.isClosed_rayStabilizer`, `TreeAut.fixedPointProp_rayStabilizer`,
  `TreeAut.limsup_fixedPointProp_le_iSup`, `TreeAut.tendsto_fixedPointProp_of_isClosed`
- `TreeAut.Fin2.fixedPointProp_bot`, `TreeAut.Fin2.fixedPointProp_top`,
  `TreeAut.Fin2.fixedPointProp_rayStabilizer`, `TreeAut.Fin2.fixedPointProp_zpowers_odometer`,
  `TreeAut.Fin2.rayStabilizer_relIndex_top_eq_zero`,
  `TreeAut.Fin2.not_fixedPointProp_le_of_not_finiteIndex`, `TreeAut.Fin2.fixedPointProp_bot_ne_top`
-/

@[expose] public section

open Filter Topology

/-! ### 1. Fixed-Point Proportion on `TreeAut X` -/

namespace TreeAut

section FixedPointProp

variable {X : Type*}

/-- Finite-level leaf-fixing ratio of a subset $S \subseteq \mathrm{Aut}(X^*)$ at depth $n$. -/
noncomputable def levelLeafFixingRatio (S : Set (TreeAut X)) (n : ℕ) : ℝ :=
  (Nat.card {p : TruncatedTreeAut X n // p ∈ TreeAut.truncHom n '' S ∧ p.FixesLeaf} : ℝ) /
    (Nat.card (TreeAut.truncHom n '' S) : ℝ)

/-- Definitional unfolding of `TreeAut.levelLeafFixingRatio`. -/
theorem levelLeafFixingRatio_def (S : Set (TreeAut X)) (n : ℕ) :
    levelLeafFixingRatio S n =
      (Nat.card {p : TruncatedTreeAut X n // p ∈ TreeAut.truncHom n '' S ∧ p.FixesLeaf} : ℝ) /
        (Nat.card (TreeAut.truncHom n '' S) : ℝ) := rfl

/-- Fixed-point proportion $\mathrm{FPP}(S) =
\liminf_{n \to \infty} \mathrm{levelLeafFixingRatio}(S, n)$. -/
noncomputable def fixedPointProp (S : Set (TreeAut X)) : ℝ :=
  Filter.liminf (levelLeafFixingRatio S) Filter.atTop

/-- Definitional unfolding of `TreeAut.fixedPointProp`. -/
theorem fixedPointProp_def (S : Set (TreeAut X)) :
    fixedPointProp S = Filter.liminf (levelLeafFixingRatio S) Filter.atTop := rfl

/-- `levelLeafFixingRatio S n` is always nonnegative. -/
theorem levelLeafFixingRatio_nonneg (S : Set (TreeAut X)) (n : ℕ) :
    0 ≤ levelLeafFixingRatio S n := by
  rw [levelLeafFixingRatio_def]; positivity

/-- Over a finite alphabet $X$, `levelLeafFixingRatio S n ≤ 1`. -/
theorem levelLeafFixingRatio_le_one [Finite X] (S : Set (TreeAut X)) (n : ℕ) :
    levelLeafFixingRatio S n ≤ 1 := by
  rw [levelLeafFixingRatio_def]
  rcases eq_or_ne (Nat.card (TreeAut.truncHom n '' S)) 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)), Nat.card_congr
      (⟨fun ⟨p, hp, hf⟩ ↦ ⟨⟨p, hp⟩, hf⟩, fun ⟨⟨p, hp⟩, hf⟩ ↦ ⟨p, hp, hf⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        {p : TruncatedTreeAut X n // p ∈ TreeAut.truncHom n '' S ∧ p.FixesLeaf} ≃
          {p : ↥(TreeAut.truncHom n '' S) // p.1.FixesLeaf})]
    exact_mod_cast Finite.card_subtype_le (fun p : ↥(TreeAut.truncHom n '' S) ↦ p.1.FixesLeaf)

/-- Over a finite alphabet $X$, `levelLeafFixingRatio S n ∈ [0, 1]`. -/
theorem levelLeafFixingRatio_mem_Icc [Finite X] (S : Set (TreeAut X)) (n : ℕ) :
    levelLeafFixingRatio S n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨levelLeafFixingRatio_nonneg S n, levelLeafFixingRatio_le_one S n⟩

/-- The empty subset has `levelLeafFixingRatio ∅ n = 0` at every depth $n$. -/
@[simp]
theorem levelLeafFixingRatio_empty (n : ℕ) :
    levelLeafFixingRatio (∅ : Set (TreeAut X)) n = 0 := by
  simp [levelLeafFixingRatio_def]

/-- Any nonempty subset has `levelLeafFixingRatio S 0 = 1`. -/
theorem levelLeafFixingRatio_zero_of_nonempty {S : Set (TreeAut X)} (hS : S.Nonempty) :
    levelLeafFixingRatio S 0 = 1 := by
  obtain ⟨g, hg⟩ := hS
  have huniv : TreeAut.truncHom 0 '' S = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ ⟨g, hg, Subsingleton.elim _ _⟩
  rw [levelLeafFixingRatio_def, Nat.card_congr
    (⟨fun p ↦ p.1, fun p ↦ ⟨p, huniv ▸ Set.mem_univ p, TruncatedTreeAut.fixesLeaf_zero p⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {p : TruncatedTreeAut X 0 // p ∈ TreeAut.truncHom 0 '' S ∧ p.FixesLeaf} ≃
        TruncatedTreeAut X 0),
    huniv, Nat.card_coe_set_eq, Set.ncard_univ, TruncatedTreeAut.card_zero]; norm_num

/-- For a subgroup $G \le \mathrm{Aut}(X^*)$, `levelLeafFixingRatio (G : Set _) n` equals
`TruncatedTreeAut.leafFixingRatio (G.map (TreeAut.truncHom n))`. -/
theorem levelLeafFixingRatio_subgroup_eq (G : Subgroup (TreeAut X)) (n : ℕ) :
    levelLeafFixingRatio (G : Set (TreeAut X)) n =
      TruncatedTreeAut.leafFixingRatio (G.map (TreeAut.truncHom n)) := by
  let H := G.map (TreeAut.truncHom n)
  rw [levelLeafFixingRatio_def, TruncatedTreeAut.leafFixingRatio_def,
    Nat.card_congr (⟨fun ⟨p, hp, hf⟩ ↦ ⟨⟨p, hp⟩, hf⟩, fun ⟨⟨p, hp⟩, hf⟩ ↦ ⟨p, hp, hf⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : {p : TruncatedTreeAut X n //
        p ∈ TreeAut.truncHom n '' (G : Set (TreeAut X)) ∧ p.FixesLeaf} ≃ {p : H // p.1.FixesLeaf}),
    Nat.card_congr (⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      ↥(TreeAut.truncHom n '' (G : Set (TreeAut X))) ≃ H)]

private theorem fixesLeaf_castLE {m n : ℕ} (h : m ≤ n) {p : TruncatedTreeAut X n}
    (hp : p.FixesLeaf) : (TruncatedTreeAut.castLE h p).FixesLeaf := by
  rw [TruncatedTreeAut.fixesLeaf_iff] at hp ⊢
  obtain ⟨v, hv⟩ := hp
  refine ⟨⟨v.toList.take m, by rw [List.length_take, v.toList_length]; omega⟩,
    List.Vector.eq _ _ ?_⟩
  have htake := TruncatedTreeAut.take_bottomHom_apply p h v; rw [hv] at htake; exact htake.symm

private theorem ratio_le_of_uniform_fibers {A B : Type*} [Finite A] [Finite B]
    (φ : A → B) {P : A → Prop} {Q : B → Prop} (hPQ : ∀ a : A, P a → Q (φ a))
    {c : ℕ} (hfib : ∀ b : B, Nat.card {a : A // φ a = b} = c) :
    (Nat.card {a : A // P a} : ℝ) / (Nat.card A : ℝ) ≤
      (Nat.card {b : B // Q b} : ℝ) / (Nat.card B : ℝ) := by
  classical
  have := Fintype.ofFinite A; have := Fintype.ofFinite B; have := Fintype.ofFinite {b : B // Q b}
  have hcard : ∀ (T : Set B), Nat.card {a : A // φ a ∈ T} = c * Nat.card T := fun T ↦ by
    rw [Nat.card_congr (⟨fun ⟨a, ha⟩ ↦ ⟨⟨φ a, ha⟩, ⟨a, rfl⟩⟩,
        fun ⟨⟨_, hq⟩, ⟨a, heq⟩⟩ ↦ ⟨a, heq ▸ hq⟩, fun _ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl⟩ :
        {a : A // φ a ∈ T} ≃ Σ b : T, {a : A // φ a = b.1}),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card, mul_comm]
  have hA : Nat.card A = c * Nat.card B := by
    simpa [Nat.card_coe_set_eq, Set.ncard_univ] using hcard Set.univ
  have hP : Nat.card {a : A // P a} ≤ c * Nat.card {b : B // Q b} := by
    refine le_trans ?_ (hcard _).le
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_le_card fun a ha ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, hPQ a (Finset.mem_filter.mp ha).2⟩
  rcases eq_or_ne (Nat.card A) 0 with hA0 | hAne
  · rw [hA0, Nat.cast_zero, div_zero]; positivity
  · have hposc : 0 < c := Nat.pos_of_ne_zero fun hc ↦ hAne (by rw [hA, hc, zero_mul])
    have hposB : 0 < Nat.card B := Nat.pos_of_ne_zero fun hB ↦ hAne (by rw [hA, hB, mul_zero])
    rw [hA, Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (Nat.card B) hP).trans_eq (by ring)

/-- For any subgroup $G \le \mathrm{Aut}(X^*)$ over a finite alphabet $X$,
`levelLeafFixingRatio (G : Set (TreeAut X))` is antitone in the depth $n$. -/
theorem antitone_levelLeafFixingRatio_subgroup [Finite X] (G : Subgroup (TreeAut X)) :
    Antitone (levelLeafFixingRatio (G : Set (TreeAut X))) := fun m n hmn ↦ by
  simp only [levelLeafFixingRatio_subgroup_eq, TruncatedTreeAut.leafFixingRatio_def]
  let Gm := G.map (TreeAut.truncHom m); let Gn := G.map (TreeAut.truncHom n)
  let φ : Gn →* Gm :=
    { toFun := fun p ↦ ⟨TruncatedTreeAut.castLE hmn p.1, by
        obtain ⟨g, hg, hp⟩ := p.2; exact ⟨g, hg, by rw [← hp, TruncatedTreeAut.castLE_truncHom]⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨g, hg, hq⟩ := q.2
    exact ⟨⟨TreeAut.truncHom n g, ⟨g, hg, rfl⟩⟩, Subtype.ext (by simp [φ, hq])⟩
  refine ratio_le_of_uniform_fibers φ (fun _ hp ↦ fixesLeaf_castLE hmn hp) (c := Nat.card φ.ker)
    fun q ↦ ?_
  obtain ⟨p₀, rfl⟩ := hsurj q
  exact Nat.card_congr ⟨fun ⟨p, hp⟩ ↦ ⟨p * p₀⁻¹, by simp [MonoidHom.mem_ker, hp]⟩,
    fun ⟨k, hk⟩ ↦ ⟨k * p₀, by rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]⟩,
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩

private theorem liminf_mem_Icc_of_mem_Icc {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) :
    Filter.liminf f Filter.atTop ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun _ : ℕ ↦ (0 : ℝ)) :=
    ⟨0, Filter.Eventually.of_forall (p := fun _ : ℕ ↦ (0 : ℝ) ≥ 0) fun _ ↦ le_rfl⟩
  have h1 : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun _ : ℕ ↦ (1 : ℝ)) :=
    ⟨1, Filter.Eventually.of_forall (p := fun _ : ℕ ↦ (1 : ℝ) ≤ 1) fun _ ↦ le_rfl⟩
  have hf_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f :=
    ⟨1, Filter.Eventually.of_forall (p := fun n : ℕ ↦ f n ≤ 1) fun n ↦ (hf n).2⟩
  have hf_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f :=
    ⟨0, Filter.Eventually.of_forall (p := fun n : ℕ ↦ f n ≥ 0) fun n ↦ (hf n).1⟩
  refine ⟨?_, ?_⟩
  · rw [← Filter.liminf_const (0 : ℝ) (f := (Filter.atTop : Filter ℕ))]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ (hf n).1)
      h0 hf_le.isCoboundedUnder_ge
  · rw [← Filter.liminf_const (1 : ℝ) (f := (Filter.atTop : Filter ℕ))]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ (hf n).2)
      hf_ge h1.isCoboundedUnder_ge

/-- Over a finite alphabet $X$, `0 ≤ fixedPointProp S`. -/
theorem fixedPointProp_nonneg [Finite X] (S : Set (TreeAut X)) : 0 ≤ fixedPointProp S :=
  (liminf_mem_Icc_of_mem_Icc (levelLeafFixingRatio_mem_Icc S)).1

/-- Over a finite alphabet $X$, `fixedPointProp S ≤ 1`. -/
theorem fixedPointProp_le_one [Finite X] (S : Set (TreeAut X)) : fixedPointProp S ≤ 1 :=
  (liminf_mem_Icc_of_mem_Icc (levelLeafFixingRatio_mem_Icc S)).2

/-- Over a finite alphabet $X$, `fixedPointProp S ∈ [0, 1]`. -/
theorem fixedPointProp_mem_Icc [Finite X] (S : Set (TreeAut X)) :
    fixedPointProp S ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fixedPointProp_nonneg S, fixedPointProp_le_one S⟩

/-- `fixedPointProp ∅ = 0`. -/
@[simp]
theorem fixedPointProp_empty : fixedPointProp (∅ : Set (TreeAut X)) = 0 := by
  have hfun : levelLeafFixingRatio (∅ : Set (TreeAut X)) = fun _ ↦ 0 :=
    funext levelLeafFixingRatio_empty
  rw [fixedPointProp_def, hfun, Filter.liminf_const]

/-- For a subgroup $G \le \mathrm{Aut}(X^*)$ over a finite alphabet $X$, the levelwise ratios
converge to `fixedPointProp G`. -/
theorem tendsto_levelLeafFixingRatio_subgroup [Finite X] (G : Subgroup (TreeAut X)) :
    Filter.Tendsto (levelLeafFixingRatio (G : Set (TreeAut X))) Filter.atTop
      (𝓝 (fixedPointProp (G : Set (TreeAut X)))) := by
  have htend := tendsto_atTop_ciInf (antitone_levelLeafFixingRatio_subgroup G)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact levelLeafFixingRatio_nonneg _ n⟩
  rwa [← htend.liminf_eq] at htend

/-- For a subgroup $G \le \mathrm{Aut}(X^*)$ over a finite alphabet $X$,
`fixedPointProp (G : Set (TreeAut X)) = ⨅ n, levelLeafFixingRatio (G : Set (TreeAut X)) n`. -/
theorem fixedPointProp_subgroup_eq_iInf [Finite X] (G : Subgroup (TreeAut X)) :
    fixedPointProp (G : Set (TreeAut X)) =
      ⨅ n : ℕ, levelLeafFixingRatio (G : Set (TreeAut X)) n :=
  (tendsto_atTop_ciInf (antitone_levelLeafFixingRatio_subgroup G)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact levelLeafFixingRatio_nonneg _ n⟩).liminf_eq

private def iteratedWreathSetCastSuccFiberEquiv (S : Set (Equiv.Perm X)) (n : ℕ)
    (q : TruncatedTreeAut.iteratedWreathSet X S n) :
    {p : TruncatedTreeAut.iteratedWreathSet X S (n + 1) //
        TruncatedTreeAut.castSucc n p.1 = q.1} ≃ (List.Vector X n → S) := by
  induction n with
  | zero => exact
    { toFun := fun p _ ↦
        ⟨p.1.1.firstLevelPerm, (TruncatedTreeAut.mem_iteratedWreathSet_succ_iff.mp p.1.2).1⟩
      invFun := fun f ↦ ⟨⟨TruncatedTreeAut.depthOneOfPerm (f List.Vector.nil).1,
        TruncatedTreeAut.mem_iteratedWreathSet_succ_iff.mpr
          ⟨by rw [TruncatedTreeAut.firstLevelPerm_depthOneOfPerm]; exact (f List.Vector.nil).2,
            fun _ ↦ TruncatedTreeAut.mem_iteratedWreathSet_zero_iff.mpr
              ⟨(f List.Vector.nil).1, (f List.Vector.nil).2⟩⟩⟩, Subsingleton.elim _ _⟩
      left_inv := fun _ ↦ Subtype.ext <| Subtype.ext <| TruncatedTreeAut.ext_succ
        (TruncatedTreeAut.firstLevelPerm_depthOneOfPerm _) fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ funext fun v ↦ Subtype.ext <| by
        obtain rfl : v = List.Vector.nil := List.Vector.eq_of_length_zero rfl _ _
        exact TruncatedTreeAut.firstLevelPerm_depthOneOfPerm _ }
  | succ m ih =>
    let e1 : {p : TruncatedTreeAut.iteratedWreathSet X S (m + 2) //
          TruncatedTreeAut.castSucc (m + 1) p.1 = q.1} ≃
        ∀ x : X, {r : TruncatedTreeAut.iteratedWreathSet X S (m + 1) //
          TruncatedTreeAut.castSucc m r.1 = q.1.restrictLetter x} :=
      { toFun := fun ⟨⟨p, hp⟩, hpq⟩ x ↦
          ⟨⟨p.restrictLetter x, (TruncatedTreeAut.mem_iteratedWreathSet_succ_iff.mp hp).2 x⟩, by
            rw [TruncatedTreeAut.castSucc_def,
              TruncatedTreeAut.castLE_restrictLetter (Nat.le_succ m),
              ← TruncatedTreeAut.castSucc_def, hpq]⟩
        invFun := fun f ↦ ⟨⟨TruncatedTreeAut.wreathMk q.1.firstLevelPerm (fun x ↦ (f x).1.1),
          TruncatedTreeAut.wreathMk_mem_iteratedWreathSet_iff.mpr
            ⟨(TruncatedTreeAut.mem_iteratedWreathSet_succ_iff.mp q.2).1, fun x ↦ (f x).1.2⟩⟩,
          TruncatedTreeAut.ext_succ
            (by change (TruncatedTreeAut.castLE _ _).firstLevelPerm = _; simp) fun x ↦ by
              rw [TruncatedTreeAut.castSucc_def,
                ← TruncatedTreeAut.castLE_restrictLetter (Nat.le_succ m),
                TruncatedTreeAut.restrictLetter_wreathMk, ← TruncatedTreeAut.castSucc_def]
              exact (f x).2⟩
        left_inv := fun ⟨⟨p, _⟩, hpq⟩ ↦ Subtype.ext <| Subtype.ext <| by
          have hfirst : q.1.firstLevelPerm = p.firstLevelPerm := by rw [← hpq]; rfl
          change TruncatedTreeAut.wreathMk q.1.firstLevelPerm p.restrictLetter = p
          rw [hfirst, TruncatedTreeAut.wreathMk_firstLevelPerm_restrictLetter]
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext <| Subtype.ext <| by simp }
    exact e1.trans ((Equiv.piCongrRight fun x ↦ ih ⟨q.1.restrictLetter x,
      (TruncatedTreeAut.mem_iteratedWreathSet_succ_iff.mp q.2).2 x⟩).trans
      ⟨fun f v ↦ f v.head v.tail, fun g x w ↦ g (x ::ᵥ w),
        fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp,
        fun _ ↦ funext fun v ↦ by obtain ⟨x, w, rfl⟩ := List.Vector.exists_eq_cons v; simp⟩)

/-- Over a finite alphabet $X$, `levelLeafFixingRatio (iteratedWreathSet X S)` is antitone
in the depth $n$. -/
theorem antitone_levelLeafFixingRatio_iteratedWreathSet [Finite X] (S : Set (Equiv.Perm X)) :
    Antitone (levelLeafFixingRatio (iteratedWreathSet X S)) :=
  antitone_nat_of_succ_le fun n ↦ by
    have hlevel : ∀ k : ℕ, levelLeafFixingRatio (iteratedWreathSet X S) k =
        (Nat.card {p : TruncatedTreeAut.iteratedWreathSet X S k // p.1.FixesLeaf} : ℝ) /
          (Nat.card (TruncatedTreeAut.iteratedWreathSet X S k) : ℝ) := fun k ↦ by
      rw [levelLeafFixingRatio_def, Nat.card_congr
        (⟨fun ⟨p, hp, hf⟩ ↦ ⟨⟨p, hp⟩, hf⟩, fun ⟨⟨p, hp⟩, hf⟩ ↦ ⟨p, hp, hf⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩ : {p : TruncatedTreeAut X k //
            p ∈ TreeAut.truncHom k '' iteratedWreathSet X S ∧ p.FixesLeaf} ≃
            {p : TruncatedTreeAut.iteratedWreathSet X S k // p.1.FixesLeaf})]; rfl
    rw [hlevel (n + 1), hlevel n]
    let φ : TruncatedTreeAut.iteratedWreathSet X S (n + 1) →
        TruncatedTreeAut.iteratedWreathSet X S n := fun p ↦ ⟨TruncatedTreeAut.castSucc n p.1, by
      obtain ⟨g, hg, hgp⟩ := p.2; exact ⟨g, hg, by rw [← hgp, TruncatedTreeAut.castSucc_truncHom]⟩⟩
    refine ratio_le_of_uniform_fibers φ (fun _ hp ↦ fixesLeaf_castLE (Nat.le_succ n) hp)
      (c := Nat.card (List.Vector X n → S)) fun q ↦ Nat.card_congr
        ((Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff).trans
          (iteratedWreathSetCastSuccFiberEquiv S n q))

/-- Over a finite alphabet $X$, `levelLeafFixingRatio (iteratedWreathSet X S)` converges to
`fixedPointProp (iteratedWreathSet X S)`. -/
theorem tendsto_levelLeafFixingRatio_iteratedWreathSet [Finite X] (S : Set (Equiv.Perm X)) :
    Filter.Tendsto (levelLeafFixingRatio (iteratedWreathSet X S)) Filter.atTop
      (𝓝 (fixedPointProp (iteratedWreathSet X S))) := by
  have htend := tendsto_atTop_ciInf (antitone_levelLeafFixingRatio_iteratedWreathSet S)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact levelLeafFixingRatio_nonneg _ n⟩
  rwa [← htend.liminf_eq] at htend

/-- `fixedPointProp (iteratedWreathSet X S)` equals the infimum of its finite-level ratios. -/
theorem fixedPointProp_iteratedWreathSet_eq_iInf [Finite X] (S : Set (Equiv.Perm X)) :
    fixedPointProp (iteratedWreathSet X S) =
      ⨅ n : ℕ, levelLeafFixingRatio (iteratedWreathSet X S) n :=
  (tendsto_atTop_ciInf (antitone_levelLeafFixingRatio_iteratedWreathSet S)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact levelLeafFixingRatio_nonneg _ n⟩).liminf_eq

/-- Topological closure preserves finite-level leaf-fixing ratios for any subset $S$. -/
@[simp]
theorem levelLeafFixingRatio_closure (S : Set (TreeAut X)) (n : ℕ) :
    levelLeafFixingRatio (closure S) n = levelLeafFixingRatio S n := by
  have himg : TreeAut.truncHom n '' closure S = TreeAut.truncHom n '' S := by
    refine Set.Subset.antisymm ?_ (Set.image_mono subset_closure)
    rintro _ ⟨g, hg, rfl⟩
    exact closure_minimal (Set.subset_preimage_image _ _)
      ((isClosed_discrete _).preimage (continuous_truncHom n)) hg
  rw [levelLeafFixingRatio_def, levelLeafFixingRatio_def, himg]

/-- Topological closure preserves `TreeAut.fixedPointProp` for any subset $S$. -/
@[simp]
theorem fixedPointProp_topologicalClosure (S : Set (TreeAut X)) :
    fixedPointProp (closure S) = fixedPointProp S := by
  have hfun : levelLeafFixingRatio (closure S) = levelLeafFixingRatio S :=
    funext (levelLeafFixingRatio_closure S)
  rw [fixedPointProp_def, fixedPointProp_def, hfun]

/-- Topological closure preserves `TreeAut.fixedPointProp` for any subgroup $G$. -/
theorem fixedPointProp_subgroup_topologicalClosure (G : Subgroup (TreeAut X)) :
    fixedPointProp (G.topologicalClosure : Set (TreeAut X)) =
      fixedPointProp (G : Set (TreeAut X)) := by
  rw [Subgroup.topologicalClosure_coe, fixedPointProp_topologicalClosure]

/-- Finite-index inequality: if $H \le G$ has finite index (`H.relIndex G ≠ 0`) over a finite
alphabet $X$, then `fixedPointProp H ≤ (H.relIndex G : ℝ) * fixedPointProp G`. -/
theorem fixedPointProp_le_relIndex_mul [Finite X] {H G : Subgroup (TreeAut X)}
    (hHG : H ≤ G) (hidx : H.relIndex G ≠ 0) :
    fixedPointProp (H : Set (TreeAut X)) ≤
      (H.relIndex G : ℝ) * fixedPointProp (G : Set (TreeAut X)) := by
  have hlevel : ∀ n : ℕ, levelLeafFixingRatio (H : Set (TreeAut X)) n ≤
      (H.relIndex G : ℝ) * levelLeafFixingRatio (G : Set (TreeAut X)) n := fun n ↦ by
    rw [levelLeafFixingRatio_subgroup_eq, levelLeafFixingRatio_subgroup_eq,
      TruncatedTreeAut.leafFixingRatio_def, TruncatedTreeAut.leafFixingRatio_def]
    let Hn := H.map (TreeAut.truncHom n); let Gn := G.map (TreeAut.truncHom n)
    have hle : Hn ≤ Gn := Subgroup.map_mono hHG
    have hind_le : Hn.relIndex Gn ≤ H.relIndex G := Nat.le_of_dvd (Nat.pos_of_ne_zero hidx) <| by
      rw [← Subgroup.relIndex_comap]
      exact Subgroup.relIndex_dvd_of_le_left _ (Subgroup.le_comap_map _ _)
    have hcard_mul : Nat.card Gn = Hn.relIndex Gn * Nat.card Hn := by
      have hsub : Nat.card (Hn.subgroupOf Gn) = Nat.card Hn := Nat.card_congr
        ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Subgroup.relIndex, ← hsub, Subgroup.index_mul_card]
    have hfix_le : Nat.card {p : Hn // p.1.FixesLeaf} ≤ Nat.card {p : Gn // p.1.FixesLeaf} :=
      Nat.card_le_card_of_injective (fun ⟨p, hp⟩ ↦ ⟨⟨p.1, hle p.2⟩, hp⟩) fun _ _ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun x : {p : Gn // p.1.FixesLeaf} ↦ x.1.1) h))
    rw [mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos), div_mul_eq_mul_div,
      div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos), hcard_mul, Nat.cast_mul]
    exact (by gcongr : (Nat.card {p : Hn // p.1.FixesLeaf} : ℝ) * (Hn.relIndex Gn * Nat.card Hn)
      ≤ (Nat.card {p : Gn // p.1.FixesLeaf} : ℝ) * (H.relIndex G * Nat.card Hn)).trans_eq
      (by ring)
  exact le_of_tendsto_of_tendsto (tendsto_levelLeafFixingRatio_subgroup H)
    ((tendsto_levelLeafFixingRatio_subgroup G).const_mul (H.relIndex G : ℝ))
    (Filter.Eventually.of_forall hlevel)

/-- If $H \le G$ has finite index (`H.relIndex G ≠ 0`) over a finite alphabet $X$ and
`fixedPointProp G = 0`, then `fixedPointProp H = 0`. -/
theorem fixedPointProp_eq_zero_of_le_of_relIndex_ne_zero [Finite X]
    {H G : Subgroup (TreeAut X)} (hHG : H ≤ G) (hidx : H.relIndex G ≠ 0)
    (hG : fixedPointProp (G : Set (TreeAut X)) = 0) :
    fixedPointProp (H : Set (TreeAut X)) = 0 := by
  have hle := fixedPointProp_le_relIndex_mul hHG hidx
  rw [hG, mul_zero] at hle; exact le_antisymm hle (fixedPointProp_nonneg _)

/-- Ray stabilizer $\mathrm{St}_{\mathrm{Aut}(X^*)}(x^\infty) = \bigcap_{n \in \mathbb{N}}
\mathrm{St}_{\mathrm{Aut}(X^*)}(x^n)$ of the constant infinite ray $x^\infty$. -/
def rayStabilizer (x : X) : Subgroup (TreeAut X) :=
  ⨅ n : ℕ, vertexStabilizer (⊤ : Subgroup (TreeAut X)) (List.replicate n x)

/-- Definitional unfolding of `TreeAut.rayStabilizer`. -/
theorem rayStabilizer_def (x : X) :
    rayStabilizer x = ⨅ n : ℕ, vertexStabilizer (⊤ : Subgroup (TreeAut X)) (List.replicate n x) :=
  rfl

/-- Membership characterization of `TreeAut.rayStabilizer x`. -/
@[simp, grind =]
theorem mem_rayStabilizer_iff {x : X} {g : TreeAut X} :
    g ∈ rayStabilizer x ↔ ∀ n : ℕ, g (List.replicate n x) = List.replicate n x := by
  simp [rayStabilizer]

/-- Every ray stabilizer `TreeAut.rayStabilizer x` is closed in the profinite topology. -/
theorem isClosed_rayStabilizer (x : X) :
    IsClosed (rayStabilizer x : Set (TreeAut X)) := by
  have hset : (rayStabilizer x : Set (TreeAut X)) =
      ⋂ n : ℕ, (TreeAut.levelHom n) ⁻¹' {σ : Equiv.Perm (List.Vector X n) |
        σ (List.Vector.replicate n x) = List.Vector.replicate n x} := by
    ext g; simp only [SetLike.mem_coe, mem_rayStabilizer_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq]
    exact forall_congr' fun n ↦
      ⟨fun h ↦ List.Vector.eq _ _ h, fun h ↦ congrArg List.Vector.toList h⟩
  rw [hset]; refine isClosed_iInter fun n ↦ ?_
  let _ : TopologicalSpace (Equiv.Perm (List.Vector X n)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (List.Vector X n)) := ⟨rfl⟩
  exact (isClosed_discrete _).preimage (continuous_levelHom n)

/-- Over a finite alphabet $X$, `rayStabilizer x` has `levelLeafFixingRatio = 1` at every depth. -/
theorem levelLeafFixingRatio_rayStabilizer [Finite X] (x : X) (n : ℕ) :
    levelLeafFixingRatio (rayStabilizer x : Set (TreeAut X)) n = 1 := by
  have hfix : ∀ p ∈ TreeAut.truncHom n '' (rayStabilizer x : Set (TreeAut X)), p.FixesLeaf := by
    rintro p ⟨g, hg, rfl⟩
    exact ⟨List.Vector.replicate n x, List.Vector.eq _ _ (mem_rayStabilizer_iff.mp hg n)⟩
  have : Nonempty (TreeAut.truncHom n '' (rayStabilizer x : Set (TreeAut X))) :=
    ⟨⟨1, 1, (rayStabilizer x).one_mem, map_one _⟩⟩
  rw [levelLeafFixingRatio_def, Nat.card_congr
    (⟨fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp, hfix p hp⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : {p : TruncatedTreeAut X n //
        p ∈ TreeAut.truncHom n '' (rayStabilizer x : Set (TreeAut X)) ∧ p.FixesLeaf} ≃
        ↥(TreeAut.truncHom n '' (rayStabilizer x : Set (TreeAut X)))),
    div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos))]

/-- Over a finite alphabet $X$, `fixedPointProp (rayStabilizer x : Set (TreeAut X)) = 1`. -/
@[simp]
theorem fixedPointProp_rayStabilizer [Finite X] (x : X) :
    fixedPointProp (rayStabilizer x : Set (TreeAut X)) = 1 := by
  have hfun : levelLeafFixingRatio (rayStabilizer x : Set (TreeAut X)) = fun _ ↦ 1 :=
    funext (levelLeafFixingRatio_rayStabilizer x)
  rw [fixedPointProp_def, hfun, Filter.liminf_const]

/-- Upper semicontinuity of `fixedPointProp` along any monotone chain of subgroups:
$\limsup_{n \to \infty} \mathrm{FPP}(G_n) \le \mathrm{FPP}(\bigvee_n G_n)$. -/
theorem limsup_fixedPointProp_le_iSup [Finite X] {G : ℕ → Subgroup (TreeAut X)}
    (hmono : Monotone G) :
    Filter.limsup (fun n ↦ fixedPointProp (G n : Set (TreeAut X))) Filter.atTop ≤
      fixedPointProp ((⨆ n, G n : Subgroup (TreeAut X)) : Set (TreeAut X)) := by
  let K : Subgroup (TreeAut X) := ⨆ n, G n
  have hK_union : (K : Set (TreeAut X)) = ⋃ n : ℕ, (G n : Set (TreeAut X)) :=
    Subgroup.coe_iSup_of_directed hmono.directed_le
  have hbd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ fixedPointProp (G n : Set (TreeAut X))) :=
    ⟨0, Filter.Eventually.of_forall (p := fun n : ℕ ↦ fixedPointProp (G n : Set (TreeAut X)) ≥ 0)
      fun n ↦ fixedPointProp_nonneg (G n : Set (TreeAut X))⟩
  have hlevel : ∀ k : ℕ,
      Filter.limsup (fun n ↦ fixedPointProp (G n : Set (TreeAut X))) Filter.atTop ≤
        levelLeafFixingRatio (K : Set (TreeAut X)) k := fun k ↦ by
    classical
    have : Fintype (TruncatedTreeAut X k) := Fintype.ofFinite _
    have hex : ∀ p : K.map (TreeAut.truncHom k), ∃ n : ℕ, ∃ g ∈ G n, TreeAut.truncHom k g = p.1 :=
      fun ⟨_, g, hgK, hgp⟩ ↦ by
        change g ∈ (K : Set (TreeAut X)) at hgK; rw [hK_union, Set.mem_iUnion] at hgK
        obtain ⟨n, hgn⟩ := hgK; exact ⟨n, g, hgn, hgp⟩
    choose idx hidx using hex
    refine Filter.limsup_le_of_le hbd.isCoboundedUnder_le (Filter.eventually_atTop.mpr
      ⟨(Finset.univ : Finset (K.map (TreeAut.truncHom k))).sup idx, fun n hn ↦ ?_⟩)
    have hmap_eq : (G n).map (TreeAut.truncHom k) = K.map (TreeAut.truncHom k) := by
      refine le_antisymm (Subgroup.map_mono (le_iSup G n)) fun p hp ↦ ?_
      obtain ⟨g, hg, hgp⟩ := hidx ⟨p, hp⟩
      exact ⟨g, hmono ((Finset.le_sup (Finset.mem_univ ⟨p, hp⟩)).trans hn) hg, hgp⟩
    have hle : fixedPointProp (G n : Set (TreeAut X)) ≤
        levelLeafFixingRatio (G n : Set (TreeAut X)) k := by
      rw [fixedPointProp_subgroup_eq_iInf]
      exact ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact levelLeafFixingRatio_nonneg _ m⟩ k
    exact hle.trans_eq (by
      rw [levelLeafFixingRatio_subgroup_eq, levelLeafFixingRatio_subgroup_eq, hmap_eq])
  exact ge_of_tendsto (tendsto_levelLeafFixingRatio_subgroup K) (Filter.Eventually.of_forall hlevel)

/-- If $G_n \le \mathrm{Aut}(X^*)$ is a monotone chain of closed subgroups whose join
$K = \bigvee_n G_n$ is also closed, then by Baire category $G_n$ stabilizes to $K$ and hence
$\lim_{n \to \infty} \mathrm{FPP}(G_n) = \mathrm{FPP}(K)$. -/
theorem tendsto_fixedPointProp_of_isClosed [Finite X] {G : ℕ → Subgroup (TreeAut X)}
    (hmono : Monotone G) (hG : ∀ n : ℕ, IsClosed (G n : Set (TreeAut X)))
    (hsup : IsClosed ((⨆ n, G n : Subgroup (TreeAut X)) : Set (TreeAut X))) :
    Filter.Tendsto (fun n ↦ fixedPointProp (G n : Set (TreeAut X))) Filter.atTop
      (𝓝 (fixedPointProp ((⨆ n, G n : Subgroup (TreeAut X)) : Set (TreeAut X)))) := by
  let K : Subgroup (TreeAut X) := ⨆ n, G n
  have hK_union : (K : Set (TreeAut X)) = ⋃ n : ℕ, (G n : Set (TreeAut X)) :=
    Subgroup.coe_iSup_of_directed hmono.directed_le
  have : CompactSpace K := isCompact_iff_compactSpace.mp (IsClosed.isCompact hsup)
  have : BaireSpace K := BaireSpace.of_t2Space_locallyCompactSpace
  have hScov : ⋃ n : ℕ, (Subtype.val ⁻¹' (G n : Set (TreeAut X)) : Set K) = Set.univ := by
    ext ⟨g, hg⟩; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    change g ∈ (K : Set (TreeAut X)) at hg; rwa [hK_union, Set.mem_iUnion] at hg
  obtain ⟨N, k₀, hk₀⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n ↦ (hG n).preimage continuous_subtype_val) hScov
  let HN : Subgroup K := (G N).subgroupOf K
  have hHN_open : IsOpen (HN : Set K) := isOpen_iff_mem_nhds.mpr fun x hx ↦
    Filter.mem_of_superset ((isOpen_interior.preimage
      (continuous_const_mul (k₀ * x⁻¹))).mem_nhds (by simpa using hk₀)) fun y hy ↦ by
        rw [show y = x * k₀⁻¹ * ((k₀ * x⁻¹) * y) by group]
        exact HN.mul_mem (HN.mul_mem hx (HN.inv_mem (interior_subset hk₀))) (interior_subset hy)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun k : K ↦ (fun y : K ↦ k * y) '' (HN : Set K))
    (fun k ↦ (Homeomorph.mulLeft k).isOpen_image.mpr hHN_open)
    fun k _ ↦ Set.mem_iUnion.mpr ⟨k, 1, HN.one_mem, mul_one k⟩
  have hex : ∀ k : K, ∃ n : ℕ, k.1 ∈ G n := fun k ↦ by
    have hkK : k.1 ∈ (K : Set (TreeAut X)) := k.2; rwa [hK_union, Set.mem_iUnion] at hkK
  choose idx hidx using hex
  let M : ℕ := max N (s.sup idx)
  have hstab : ∀ n ≥ M, G n = K := fun n hn ↦ le_antisymm (le_iSup G n) fun g hg ↦ by
    obtain ⟨k₀, hk₀s, h, hh, hkh⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ ⟨g, hg⟩))
    have hg_eq : g = k₀.1 * h.1 := congrArg Subtype.val hkh.symm
    exact hg_eq ▸ (G n).mul_mem
      (hmono ((Finset.le_sup hk₀s).trans ((le_max_right _ _).trans hn)) (hidx k₀))
      (hmono ((le_max_left _ _).trans hn) hh)
  exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ by
    change fixedPointProp (K : Set (TreeAut X)) = fixedPointProp (G n : Set (TreeAut X))
    rw [hstab n hn]⟩)

end FixedPointProp

/-! ### 2. Positive and Negative `[Nontrivial]` `Fin 2` Witnesses -/

section Witnesses

/-- Binary positive witness: `fixedPointProp ((⊥ : Subgroup (TreeAut (Fin 2))) : Set _) = 1`. -/
theorem Fin2.fixedPointProp_bot :
    fixedPointProp ((⊥ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2))) = 1 := by
  have hfun : levelLeafFixingRatio ((⊥ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2))) =
      fun _ ↦ 1 := funext fun n ↦ by
    have himg : TreeAut.truncHom n '' ((⊥ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2))) =
        {(1 : TruncatedTreeAut (Fin 2) n)} := by ext p; simp
    have : Unique {p : TruncatedTreeAut (Fin 2) n //
          p ∈ TreeAut.truncHom n '' ((⊥ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2))) ∧
            p.FixesLeaf} :=
      ⟨⟨1, by simp, TruncatedTreeAut.fixesLeaf_one⟩,
        fun ⟨p, hp, _⟩ ↦ Subtype.ext (by simpa [himg] using hp)⟩
    rw [levelLeafFixingRatio_def, Nat.card_unique, himg]; simp
  rw [fixedPointProp_def, hfun, Filter.liminf_const]

/-- Binary positive witness: `fixedPointProp (rayStabilizer (0 : Fin 2) : Set _) = 1`. -/
theorem Fin2.fixedPointProp_rayStabilizer :
    fixedPointProp (rayStabilizer (0 : Fin 2) : Set (TreeAut (Fin 2))) = 1 :=
  TreeAut.fixedPointProp_rayStabilizer (0 : Fin 2)

/-- Binary negative witness: the cyclic subgroup generated by `Fin2.odometer` has
`fixedPointProp = 0`. -/
theorem Fin2.fixedPointProp_zpowers_odometer :
    fixedPointProp ((Subgroup.zpowers Fin2.odometer : Subgroup (TreeAut (Fin 2))) :
      Set (TreeAut (Fin 2))) = 0 := by
  let G := Subgroup.zpowers Fin2.odometer
  have hle : ∀ n : ℕ, levelLeafFixingRatio (G : Set (TreeAut (Fin 2))) n ≤ (1 : ℝ) / (2 ^ n : ℝ) :=
    fun n ↦ by
      rw [levelLeafFixingRatio_subgroup_eq, TruncatedTreeAut.leafFixingRatio_def]
      let Hn := G.map (TreeAut.truncHom n)
      have huniq : Unique {p : Hn // p.1.FixesLeaf} := by
        refine ⟨⟨1, TruncatedTreeAut.fixesLeaf_one⟩, fun ⟨p, hp⟩ ↦ Subtype.ext <| ?_⟩
        obtain ⟨g, ⟨k, rfl⟩, hgp⟩ := p.2
        obtain ⟨v, hv⟩ := (TruncatedTreeAut.fixesLeaf_iff).mp hp
        refine Subtype.ext (hgp ▸ TruncatedTreeAut.bottomHom_injective (Equiv.ext fun w ↦ ?_))
        obtain ⟨⟨_, m, rfl⟩, hvw⟩ := (Fin2.isSphericallyTransitive_odometer n).exists_smul_eq v w
        have hcomm : Fin2.odometer ^ k * Fin2.odometer ^ m =
            Fin2.odometer ^ m * Fin2.odometer ^ k := by rw [← zpow_add, ← zpow_add, add_comm]
        have hv' : (TreeAut.levelHom n (Fin2.odometer ^ k)) v = v := by
          simpa [TruncatedTreeAut.bottomHom_truncHom, ← hgp] using hv
        have hw' : (TreeAut.levelHom n (Fin2.odometer ^ m)) v = w := hvw
        rw [← hw', TruncatedTreeAut.bottomHom_truncHom, ← Equiv.Perm.mul_apply, ← map_mul, hcomm,
          map_mul, Equiv.Perm.mul_apply, hv', hw']; rfl
      have hcard_ge : 2 ^ n ≤ Nat.card Hn := by
        have := Fintype.ofFinite Hn
        have hsurj : Function.Surjective
            (fun p : Hn ↦ TruncatedTreeAut.bottomHom p.1 (List.Vector.replicate n 0)) := fun w ↦ by
          obtain ⟨⟨_, m, rfl⟩, hm⟩ := (Fin2.isSphericallyTransitive_odometer n).exists_smul_eq
            (List.Vector.replicate n 0) w
          exact ⟨⟨TreeAut.truncHom n (Fin2.odometer ^ m), ⟨_, ⟨m, rfl⟩, rfl⟩⟩, hm⟩
        simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective _ hsurj
      rw [Nat.card_unique, Nat.cast_one]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hcard_ge)
  exact le_antisymm (le_of_tendsto_of_tendsto (tendsto_levelLeafFixingRatio_subgroup G) (by
    simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)) (Filter.Eventually.of_forall hle)) (fixedPointProp_nonneg _)

/-- Binary negative witness: `fixedPointProp ((⊤ : Subgroup (TreeAut (Fin 2))) : Set _) = 0`. -/
theorem Fin2.fixedPointProp_top :
    fixedPointProp ((⊤ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2))) = 0 := by
  let p := levelLeafFixingRatio ((⊤ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2)))
  have hrec : ∀ n : ℕ, 1 - p (n + 1) = 1 / 2 + (1 - p n) ^ 2 / 2 := fun n ↦ by
    have himg : ∀ k : ℕ, TreeAut.truncHom k ''
        ((⊤ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2))) = Set.univ := fun k ↦
      Set.eq_univ_iff_forall.mpr fun q ↦ by
        obtain ⟨g, rfl⟩ := TreeAut.truncHom_surjective k q; exact ⟨g, Subgroup.mem_top _, rfl⟩
    have hcompl_eq : ∀ k : ℕ, 1 - p k =
        (Nat.card {q : TruncatedTreeAut (Fin 2) k // ¬ q.FixesLeaf} : ℝ) /
          (Nat.card (TruncatedTreeAut (Fin 2) k) : ℝ) := fun k ↦ by
      classical
      have := Fintype.ofFinite (TruncatedTreeAut (Fin 2) k)
      have hsumR : (Nat.card {q : TruncatedTreeAut (Fin 2) k // q.FixesLeaf} : ℝ) +
          (Nat.card {q : TruncatedTreeAut (Fin 2) k // ¬ q.FixesLeaf} : ℝ) =
          (Nat.card (TruncatedTreeAut (Fin 2) k) : ℝ) := by
        exact_mod_cast (by
          simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
          exact Finset.card_filter_add_card_filter_not _)
      have hpos : (Nat.card (TruncatedTreeAut (Fin 2) k) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
      have hpk : p k = (Nat.card {q : TruncatedTreeAut (Fin 2) k // q.FixesLeaf} : ℝ) /
          (Nat.card (TruncatedTreeAut (Fin 2) k) : ℝ) := by
        rw [show p k = levelLeafFixingRatio _ k from rfl, levelLeafFixingRatio_def,
          Nat.card_congr (⟨fun ⟨q, _, h⟩ ↦ ⟨q, h⟩, fun ⟨q, h⟩ ↦ ⟨q, himg k ▸ Set.mem_univ q, h⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩ : {q : TruncatedTreeAut (Fin 2) k //
              q ∈ TreeAut.truncHom k ''
                ((⊤ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2))) ∧ q.FixesLeaf} ≃
              {q : TruncatedTreeAut (Fin 2) k // q.FixesLeaf}),
          himg k, Nat.card_coe_set_eq, Set.ncard_univ]
      rw [hpk]; field_simp; linarith
    have hperm_fin2 : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    have hnotfix_equiv : {q : TruncatedTreeAut (Fin 2) (n + 1) // ¬ q.FixesLeaf} ≃
        (Fin 2 → TruncatedTreeAut (Fin 2) n) ⊕
          (Fin 2 → {r : TruncatedTreeAut (Fin 2) n // ¬ r.FixesLeaf}) :=
      { toFun := fun ⟨q, hq⟩ ↦ if h1 : q.firstLevelPerm = 1 then Sum.inr fun x ↦
            ⟨q.restrictLetter x, fun hrx ↦
              hq ((TruncatedTreeAut.fixesLeaf_succ_iff q).mpr ⟨x, by simp [h1], hrx⟩)⟩
          else Sum.inl q.restrictLetter
        invFun := Sum.elim
          (fun f ↦ ⟨TruncatedTreeAut.wreathMk (Equiv.swap 0 1) f, fun hfix ↦ by
            obtain ⟨x, hx, _⟩ := (TruncatedTreeAut.fixesLeaf_succ_iff _).mp hfix
            rw [TruncatedTreeAut.firstLevelPerm_wreathMk] at hx; fin_cases x <;> simp at hx⟩)
          (fun f ↦ ⟨TruncatedTreeAut.wreathMk 1 (fun x ↦ (f x).1), fun hfix ↦ by
            obtain ⟨x, _, hrx⟩ := (TruncatedTreeAut.fixesLeaf_succ_iff _).mp hfix
            rw [TruncatedTreeAut.restrictLetter_wreathMk] at hrx; exact (f x).2 hrx⟩)
        left_inv := fun ⟨q, _⟩ ↦ Subtype.ext <| by
          by_cases h1 : q.firstLevelPerm = 1
          · simp only [h1, ↓reduceDIte, Sum.elim_inr]
            conv_rhs => rw [← TruncatedTreeAut.wreathMk_firstLevelPerm_restrictLetter q, h1]
          · simp only [h1, ↓reduceDIte, Sum.elim_inl]
            rw [← (hperm_fin2 q.firstLevelPerm).resolve_left h1,
              TruncatedTreeAut.wreathMk_firstLevelPerm_restrictLetter]
        right_inv := by
          rintro (f | f)
          · simp only [Fin.isValue, Sum.elim_inl, TruncatedTreeAut.firstLevelPerm_wreathMk,
              Equiv.swap_eq_one_iff, zero_ne_one, ↓reduceDIte, Sum.inl.injEq]; funext x; simp
          · simp }
    have ha_pos : (Nat.card (TruncatedTreeAut (Fin 2) n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
    rw [hcompl_eq (n + 1), hcompl_eq n, Nat.card_congr hnotfix_equiv, Nat.card_sum, Nat.card_fun,
      Nat.card_fun, TruncatedTreeAut.card_succ, Nat.card_eq_fintype_card (α := Fin 2),
      Fintype.card_fin]
    norm_num [Nat.factorial]; field_simp
  have htend := tendsto_levelLeafFixingRatio_subgroup (⊤ : Subgroup (TreeAut (Fin 2)))
  let L := fixedPointProp ((⊤ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2)))
  have hL_eq : 1 - L = 1 / 2 + (1 - L) ^ 2 / 2 := tendsto_nhds_unique
    ((tendsto_const_nhds.sub htend).comp (Filter.tendsto_add_atTop_nat 1))
    ((tendsto_const_nhds.add (((tendsto_const_nhds.sub htend).pow 2).div_const 2)).congr
      fun n ↦ (hrec n).symm)
  exact sq_eq_zero_iff.mp (by linarith : L ^ 2 = 0)

/-- Sharpness witness: `rayStabilizer (0 : Fin 2)` has infinite index (`relIndex = 0`) in `⊤`. -/
theorem Fin2.rayStabilizer_relIndex_top_eq_zero :
    (rayStabilizer (0 : Fin 2)).relIndex (⊤ : Subgroup (TreeAut (Fin 2))) = 0 := by
  by_contra hne
  have h0 := fixedPointProp_eq_zero_of_le_of_relIndex_ne_zero le_top hne Fin2.fixedPointProp_top
  rw [Fin2.fixedPointProp_rayStabilizer] at h0; norm_num at h0

/-- Sharpness witness: dropping the finite-index hypothesis `H.relIndex G ≠ 0` breaks
`fixedPointProp H ≤ C * fixedPointProp G` for every constant `C : ℝ`, as witnessed by
`rayStabilizer (0 : Fin 2) ≤ ⊤`. -/
theorem Fin2.not_fixedPointProp_le_of_not_finiteIndex (C : ℝ) :
    ¬ fixedPointProp (rayStabilizer (0 : Fin 2) : Set (TreeAut (Fin 2))) ≤
      C * fixedPointProp ((⊤ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2))) := by
  rw [Fin2.fixedPointProp_rayStabilizer, Fin2.fixedPointProp_top, mul_zero]; norm_num

/-- Non-tautology witness on `Fin 2`: `fixedPointProp ⊥ ≠ fixedPointProp ⊤`. -/
theorem Fin2.fixedPointProp_bot_ne_top :
    fixedPointProp ((⊥ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2))) ≠
      fixedPointProp ((⊤ : Subgroup (TreeAut (Fin 2))) : Set (TreeAut (Fin 2))) := by
  rw [Fin2.fixedPointProp_bot, Fin2.fixedPointProp_top]; norm_num

end Witnesses

end TreeAut
