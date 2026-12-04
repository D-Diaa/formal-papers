module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.MinorResolvent

/-!
# Monomial Resolvent Expansion of Row-Fluctuation Projections

This module proves the combinatorial Schur-expansion representation for iterated row-fluctuation
projections `fluctProjSet ν A (fun w ↦ (bggMinRes (symMatrixOfUpper w) z ∅ i i)⁻¹)`
for `i ∉ A`:
it expresses the projection via a polynomial-growth sum of at most `(4 |A| + 1)^|A|` monomials
in off-diagonal and inverse-diagonal minor resolvents, yielding both a sharp good-event bound
`(4 |A| + 1)^|A| (2 Φ)^{|A| + 1} (2 / c_m)^{2 |A| + 1}` and a global coarse polynomial envelope.
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex

namespace ProbabilityTheory

@[expose] public section

/-! ### 1. Monomial expansion of `fluctProjSet ν A ((G_{ii})⁻¹)` -/

section MonomialExpansion

private inductive ResFactor (N : ℕ) where
  | off (S : Finset (Fin N)) (a b : Fin N)
  | invD (S : Finset (Fin N)) (a : Fin N)

private noncomputable def ResFactor.eval {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (z : ℂ) : ResFactor N → ℂ
  | .off S a b => bggMinRes (symMatrixOfUpper x) z S a b
  | .invD S a => (bggMinRes (symMatrixOfUpper x) z S a a)⁻¹

private def ResFactor.isOff {N : ℕ} : ResFactor N → Bool
  | .off _ _ _ => true
  | .invD _ _ => false

private def ResFactor.insertRow {N : ℕ} (c : Fin N) : ResFactor N → ResFactor N
  | .off S a b => .off (insert c S) a b
  | .invD S a => .invD (insert c S) a

private def ResFactor.Valid {N : ℕ} (M : ℕ) (U : Finset (Fin N)) : ResFactor N → Prop
  | .off S a b => a ≠ b ∧ a ∉ S ∧ b ∉ S ∧ S.card ≤ M ∧ a ∈ U ∧ b ∈ U
  | .invD S a => a ∉ S ∧ S.card ≤ M ∧ a ∈ U

private lemma ResFactor.valid_mono {N : ℕ} {M₁ M₂ : ℕ} {U₁ U₂ : Finset (Fin N)}
    (hM : M₁ ≤ M₂) (hU : U₁ ⊆ U₂) {f : ResFactor N} (hf : f.Valid M₁ U₁) :
    f.Valid M₂ U₂ := by
  cases f with
  | off S a b =>
      obtain ⟨hab, ha, hb, hS, haU, hbU⟩ := hf
      exact ⟨hab, ha, hb, hS.trans hM, hU haU, hU hbU⟩
  | invD S a =>
      obtain ⟨ha, hS, haU⟩ := hf
      exact ⟨ha, hS.trans hM, hU haU⟩

private lemma ResFactor.valid_insertRow {N : ℕ} {M : ℕ} {U : Finset (Fin N)} {c : Fin N}
    (hc : c ∉ U) {f : ResFactor N} (hf : f.Valid M U) :
    (f.insertRow c).Valid (M + 1) (insert c U) := by
  cases f with
  | off S a b =>
      obtain ⟨hab, ha, hb, hS, haU, hbU⟩ := hf
      have hac : a ≠ c := fun h ↦ hc (h ▸ haU)
      have hbc : b ≠ c := fun h ↦ hc (h ▸ hbU)
      have hcard : (insert c S).card ≤ M + 1 := (Finset.card_insert_le c S).trans (by omega)
      exact ⟨hab, by simp [hac, ha], by simp [hbc, hb], hcard,
        Finset.mem_insert_of_mem haU, Finset.mem_insert_of_mem hbU⟩
  | invD S a =>
      obtain ⟨ha, hS, haU⟩ := hf
      have hac : a ≠ c := fun h ↦ hc (h ▸ haU)
      have hcard : (insert c S).card ≤ M + 1 := (Finset.card_insert_le c S).trans (by omega)
      exact ⟨by simp [hac, ha], hcard, Finset.mem_insert_of_mem haU⟩

private lemma ResFactor.isOff_insertRow {N : ℕ} (c : Fin N) (f : ResFactor N) :
    (f.insertRow c).isOff = f.isOff := by
  cases f <;> rfl

private lemma ResFactor.hasPolyGrowth {N : ℕ} {z : ℂ} (hz : 0 < z.im) {M : ℕ}
    {U : Finset (Fin N)} {f : ResFactor N} (hf : f.Valid M U) :
    BggPolyGrowth (fun x ↦ f.eval x z) := by
  cases f with
  | off S a b => exact hasPolyGrowth_minorRes hz S a b
  | invD S a => exact hasPolyGrowth_inv_minorRes hz S hf.1

private lemma ResFactor.insertRow_indep {N : ℕ} (z : ℂ) (c : Fin N) (f : ResFactor N)
    {x₁ x₂ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ}
    (h : ∀ e, e ∉ rowTouchSet ({c} : Finset (Fin N)) → x₁ e = x₂ e) :
    (f.insertRow c).eval x₁ z = (f.insertRow c).eval x₂ z := by
  cases f with
  | off S a b =>
      refine minorRes_symMatrixOfUpper_indep z (insert c S) a b fun e he ↦ h e fun hc ↦ he ?_
      rw [mem_rowTouchSet] at hc ⊢
      rcases hc with h1 | h2
      · left; exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h1))
      · right; exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h2))
  | invD S a =>
      dsimp only [ResFactor.insertRow, ResFactor.eval]
      congr 1
      refine minorRes_symMatrixOfUpper_indep z (insert c S) a a fun e he ↦ h e fun hc ↦ he ?_
      rw [mem_rowTouchSet] at hc ⊢
      rcases hc with h1 | h2
      · left; exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h1))
      · right; exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h2))

private structure ResTerm (N : ℕ) where
  neg : Bool
  factors : List (ResFactor N)

private noncomputable def ResTerm.eval {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (z : ℂ) (t : ResTerm N) : ℂ :=
  (if t.neg then (-1 : ℂ) else 1) * (t.factors.map (ResFactor.eval x z)).prod

private def ResTerm.offCount {N : ℕ} (t : ResTerm N) : ℕ :=
  t.factors.countP ResFactor.isOff

private def ResTerm.invDCount {N : ℕ} (t : ResTerm N) : ℕ :=
  t.factors.countP (fun f ↦ !f.isOff)

private lemma ResTerm.offCount_add_invDCount {N : ℕ} (t : ResTerm N) :
    t.offCount + t.invDCount = t.factors.length := by
  dsimp only [ResTerm.offCount, ResTerm.invDCount]
  induction t.factors with
  | nil => simp
  | cons f fs ih =>
      simp only [List.countP_cons, List.length_cons]
      cases f.isOff <;> simp <;> omega

private def stepFactor {N : ℕ} (c : Fin N) : ResFactor N → Option (Bool × List (ResFactor N))
  | .off S a b =>
      if c ∈ S then none else some (false, [.off S a c, .off S c b, .invD S c])
  | .invD S a =>
      if c ∈ S then none
      else some (true, [.off S a c, .off S c a, .invD S c, .invD S a, .invD (insert c S) a])

private def stepList {N : ℕ} (c : Fin N) (neg : Bool) : List (ResFactor N) → List (ResTerm N)
  | [] => []
  | f :: fs =>
      let headTerms : List (ResTerm N) :=
        match stepFactor c f with
        | none => []
        | some (dneg, dfs) => [⟨xor neg dneg, dfs ++ fs⟩]
      let tailTerms : List (ResTerm N) :=
        (stepList c neg fs).map fun t ↦ ⟨t.neg, f.insertRow c :: t.factors⟩
      headTerms ++ tailTerms

private lemma stepList_length_le {N : ℕ} (c : Fin N) (neg : Bool) (fs : List (ResFactor N)) :
    (stepList c neg fs).length ≤ fs.length := by
  induction fs with
  | nil => simp [stepList]
  | cons f fs ih =>
      simp only [stepList, List.length_append, List.length_map, List.length_cons]
      cases stepFactor c f <;> simp <;> omega

private lemma sign_xor (b₁ b₂ : Bool) :
    (if xor b₁ b₂ then (-1 : ℂ) else 1) =
      (if b₁ then (-1 : ℂ) else 1) * (if b₂ then (-1 : ℂ) else 1) := by
  cases b₁ <;> cases b₂ <;> simp

private lemma stepFactor_eval {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)
    {z : ℂ} (hz : 0 < z.im) {M : ℕ} {U : Finset (Fin N)} {c : Fin N} (hc : c ∉ U)
    {f : ResFactor N} (hf : f.Valid M U) :
    f.eval x z - (f.insertRow c).eval x z =
      match stepFactor c f with
      | none => 0
      | some (dneg, dfs) =>
          (if dneg then (-1 : ℂ) else 1) * (dfs.map (ResFactor.eval x z)).prod := by
  cases f with
  | off S a b =>
      obtain ⟨hab, ha, hb, hS, haU, hbU⟩ := hf
      by_cases hcS : c ∈ S
      · simp only [stepFactor, hcS, ↓reduceIte, ResFactor.insertRow, Finset.insert_eq_of_mem hcS,
          sub_self]
      · simp only [stepFactor, hcS, ↓reduceIte, ResFactor.insertRow, ResFactor.eval,
          List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
          Bool.false_eq_true]
        have hac : a ≠ c := fun h ↦ hc (h ▸ haU)
        have hbc : b ≠ c := fun h ↦ hc (h ▸ hbU)
        have ha' : a ∉ insert c S := by simp [hac, ha]
        have hb' : b ∉ insert c S := by simp [hbc, hb]
        rw [minorRes_sub_insert (isHermitian_symMatrixOfUpper x) hz S hcS ha' hb']
        ring
  | invD S a =>
      obtain ⟨ha, hS, haU⟩ := hf
      by_cases hcS : c ∈ S
      · simp only [stepFactor, hcS, ↓reduceIte, ResFactor.insertRow, Finset.insert_eq_of_mem hcS,
          sub_self]
      · simp only [stepFactor, hcS, ↓reduceIte, ResFactor.insertRow, ResFactor.eval,
          List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have hac : a ≠ c := fun h ↦ hc (h ▸ haU)
        have ha' : a ∉ insert c S := by simp [hac, ha]
        rw [inv_minorRes_sub_insert (isHermitian_symMatrixOfUpper x) hz S hcS ha']
        ring

private lemma stepList_eval {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)
    {z : ℂ} (hz : 0 < z.im) {M : ℕ} {U : Finset (Fin N)} {c : Fin N} (hc : c ∉ U)
    (neg : Bool) (fs : List (ResFactor N)) (hfs : ∀ f ∈ fs, f.Valid M U) :
    (ResTerm.mk neg fs).eval x z -
        (ResTerm.mk neg (fs.map (ResFactor.insertRow c))).eval x z =
      ((stepList c neg fs).map (ResTerm.eval x z)).sum := by
  induction fs with
  | nil => simp [stepList, ResTerm.eval]
  | cons f fs ih =>
      have hf : f.Valid M U := hfs f (List.mem_cons_self ..)
      have hfs' : ∀ g ∈ fs, g.Valid M U := fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)
      have htail := ih hfs'
      have hhead := stepFactor_eval x hz hc hf
      simp only [stepList, List.map_append, List.sum_append]
      have hhead_term :
          ((match stepFactor c f with
            | none => []
            | some (dneg, dfs) => [⟨xor neg dneg, dfs ++ fs⟩] : List (ResTerm N)).map
              (ResTerm.eval x z)).sum =
            (if neg then (-1 : ℂ) else 1) *
              ((f.eval x z - (f.insertRow c).eval x z) * (fs.map (ResFactor.eval x z)).prod) := by
        rw [hhead]
        cases hsf : stepFactor c f with
        | none => simp
        | some p =>
            rcases p with ⟨dneg, dfs⟩
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              ResTerm.eval, List.map_append, List.prod_append, sign_xor]
            ring
      have htail_term :
          (((stepList c neg fs).map fun t ↦ ⟨t.neg, f.insertRow c :: t.factors⟩).map
              (ResTerm.eval x z)).sum =
            (f.insertRow c).eval x z * ((stepList c neg fs).map (ResTerm.eval x z)).sum := by
        clear htail hhead hhead_term
        induction stepList c neg fs with
        | nil => simp
        | cons t ts iht =>
            simp only [List.map_cons, List.sum_cons, ResTerm.eval, List.prod_cons] at iht ⊢
            rw [iht]; ring
      rw [hhead_term, htail_term, ← htail]
      simp only [ResTerm.eval, List.map_cons, List.prod_cons]
      ring

private lemma stepList_invariants {N M : ℕ} {U : Finset (Fin N)} {c : Fin N} (hc : c ∉ U)
    (neg : Bool) (fs : List (ResFactor N)) (hfs : ∀ f ∈ fs, f.Valid M U)
    {t : ResTerm N} (ht : t ∈ stepList c neg fs) :
    (∀ g ∈ t.factors, g.Valid (M + 1) (insert c U)) ∧
      fs.countP ResFactor.isOff + 1 ≤ t.offCount ∧
      t.offCount ≤ fs.countP ResFactor.isOff + 2 ∧
      t.invDCount ≤ fs.countP (fun f ↦ !f.isOff) + 2 := by
  induction fs generalizing t with
  | nil => simp [stepList] at ht
  | cons f fs ih =>
      have hf : f.Valid M U := hfs f (List.mem_cons_self ..)
      have hfs' : ∀ g ∈ fs, g.Valid M U := fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)
      simp only [stepList, List.mem_append] at ht
      rcases ht with ht_head | ht_tail
      · cases f with
        | off S a b =>
            obtain ⟨hab, ha, hb, hS, haU, hbU⟩ := hf
            by_cases hcS : c ∈ S
            · simp [stepFactor, hcS] at ht_head
            · simp only [stepFactor, hcS, ↓reduceIte, List.mem_singleton] at ht_head
              rcases ht_head with rfl
              have hac : a ≠ c := fun h ↦ hc (h ▸ haU)
              have hbc : b ≠ c := fun h ↦ hc (h ▸ hbU)
              have hS1 : S.card ≤ M + 1 := by omega
              refine ⟨fun g hg ↦ ?_, ?_, ?_, ?_⟩
              · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with (rfl | rfl | rfl) | hgfs
                · exact ⟨hac, ha, hcS, hS1, Finset.mem_insert_of_mem haU,
                    Finset.mem_insert_self c U⟩
                · exact ⟨hbc.symm, hcS, hb, hS1, Finset.mem_insert_self c U,
                    Finset.mem_insert_of_mem hbU⟩
                · exact ⟨hcS, hS1, Finset.mem_insert_self c U⟩
                · exact ResFactor.valid_mono (Nat.le_succ M) (Finset.subset_insert c U)
                    (hfs' g hgfs)
              · simp [ResTerm.offCount, List.countP_cons, ResFactor.isOff]
              · simp [ResTerm.offCount, List.countP_cons, ResFactor.isOff]
              · simp [ResTerm.invDCount, ResFactor.isOff]
        | invD S a =>
            obtain ⟨ha, hS, haU⟩ := hf
            by_cases hcS : c ∈ S
            · simp [stepFactor, hcS] at ht_head
            · simp only [stepFactor, hcS, ↓reduceIte, List.mem_singleton] at ht_head
              rcases ht_head with rfl
              have hac : a ≠ c := fun h ↦ hc (h ▸ haU)
              have hS1 : S.card ≤ M + 1 := by omega
              have hSins : (insert c S).card ≤ M + 1 :=
                (Finset.card_insert_le c S).trans (by omega)
              refine ⟨fun g hg ↦ ?_, ?_, ?_, ?_⟩
              · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with (rfl | rfl | rfl | rfl | rfl) | hgfs
                · exact ⟨hac, ha, hcS, hS1, Finset.mem_insert_of_mem haU,
                    Finset.mem_insert_self c U⟩
                · exact ⟨hac.symm, hcS, ha, hS1, Finset.mem_insert_self c U,
                    Finset.mem_insert_of_mem haU⟩
                · exact ⟨hcS, hS1, Finset.mem_insert_self c U⟩
                · exact ⟨ha, hS1, Finset.mem_insert_of_mem haU⟩
                · exact ⟨by simp [hac, ha], hSins, Finset.mem_insert_of_mem haU⟩
                · exact ResFactor.valid_mono (Nat.le_succ M) (Finset.subset_insert c U)
                    (hfs' g hgfs)
              · simp [ResTerm.offCount, List.countP_cons, ResFactor.isOff]
              · simp [ResTerm.offCount, List.countP_cons, ResFactor.isOff]
              · simp [ResTerm.invDCount, ResFactor.isOff]
      · simp only [List.mem_map] at ht_tail
        obtain ⟨t₀, ht₀, rfl⟩ := ht_tail
        obtain ⟨hv₀, hoff_lo, hoff_hi, hinv_hi⟩ := ih hfs' ht₀
        refine ⟨fun g hg ↦ ?_, ?_, ?_, ?_⟩
        · simp only [List.mem_cons] at hg
          rcases hg with rfl | hg'
          · exact ResFactor.valid_insertRow hc hf
          · exact hv₀ g hg'
        · simp only [ResTerm.offCount, List.countP_cons, ResFactor.isOff_insertRow] at hoff_lo ⊢
          cases f.isOff <;> simp <;> omega
        · simp only [ResTerm.offCount, List.countP_cons, ResFactor.isOff_insertRow] at hoff_hi ⊢
          cases f.isOff <;> simp <;> omega
        · simp only [ResTerm.invDCount, List.countP_cons, ResFactor.isOff_insertRow] at hinv_hi ⊢
          cases f.isOff <;> simp <;> omega

private lemma hasPolyGrowth_resTerm {N : ℕ} {z : ℂ} (hz : 0 < z.im) {M : ℕ}
    {U : Finset (Fin N)} {t : ResTerm N} (ht : ∀ f ∈ t.factors, f.Valid M U) :
    BggPolyGrowth (fun x ↦ t.eval x z) := by
  have hprod : ∀ fs : List (ResFactor N), (∀ f ∈ fs, f.Valid M U) →
      BggPolyGrowth (fun x ↦ (fs.map (ResFactor.eval x z)).prod) := by
    intro fs
    induction fs with
    | nil => intro _; simpa using bggPolyGrowth_const (N := N) 1
    | cons f fs ih =>
        intro hfs
        simp only [List.map_cons, List.prod_cons]
        exact (ResFactor.hasPolyGrowth hz (hfs f (List.mem_cons_self ..))).mul
          (ih fun g hg ↦ hfs g (List.mem_cons_of_mem f hg))
  exact (hprod t.factors ht).const_mul _

private lemma hasPolyGrowth_list_sum {N : ℕ} {z : ℂ} (hz : 0 < z.im) {M : ℕ}
    {U : Finset (Fin N)} (L : List (ResTerm N))
    (hL : ∀ t ∈ L, ∀ f ∈ t.factors, f.Valid M U) :
    BggPolyGrowth (fun x ↦ (L.map (ResTerm.eval x z)).sum) := by
  induction L with
  | nil => simpa using bggPolyGrowth_const (N := N) 0
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hasPolyGrowth_resTerm hz (hL t (List.mem_cons_self ..))).add
        (ih fun t' ht' ↦ hL t' (List.mem_cons_of_mem t ht'))

private lemma fluctProjSet_zero {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    (A : Finset (Fin N)) (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν A (fun _ ↦ (0 : ℂ)) x = 0 := by
  rw [fluctProjSet_def]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  rw [condExpRows_eq_self_of_indep ν B (fun _ ↦ (0 : ℂ)) (fun _ _ _ ↦ rfl) x, mul_zero]

private lemma fluctProjSet_list_sum {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (A : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {M : ℕ} {U : Finset (Fin N)}
    (L : List (ResTerm N)) (hL : ∀ t ∈ L, ∀ f ∈ t.factors, f.Valid M U)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν A (fun w ↦ (L.map (ResTerm.eval w z)).sum) x =
      (L.map fun t ↦ fluctProjSet ν A (fun w ↦ t.eval w z) x).sum := by
  induction L with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      exact fluctProjSet_zero ν A x
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [fluctProjSet_add ν hν A (hasPolyGrowth_resTerm hz (hL t (List.mem_cons_self ..)))
        (hasPolyGrowth_list_sum hz ts fun t' ht' ↦ hL t' (List.mem_cons_of_mem t ht')) x,
        ih fun t' ht' ↦ hL t' (List.mem_cons_of_mem t ht')]

private lemma list_sum_flatMap_eval {N : ℕ} (L : List (ResTerm N))
    (g : ResTerm N → List (ResTerm N))
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (z : ℂ) :
    ((L.flatMap g).map (ResTerm.eval x z)).sum =
      (L.map fun t ↦ ((g t).map (ResTerm.eval x z)).sum).sum := by
  induction L with
  | nil => simp
  | cons t ts ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_length_flatMap_le {α β : Type*} (L : List α) (g : α → List β) (B : ℕ)
    (hg : ∀ a ∈ L, (g a).length ≤ B) :
    (L.flatMap g).length ≤ B * L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hg a (List.mem_cons_self ..)
      have h2 := ih fun b hb ↦ hg b (List.mem_cons_of_mem a hb)
      nlinarith

private lemma exists_monomial_expansion {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) (A : Finset (Fin N)) (hi : i ∉ A) :
    ∃ L : List (ResTerm N),
      L.length ≤ (4 * A.card + 1) ^ A.card ∧
      (∀ t ∈ L,
        (∀ f ∈ t.factors, f.Valid A.card (insert i A)) ∧
        (if A.Nonempty then A.card + 1 else 0) ≤ t.offCount ∧
        t.offCount ≤ 2 * A.card ∧
        t.invDCount ≤ 2 * A.card + 1) ∧
      ∀ x, fluctProjSet ν A (fun w ↦ (bggMinRes (symMatrixOfUpper w) z ∅ i i)⁻¹) x =
        fluctProjSet ν A (fun w ↦ (L.map (ResTerm.eval w z)).sum) x := by
  induction A using Finset.induction_on with
  | empty =>
      refine ⟨[⟨false, [.invD ∅ i]⟩], by simp, fun t ht ↦ ?_, fun x ↦ ?_⟩
      · simp only [List.mem_singleton] at ht
        rcases ht with rfl
        refine ⟨fun f hf ↦ ?_, by simp [ResTerm.offCount, ResFactor.isOff],
          by simp [ResTerm.offCount, ResFactor.isOff],
          by simp [ResTerm.invDCount, ResFactor.isOff]⟩
        simp only [List.mem_singleton] at hf
        rcases hf with rfl
        exact ⟨Finset.notMem_empty i, le_rfl, Finset.mem_insert_self i ∅⟩
      · simp [ResTerm.eval, ResFactor.eval]
  | @insert c A hc ih =>
      have hiA : i ∉ A := fun h ↦ hi (Finset.mem_insert_of_mem h)
      have hic : c ≠ i := fun h ↦ hi (by simp [h])
      have hcU : c ∉ insert i A := by simp [hic, hc]
      obtain ⟨L, hL_len, hL_inv, hL_eq⟩ := ih hiA
      let L' : List (ResTerm N) := L.flatMap fun t ↦ stepList c t.neg t.factors
      have hcard_eq : (insert c A).card = A.card + 1 := Finset.card_insert_of_notMem hc
      have hU_eq : insert c (insert i A) = insert i (insert c A) := Finset.insert_comm c i A
      have hL'_inv : ∀ t' ∈ L',
          (∀ f ∈ t'.factors, f.Valid (insert c A).card (insert i (insert c A))) ∧
          (if (insert c A).Nonempty then (insert c A).card + 1 else 0) ≤ t'.offCount ∧
          t'.offCount ≤ 2 * (insert c A).card ∧
          t'.invDCount ≤ 2 * (insert c A).card + 1 := by
        intro t' ht'
        simp only [L', List.mem_flatMap] at ht'
        obtain ⟨t, htL, ht'_step⟩ := ht'
        obtain ⟨ht_val, ht_off_lo, ht_off_hi, ht_inv_hi⟩ := hL_inv t htL
        obtain ⟨hv', hoff_lo', hoff_hi', hinv_hi'⟩ :=
          stepList_invariants hcU t.neg t.factors ht_val ht'_step
        rw [hU_eq, ← hcard_eq] at hv'
        refine ⟨hv', ?_, ?_, ?_⟩
        · simp only [Finset.insert_nonempty, ↓reduceIte, hcard_eq]
          by_cases hAne : A.Nonempty
          · simp only [hAne, ↓reduceIte] at ht_off_lo
            change t.offCount + 1 ≤ t'.offCount at hoff_lo'
            omega
          · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
            subst hA0
            have ht_eq : ∀ f ∈ t.factors, f.isOff = false := by
              intro f hf
              simp only [Finset.card_empty, mul_zero] at ht_off_hi
              have h0 : t.offCount = 0 := by omega
              rw [ResTerm.offCount, List.countP_eq_zero] at h0
              exact Bool.eq_false_iff.mpr (h0 f hf)
            have ht_ge2 : 2 ≤ t'.offCount := by
              cases hfs : t.factors with
              | nil => simp [hfs, stepList] at ht'_step
              | cons f fs =>
                  have hf_off : f.isOff = false := ht_eq f (by simp [hfs])
                  have hfs_off : ∀ g ∈ fs, g.isOff = false :=
                    fun g hg ↦ ht_eq g (by simp [hfs, hg])
                  have : ∀ u ∈ stepList c t.neg (f :: fs), 2 ≤ u.offCount := by
                    clear ht'_step hfs ht_eq ht_off_lo ht_off_hi ht_inv_hi ht_val
                    induction fs generalizing f with
                    | nil =>
                        intro u hu
                        cases f with
                        | off _ _ _ => simp [ResFactor.isOff] at hf_off
                        | invD S a =>
                            by_cases hcS : c ∈ S
                            · simp [stepList, stepFactor, hcS] at hu
                            · simp only [stepList, stepFactor, hcS, ↓reduceIte, List.map_nil,
                                List.append_nil, List.mem_singleton] at hu
                              rcases hu with rfl
                              simp only [ResTerm.offCount, List.countP_cons, List.countP_nil,
                                ResFactor.isOff, ↓reduceIte, Bool.false_eq_true]
                              omega
                    | cons f₂ fs₂ ih2 =>
                        intro u hu
                        simp only [stepList, List.mem_append] at hu
                        rcases hu with hu_head | hu_tail
                        · cases f with
                          | off _ _ _ => simp [ResFactor.isOff] at hf_off
                          | invD S a =>
                              by_cases hcS : c ∈ S
                              · simp [stepFactor, hcS] at hu_head
                              · simp only [stepFactor, hcS, ↓reduceIte,
                                  List.mem_singleton] at hu_head
                                rcases hu_head with rfl
                                simp only [ResTerm.offCount, List.countP_append, List.countP_cons,
                                  List.countP_nil, ResFactor.isOff, ↓reduceIte, Bool.false_eq_true]
                                omega
                        · simp only [List.mem_map] at hu_tail
                          obtain ⟨u₀, hu₀, rfl⟩ := hu_tail
                          have hf2_off : f₂.isOff = false := hfs_off f₂ (List.mem_cons_self ..)
                          have hge := ih2 f₂ hf2_off
                            (fun g hg ↦ hfs_off g (List.mem_cons_of_mem f₂ hg)) u₀ hu₀
                          simp only [ResTerm.offCount, List.countP_cons,
                            ResFactor.isOff_insertRow] at hge ⊢
                          omega
                  exact this t' (by simpa [hfs] using ht'_step)
            simpa using ht_ge2
        · change t'.offCount ≤ t.offCount + 2 at hoff_hi'
          omega
        · change t'.invDCount ≤ t.invDCount + 2 at hinv_hi'
          omega
      have hL'_len : L'.length ≤ (4 * (insert c A).card + 1) ^ (insert c A).card := by
        have hstep_b : ∀ t ∈ L, (stepList c t.neg t.factors).length ≤ 4 * A.card + 1 := by
          intro t ht
          obtain ⟨_, _, hoff_hi, hinv_hi⟩ := hL_inv t ht
          have hsum := t.offCount_add_invDCount
          exact (stepList_length_le c t.neg t.factors).trans (by omega)
        calc L'.length
            ≤ (4 * A.card + 1) * L.length := list_length_flatMap_le L _ _ hstep_b
          _ ≤ (4 * A.card + 1) * (4 * A.card + 1) ^ A.card :=
              Nat.mul_le_mul_left _ hL_len
          _ = (4 * A.card + 1) ^ (A.card + 1) := (pow_succ' _ _).symm
          _ ≤ (4 * (A.card + 1) + 1) ^ (A.card + 1) :=
              Nat.pow_le_pow_left (by omega) _
          _ = (4 * (insert c A).card + 1) ^ (insert c A).card := by rw [hcard_eq]
      refine ⟨L', hL'_len, hL'_inv, fun x ↦ ?_⟩
      have hpg_inv : BggPolyGrowth (fun w ↦ (bggMinRes (symMatrixOfUpper w) z ∅ i i)⁻¹) :=
        hasPolyGrowth_inv_minorRes hz ∅ (Finset.notMem_empty i)
      have hpg_L : BggPolyGrowth (fun w ↦ (L.map (ResTerm.eval w z)).sum) :=
        hasPolyGrowth_list_sum hz L fun t ht ↦ (hL_inv t ht).1
      have hpg_L' : BggPolyGrowth (fun w ↦ (L'.map (ResTerm.eval w z)).sum) :=
        hasPolyGrowth_list_sum hz L' fun t ht ↦ (hL'_inv t ht).1
      have hstep_fun (t : ResTerm N) (ht : t ∈ L) :
          fluctProjSet ν {c} (fun w ↦ t.eval w z) =
            fluctProjSet ν {c}
              (fun w ↦ ((stepList c t.neg t.factors).map (ResTerm.eval w z)).sum) := by
        ext w
        let t_ins : ResTerm N := ⟨t.neg, t.factors.map (ResFactor.insertRow c)⟩
        have ht_ins_val :
            ∀ g ∈ t_ins.factors, g.Valid (A.card + 1) (insert c (insert i A)) := by
          intro g hg
          simp only [t_ins, List.mem_map] at hg
          obtain ⟨f, hf, rfl⟩ := hg
          exact ResFactor.valid_insertRow hcU ((hL_inv t ht).1 f hf)
        have hstep_val : ∀ u ∈ stepList c t.neg t.factors,
            ∀ g ∈ u.factors, g.Valid (A.card + 1) (insert c (insert i A)) := fun u hu ↦
          (stepList_invariants hcU t.neg t.factors (hL_inv t ht).1 hu).1
        have heq_fn : (fun y ↦ t.eval y z) = fun y ↦
            t_ins.eval y z + ((stepList c t.neg t.factors).map (ResTerm.eval y z)).sum := by
          ext y
          have hs := stepList_eval y hz hcU t.neg t.factors (hL_inv t ht).1
          change t.eval y z - t_ins.eval y z = _ at hs
          linear_combination hs
        have hind_ins : ∀ x₁ x₂,
            (∀ e, e ∉ rowTouchSet ({c} : Finset (Fin N)) → x₁ e = x₂ e) →
            t_ins.eval x₁ z = t_ins.eval x₂ z := by
          intro x₁ x₂ h
          dsimp only [ResTerm.eval, t_ins]
          congr 1
          have hmap : (t.factors.map (ResFactor.insertRow c)).map (ResFactor.eval x₁ z) =
              (t.factors.map (ResFactor.insertRow c)).map (ResFactor.eval x₂ z) := by
            simp only [List.map_map]
            exact List.map_congr_left fun f _ ↦ ResFactor.insertRow_indep z c f h
          rw [hmap]
        rw [heq_fn, fluctProjSet_add ν hν {c} (hasPolyGrowth_resTerm hz ht_ins_val)
          (hasPolyGrowth_list_sum hz _ hstep_val) w,
          fluctProjSet_eq_zero_of_indep ν hν (Finset.mem_singleton_self c)
            (hasPolyGrowth_resTerm hz ht_ins_val) hind_ins w,
          zero_add]
      have hfluct_c :
          fluctProjSet ν {c} (fun w ↦ (L.map (ResTerm.eval w z)).sum) =
            fluctProjSet ν {c} (fun w ↦ (L'.map (ResTerm.eval w z)).sum) := by
        ext w
        rw [fluctProjSet_list_sum ν hν {c} hz L (fun t ht ↦ (hL_inv t ht).1) w]
        have hstep_val (t : ResTerm N) (ht : t ∈ L) :
            ∀ u ∈ stepList c t.neg t.factors,
              ∀ g ∈ u.factors, g.Valid (A.card + 1) (insert c (insert i A)) := fun u hu ↦
          (stepList_invariants hcU t.neg t.factors (hL_inv t ht).1 hu).1
        have hsum_eq : (fun y ↦ (L'.map (ResTerm.eval y z)).sum) =
            fun y ↦ (L.map fun t ↦
              ((stepList c t.neg t.factors).map (ResTerm.eval y z)).sum).sum := by
          ext y; exact list_sum_flatMap_eval L (fun t ↦ stepList c t.neg t.factors) y z
        have hrhs : fluctProjSet ν {c} (fun y ↦ (L'.map (ResTerm.eval y z)).sum) w =
            (L.map fun t ↦ fluctProjSet ν {c}
              (fun y ↦ ((stepList c t.neg t.factors).map (ResTerm.eval y z)).sum) w).sum := by
          rw [hsum_eq]
          clear hsum_eq hL_eq hL_len hL'_len hL'_inv hpg_L hpg_L' hstep_fun
          induction L with
          | nil =>
              simp only [List.map_nil, List.sum_nil]
              exact fluctProjSet_zero ν {c} w
          | cons t ts ihL =>
              simp only [List.map_cons, List.sum_cons]
              have ht_mem : t ∈ t :: ts := List.mem_cons_self ..
              have hpg1 : BggPolyGrowth (fun y ↦
                  ((stepList c t.neg t.factors).map (ResTerm.eval y z)).sum) :=
                hasPolyGrowth_list_sum hz _ (hstep_val t ht_mem)
              have hpg2 : BggPolyGrowth (fun y ↦
                  (ts.map fun u ↦
                    ((stepList c u.neg u.factors).map (ResTerm.eval y z)).sum).sum) := by
                have hflat : (fun y ↦ (ts.map fun u ↦
                    ((stepList c u.neg u.factors).map (ResTerm.eval y z)).sum).sum) =
                    fun y ↦ ((ts.flatMap fun u ↦ stepList c u.neg u.factors).map
                      (ResTerm.eval y z)).sum := by
                  ext y; exact (list_sum_flatMap_eval ts _ y z).symm
                rw [hflat]
                refine hasPolyGrowth_list_sum (M := A.card + 1) (U := insert c (insert i A))
                  hz _ fun u hu ↦ ?_
                simp only [List.mem_flatMap] at hu
                obtain ⟨t₀, ht₀, hu₀⟩ := hu
                exact hstep_val t₀ (List.mem_cons_of_mem t ht₀) u hu₀
              rw [fluctProjSet_add ν hν {c} hpg1 hpg2 w,
                ihL (fun t' ht' ↦ hL_inv t' (List.mem_cons_of_mem t ht'))
                  (fun t' ht' ↦ hstep_val t' (List.mem_cons_of_mem t ht'))]
        rw [hrhs]
        congr 1
        exact List.map_congr_left fun t ht ↦ congrFun (hstep_fun t ht) w
      rw [(fluctProjSet_insert ν hν hc hpg_inv x).1,
        show fluctProjSet ν A (fun w ↦ (bggMinRes (symMatrixOfUpper w) z ∅ i i)⁻¹) =
          fluctProjSet ν A (fun w ↦ (L.map (ResTerm.eval w z)).sum) from funext hL_eq,
        ← (fluctProjSet_insert ν hν hc hpg_L x).1,
        show insert c A = A ∪ {c} by ext u; simp,
        fluctProjSet_union ν hν (Finset.disjoint_singleton_right.mpr hc) hpg_L x, hfluct_c,
        ← fluctProjSet_union ν hν (Finset.disjoint_singleton_right.mpr hc) hpg_L' x]

private lemma ResTerm.norm_eval_le_of_good {N : ℕ}
    {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ}
    {z : ℂ} (hz : 0 < z.im) {K_max M : ℕ} (hMK : M ≤ K_max) {Φ c_m : ℝ}
    (hΦ : 0 ≤ Φ) (hcm : 0 < c_m) (hsmall : 8 * ((K_max : ℝ) + 1) * Φ ≤ c_m)
    (hoff : ∀ a b : Fin N, a ≠ b → ‖(symMatrixOfUpper x - z • 1)⁻¹ a b‖ ≤ Φ)
    (hdiag : ∀ a : Fin N, c_m ≤ ‖(symMatrixOfUpper x - z • 1)⁻¹ a a‖)
    {U : Finset (Fin N)} {t : ResTerm N} (ht : ∀ f ∈ t.factors, f.Valid M U) :
    ‖t.eval x z‖ ≤ (2 * Φ) ^ t.offCount * (2 / c_m) ^ t.invDCount := by
  rcases t with ⟨neg, fs⟩
  have hsign : ‖if neg then (-1 : ℂ) else 1‖ = 1 := by cases neg <;> simp
  rw [ResTerm.eval, norm_mul, hsign, one_mul]
  dsimp only [ResTerm.offCount, ResTerm.invDCount] at ht ⊢
  induction fs with
  | nil => simp
  | cons f fs ih =>
      have hf := ht f (List.mem_cons_self ..)
      have hfs : ∀ g ∈ fs, g.Valid M U := fun g hg ↦ ht g (List.mem_cons_of_mem f hg)
      have htail := ih hfs
      simp only [List.map_cons, List.prod_cons, norm_mul, List.countP_cons]
      cases f with
      | off S a b =>
          obtain ⟨hab, _, _, hS, _, _⟩ := hf
          have hfac : ‖bggMinRes (symMatrixOfUpper x) z S a b‖ ≤ 2 * Φ :=
            norm_minorRes_offDiag_le_two_mul (isHermitian_symMatrixOfUpper x) hz hΦ hcm hsmall
              hoff hdiag (hS.trans hMK) hab
          simp only [ResFactor.isOff, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
          calc ‖bggMinRes (symMatrixOfUpper x) z S a b‖ *
                  ‖(fs.map (ResFactor.eval x z)).prod‖
              ≤ (2 * Φ) * ((2 * Φ) ^ fs.countP ResFactor.isOff *
                  (2 / c_m) ^ fs.countP (fun f ↦ !f.isOff)) :=
                mul_le_mul hfac htail (norm_nonneg _) (by positivity)
            _ = (2 * Φ) ^ (fs.countP ResFactor.isOff + 1) *
                  (2 / c_m) ^ fs.countP (fun f ↦ !f.isOff) := by rw [pow_succ']; ring
      | invD S a =>
          obtain ⟨ha, hS, _⟩ := hf
          have hfac : ‖(bggMinRes (symMatrixOfUpper x) z S a a)⁻¹‖ ≤ 2 / c_m :=
            norm_inv_minorRes_diag_le_two_div (isHermitian_symMatrixOfUpper x) hz hΦ hcm hsmall
              hoff hdiag (hS.trans hMK) ha
          simp only [ResFactor.isOff, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          calc ‖(bggMinRes (symMatrixOfUpper x) z S a a)⁻¹‖ *
                  ‖(fs.map (ResFactor.eval x z)).prod‖
              ≤ (2 / c_m) * ((2 * Φ) ^ fs.countP ResFactor.isOff *
                  (2 / c_m) ^ fs.countP (fun f ↦ !f.isOff)) :=
                mul_le_mul hfac htail (norm_nonneg _) (by positivity)
            _ = (2 * Φ) ^ fs.countP ResFactor.isOff *
                  (2 / c_m) ^ (fs.countP (fun f ↦ !f.isOff) + 1) := by rw [pow_succ']; ring

private lemma ResTerm.norm_eval_le_coarse {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) {z : ℂ} (hz : 0 < z.im)
    {M : ℕ} {U : Finset (Fin N)} {t : ResTerm N} (ht : ∀ f ∈ t.factors, f.Valid M U) :
    ‖t.eval x z‖ ≤
      (max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)) ^ t.factors.length *
        (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2) ^ t.invDCount := by
  set C_z : ℝ := max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)
  set Qx : ℝ := 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2
  have hCz_nn : 0 ≤ C_z := le_trans (by positivity) (le_max_right _ _)
  have hQx_nn : 0 ≤ Qx := by
    have : 0 ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [Qx]; linarith
  rcases t with ⟨neg, fs⟩
  have hsign : ‖if neg then (-1 : ℂ) else 1‖ = 1 := by cases neg <;> simp
  rw [ResTerm.eval, norm_mul, hsign, one_mul]
  dsimp only [ResTerm.invDCount] at ht ⊢
  induction fs with
  | nil => simp
  | cons f fs ih =>
      have hf := ht f (List.mem_cons_self ..)
      have hfs : ∀ g ∈ fs, g.Valid M U := fun g hg ↦ ht g (List.mem_cons_of_mem f hg)
      have htail := ih hfs
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, List.countP_cons]
      cases f with
      | off S a b =>
          have hfac : ‖bggMinRes (symMatrixOfUpper x) z S a b‖ ≤ C_z :=
            (norm_minorRes_le (isHermitian_symMatrixOfUpper x) hz S a b).trans (le_max_left _ _)
          simp only [ResFactor.isOff, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          calc ‖bggMinRes (symMatrixOfUpper x) z S a b‖ *
                  ‖(fs.map (ResFactor.eval x z)).prod‖
              ≤ C_z * (C_z ^ fs.length * Qx ^ fs.countP (fun f ↦ !f.isOff)) :=
                mul_le_mul hfac htail (norm_nonneg _) hCz_nn
            _ = C_z ^ (fs.length + 1) * Qx ^ fs.countP (fun f ↦ !f.isOff) := by
                rw [pow_succ']; ring
      | invD S a =>
          have hfac : ‖(bggMinRes (symMatrixOfUpper x) z S a a)⁻¹‖ ≤ C_z * Qx :=
            (norm_inv_minorRes_symMatrixOfUpper_le x hz S hf.1).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hQx_nn)
          simp only [ResFactor.isOff, Bool.not_false, ↓reduceIte]
          calc ‖(bggMinRes (symMatrixOfUpper x) z S a a)⁻¹‖ *
                  ‖(fs.map (ResFactor.eval x z)).prod‖
              ≤ (C_z * Qx) * (C_z ^ fs.length * Qx ^ fs.countP (fun f ↦ !f.isOff)) :=
                mul_le_mul hfac htail (norm_nonneg _) (mul_nonneg hCz_nn hQx_nn)
            _ = C_z ^ (fs.length + 1) * Qx ^ (fs.countP (fun f ↦ !f.isOff) + 1) := by
                rw [pow_succ', pow_succ']; ring


private lemma norm_list_sum_le_length_mul {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (z : ℂ) {B : ℝ}
    (ts : List (ResTerm N)) (hts : ∀ t ∈ ts, ‖t.eval x z‖ ≤ B) :
    ‖(ts.map (ResTerm.eval x z)).sum‖ ≤ (ts.length : ℝ) * B := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc ‖t.eval x z + (ts.map (ResTerm.eval x z)).sum‖
          ≤ ‖t.eval x z‖ + ‖(ts.map (ResTerm.eval x z)).sum‖ := norm_add_le _ _
        _ ≤ B + (ts.length : ℝ) * B :=
            add_le_add (hts t (List.mem_cons_self ..))
              (ih fun u hu ↦ hts u (List.mem_cons_of_mem t hu))
        _ = ((ts.length : ℝ) + 1) * B := by ring

/-- For any nonempty row set `A` with `i ∉ A` and `|A| ≤ M`, there exists a polynomial-growth
representative `f` of `fluctProjSet ν A ((G_{ii})⁻¹)` satisfying both the sharp good-event bound
`(4 |A| + 1)^|A| (2 Φ)^{|A| + 1} (2 / c_m)^{2 |A| + 1}` and the global coarse polynomial bound
`(4 |A| + 1)^|A| C_z^{4 |A| + 1} (1 + ∑ |x_e|^2)^{2 |A| + 1}`. -/
theorem exists_fluctProjSet_invDiag_rep {N M : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) (A : Finset (Fin N))
    (hi : i ∉ A) (hAne : A.Nonempty) (hA_card : A.card ≤ M) :
    ∃ f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ,
      BggPolyGrowth f ∧
      (∀ x, fluctProjSet ν A (fun w ↦ (bggMinRes (symMatrixOfUpper w) z ∅ i i)⁻¹) x =
        fluctProjSet ν A f x) ∧
      (∀ {Φ c_m : ℝ} (_hΦ : 0 ≤ Φ) (_hcm : 0 < c_m) (_hcm_le : c_m ≤ 2)
          (_hsmall : 8 * ((M : ℝ) + 1) * Φ ≤ c_m)
          {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ},
          (∀ a b : Fin N, a ≠ b → ‖(symMatrixOfUpper x - z • 1)⁻¹ a b‖ ≤ Φ) →
          (∀ a : Fin N, c_m ≤ ‖(symMatrixOfUpper x - z • 1)⁻¹ a a‖) →
          ‖f x‖ ≤ (4 * (A.card : ℝ) + 1) ^ A.card *
            (2 * Φ) ^ (A.card + 1) * (2 / c_m) ^ (2 * A.card + 1)) ∧
      (∀ x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ,
        ‖f x‖ ≤ (4 * (A.card : ℝ) + 1) ^ A.card *
          (max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)) ^ (4 * A.card + 1) *
          (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2) ^ (2 * A.card + 1)) := by
  obtain ⟨L, hL_len, hL_inv, hL_eq⟩ := exists_monomial_expansion ν hν hz i A hi
  refine ⟨fun w ↦ (L.map (ResTerm.eval w z)).sum,
    hasPolyGrowth_list_sum hz L fun t ht ↦ (hL_inv t ht).1, hL_eq, ?_, ?_⟩
  · intro Φ c_m hΦ hcm hcm_le hsmall x hoff hdiag
    have h2Φ_le1 : 2 * Φ ≤ 1 := by
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    have h2div_ge1 : 1 ≤ 2 / c_m := (one_le_div hcm).mpr hcm_le
    have hterm : ∀ t ∈ L,
        ‖t.eval x z‖ ≤ (2 * Φ) ^ (A.card + 1) * (2 / c_m) ^ (2 * A.card + 1) := by
      intro t ht
      obtain ⟨hval, hoff_lo, _, hinv_hi⟩ := hL_inv t ht
      simp only [hAne, ↓reduceIte] at hoff_lo
      have h1 := ResTerm.norm_eval_le_of_good hz hA_card hΦ hcm hsmall hoff hdiag hval
      exact h1.trans (mul_le_mul (pow_le_pow_of_le_one (by positivity) h2Φ_le1 hoff_lo)
        (pow_le_pow_right₀ h2div_ge1 hinv_hi) (by positivity) (by positivity))
    have hlen_cast : (L.length : ℝ) ≤ (4 * (A.card : ℝ) + 1) ^ A.card := by
      exact_mod_cast hL_len
    calc ‖(L.map (ResTerm.eval x z)).sum‖
        ≤ (L.length : ℝ) * ((2 * Φ) ^ (A.card + 1) * (2 / c_m) ^ (2 * A.card + 1)) :=
          norm_list_sum_le_length_mul x z L hterm
      _ ≤ (4 * (A.card : ℝ) + 1) ^ A.card *
            ((2 * Φ) ^ (A.card + 1) * (2 / c_m) ^ (2 * A.card + 1)) :=
          mul_le_mul_of_nonneg_right hlen_cast (by positivity)
      _ = (4 * (A.card : ℝ) + 1) ^ A.card *
            (2 * Φ) ^ (A.card + 1) * (2 / c_m) ^ (2 * A.card + 1) := by ring
  · intro x
    set C_z : ℝ := max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)
    set Qx : ℝ := 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 2
    have hCz_ge1 : 1 ≤ C_z := by
      have h1 : (1 : ℝ) ≤ 1 + ‖z‖ + (N : ℝ) * z.im⁻¹ := by
        have hnz := norm_nonneg z
        have hNi : 0 ≤ (N : ℝ) * z.im⁻¹ := by positivity
        linarith
      exact h1.trans (le_max_right _ _)
    have hQx1 : 1 ≤ Qx := by
      dsimp only [Qx]
      linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ sq_nonneg |x e|]
    have hterm : ∀ t ∈ L,
        ‖t.eval x z‖ ≤ C_z ^ (4 * A.card + 1) * Qx ^ (2 * A.card + 1) := by
      intro t ht
      obtain ⟨hval, _, hoff_hi, hinv_hi⟩ := hL_inv t ht
      have hlen_t : t.factors.length ≤ 4 * A.card + 1 := by
        have := t.offCount_add_invDCount; omega
      exact (ResTerm.norm_eval_le_coarse x hz hval).trans
        (mul_le_mul (pow_le_pow_right₀ hCz_ge1 hlen_t)
          (pow_le_pow_right₀ hQx1 hinv_hi) (by positivity) (by positivity))
    have hlen_cast : (L.length : ℝ) ≤ (4 * (A.card : ℝ) + 1) ^ A.card := by
      exact_mod_cast hL_len
    calc ‖(L.map (ResTerm.eval x z)).sum‖
        ≤ (L.length : ℝ) * (C_z ^ (4 * A.card + 1) * Qx ^ (2 * A.card + 1)) :=
          norm_list_sum_le_length_mul x z L hterm
      _ ≤ (4 * (A.card : ℝ) + 1) ^ A.card *
            (C_z ^ (4 * A.card + 1) * Qx ^ (2 * A.card + 1)) :=
          mul_le_mul_of_nonneg_right hlen_cast (by positivity)
      _ = (4 * (A.card : ℝ) + 1) ^ A.card *
            C_z ^ (4 * A.card + 1) * Qx ^ (2 * A.card + 1) := by ring

end MonomialExpansion

end

end ProbabilityTheory
