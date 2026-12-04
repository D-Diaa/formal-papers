module

public import PaperLib.Computability.LambdaCalculus.NodeReplication.Syntax

/-!
# $\alpha$-Equivalence, Substitution Laws, and Context Invariance for Node Replication

This module develops the $\alpha$-equivalence, capture-avoiding substitution, unfolding, and
context-invariance infrastructure on top of
`PaperLib.Computability.LambdaCalculus.NodeReplication.Syntax`.

## Main declarations

- **Free variables, occurrence counts, and permutations**: `NodeReplication.Term.occCount_pos_iff`,
  `NodeReplication.Term.fv_perm`, `NodeReplication.Term.mem_fv_perm_iff`,
  `NodeReplication.Term.occCount_perm`, `NodeReplication.Term.level_perm`.
- **$\alpha$-equivalence and quotient terms**: `NodeReplication.AlphaEq.perm`,
  `NodeReplication.AlphaEq.swapVar`, `NodeReplication.AlphaEq.trans`,
  `NodeReplication.AlphaEq.equivalence`, `NodeReplication.AlphaEq.lam_congr`,
  `NodeReplication.AlphaEq.cut_congr`, `NodeReplication.AlphaEq.perm_of_eqOn_fv`,
  `NodeReplication.AlphaEq.lam_swap`, `NodeReplication.AlphaEq.cut_swap`,
  `NodeReplication.AlphaEq.size_eq`, `NodeReplication.AlphaEq.fv_eq`,
  `NodeReplication.AlphaEq.occCount_eq`, `NodeReplication.AlphaEq.isLam_eq`,
  `NodeReplication.AlphaEq.isPure_iff`, `NodeReplication.AlphaEq.isRTerm_iff`,
  `NodeReplication.AlphaEq.level_eq`, `NodeReplication.alphaSetoid`, `NodeReplication.AlphaTerm`.
- **Substitution and unfolding**: `NodeReplication.Term.fv_subst`,
  `NodeReplication.Term.subst_of_notMem_fv`, `NodeReplication.Term.subst_var_eq_self`,
  `NodeReplication.Term.isRTerm_subst`, `NodeReplication.Term.alphaEq_perm_subst`,
  `NodeReplication.AlphaEq.subst_congr`, `NodeReplication.Term.alphaEq_subst_lam_of_fresh`,
  `NodeReplication.Term.alphaEq_subst_cut_of_fresh`, `NodeReplication.Term.alphaEq_subst_comm`,
  `NodeReplication.Term.alphaEq_subst_swapVar`, `NodeReplication.Term.alphaEq_perm_unfold`,
  `NodeReplication.AlphaEq.unfold_congr`, `NodeReplication.AlphaTerm.unfold`.
- **Context structural lemmas**: `NodeReplication.Ctx.level_le_level_var`,
  `NodeReplication.ListCtx.fv_apply`.

All results are proved under standard Lean axioms.
-/

namespace NodeReplication

public section

/-! ### Free variables, occurrence counts, and permutations -/

namespace Term

/-- A variable has strictly positive free occurrence count in `t` if and only if it is free in
`t`. -/
theorem occCount_pos_iff (t : Term) (x : ℕ) : 0 < t.occCount x ↔ x ∈ t.fv := by
  rw [Nat.pos_iff_ne_zero, ne_eq, occCount_eq_zero_iff, not_not]

/-- Applying a permutation `π` to a term maps its free variable set by `π`. -/
theorem fv_perm (π : Equiv.Perm ℕ) (t : Term) : (t.perm π).fv = t.fv.map π.toEmbedding := by
  ext y
  simp only [mem_fv_perm, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h
    exact ⟨π.symm y, h, π.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

/-- A renamed variable `π x` is free in `t.perm π` if and only if `x` is free in `t`. -/
theorem mem_fv_perm_iff (π : Equiv.Perm ℕ) (t : Term) (x : ℕ) :
    π x ∈ (t.perm π).fv ↔ x ∈ t.fv := by
  simp

/-- Variable permutations preserve free occurrence counts up to renaming. -/
theorem occCount_perm (π : Equiv.Perm ℕ) (x : ℕ) (t : Term) :
    (t.perm π).occCount (π x) = t.occCount x := by
  induction t with
  | var y => simp [π.injective.eq_iff]
  | lam y t ih => simp [π.injective.eq_iff, ih]
  | app t u iht ihu => simp [iht, ihu]
  | cut k t y u iht ihu => simp [π.injective.eq_iff, iht, ihu]

/-- Variable permutations preserve explicit-substitution levels up to renaming. -/
theorem level_perm (π : Equiv.Perm ℕ) (z : ℕ) (t : Term) :
    (t.perm π).level (π z) = t.level z := by
  induction t generalizing z with
  | var y => simp
  | app t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam y t ih => simp [π.injective.eq_iff, ih]
  | cut k t y u iht ihu =>
    simp only [perm_cut, level_cut, mem_fv_perm_iff, π.injective.eq_iff, iht, ihu]

private theorem perm_swap_eq (π : Equiv.Perm ℕ) (x y : ℕ) (t : Term) :
    (t.swapVar x y).perm π = (t.perm π).swapVar (π x) (π y) := by
  rw [swapVar_def, swapVar_def, perm_comp, perm_comp]
  congr 1
  ext z
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hzx : z = x
  · subst hzx; simp
  · by_cases hzy : z = y
    · subst hzy; simp
    · have h1 : π z ≠ π x := fun h => hzx (π.injective h)
      have h2 : π z ≠ π y := fun h => hzy (π.injective h)
      rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem mem_fv_swapVar_iff {x y z : ℕ} {t : Term} (hyz : y ≠ z) (hz : z ∉ t.fv) :
    y ∈ (t.swapVar x z).fv ↔ y ∈ t.fv.erase x := by
  rw [swapVar_def, mem_fv_perm, Equiv.symm_swap, Finset.mem_erase]
  by_cases hyx : y = x
  · subst hyx; simp [hz]
  · simp [hyx, Equiv.swap_apply_of_ne_of_ne hyx hyz]

private theorem occCount_swapVar_of_ne {x y z : ℕ} {t : Term} (hyz : y ≠ z) (hz : z ∉ t.fv) :
    (t.swapVar x z).occCount y = if x = y then 0 else t.occCount y := by
  rw [swapVar_def]
  by_cases hxy : x = y
  · subst hxy
    have h := occCount_perm (Equiv.swap x z) z t
    rw [Equiv.swap_apply_right] at h
    simp [h, (occCount_eq_zero_iff z t).mpr hz]
  · have h := occCount_perm (Equiv.swap x z) y t
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) hyz] at h
    simp [h, hxy]

private theorem level_swapVar_of_ne {x y z : ℕ} {t : Term} (hyz : y ≠ z) (hz : z ∉ t.fv) :
    (t.swapVar x z).level y = if y = x then 0 else t.level y := by
  rw [swapVar_def]
  by_cases hyx : y = x
  · subst hyx
    have h := level_perm (Equiv.swap y z) z t
    rw [Equiv.swap_apply_right] at h
    simp [h, level_eq_zero_of_notMem hz]
  · have h := level_perm (Equiv.swap x z) y t
    rw [Equiv.swap_apply_of_ne_of_ne hyx hyz] at h
    simp [h, hyx]

private theorem level_swapVar_right (x z : ℕ) (t : Term) :
    (t.swapVar x z).level z = t.level x := by
  rw [swapVar_def]
  have h := level_perm (Equiv.swap x z) x t
  rwa [Equiv.swap_apply_left] at h

end Term

/-! ### $\alpha$-equivalence, `alphaSetoid`, `AlphaTerm`, and invariance -/

namespace AlphaEq

/-- $\alpha$-equivalence is equivariant under arbitrary variable permutations. -/
theorem perm (π : Equiv.Perm ℕ) {t u : Term} (h : AlphaEq t u) :
    AlphaEq (t.perm π) (u.perm π) := by
  induction h with
  | var x =>
    simp only [Term.perm_var]
    exact .var (π x)
  | app _ _ ih₁ ih₂ =>
    simp only [Term.perm_app]
    exact .app ih₁ ih₂
  | @lam x₁ x₂ t₁ t₂ L _ ih =>
    simp only [Term.perm_lam]
    refine .lam (L.map π.toEmbedding) fun z hz => ?_
    have hz' : π.symm z ∉ L := fun hmem => hz (Finset.mem_map.mpr ⟨π.symm z, hmem, by simp⟩)
    have hstep := ih (π.symm z) hz'
    rwa [Term.perm_swap_eq, Term.perm_swap_eq, π.apply_symm_apply] at hstep
  | @cut k x₁ x₂ t₁ t₂ u₁ u₂ L _ _ ih₁ ih₂ =>
    simp only [Term.perm_cut]
    refine .cut (L.map π.toEmbedding) (fun z hz => ?_) ih₂
    have hz' : π.symm z ∉ L := fun hmem => hz (Finset.mem_map.mpr ⟨π.symm z, hmem, by simp⟩)
    have hstep := ih₁ (π.symm z) hz'
    rwa [Term.perm_swap_eq, Term.perm_swap_eq, π.apply_symm_apply] at hstep

/-- $\alpha$-equivalence is preserved by swapping two variable names. -/
theorem swapVar (x y : ℕ) {t u : Term} (h : AlphaEq t u) :
    AlphaEq (t.swapVar x y) (u.swapVar x y) := by
  rw [Term.swapVar_def, Term.swapVar_def]
  exact h.perm (Equiv.swap x y)

/-- $\alpha$-equivalence is transitive. -/
theorem trans {t₁ t₂ t₃ : Term} (h₁ : AlphaEq t₁ t₂) (h₂ : AlphaEq t₂ t₃) : AlphaEq t₁ t₃ := by
  induction h₁ generalizing t₃ with
  | var x =>
    cases h₂
    exact .var x
  | app _ _ ih₁ ih₂ =>
    cases h₂ with
    | app ha hb => exact .app (ih₁ ha) (ih₂ hb)
  | lam L₁ _ ih =>
    cases h₂ with
    | lam L₂ f₂ =>
      refine .lam (L₁ ∪ L₂) fun z hz => ?_
      simp only [Finset.mem_union, not_or] at hz
      exact ih z hz.1 (f₂ z hz.2)
  | cut L₁ _ _ ih₁ ih₂ =>
    cases h₂ with
    | cut L₂ f₂ hu₂ =>
      refine .cut (L₁ ∪ L₂) (fun z hz => ?_) (ih₂ hu₂)
      simp only [Finset.mem_union, not_or] at hz
      exact ih₁ z hz.1 (f₂ z hz.2)

/-- $\alpha$-equivalence is an equivalence relation on raw terms. -/
theorem equivalence : Equivalence AlphaEq :=
  ⟨AlphaEq.refl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Congruence of $\alpha$-equivalence under a lambda abstraction with the same binder. -/
theorem lam_congr {x : ℕ} {t₁ t₂ : Term} (h : AlphaEq t₁ t₂) :
    AlphaEq (.lam x t₁) (.lam x t₂) :=
  .lam ∅ fun z _ => h.swapVar x z

/-- Congruence of $\alpha$-equivalence under a cut with the same binder. -/
theorem cut_congr {k : CutKind} {x : ℕ} {t₁ t₂ u₁ u₂ : Term}
    (ht : AlphaEq t₁ t₂) (hu : AlphaEq u₁ u₂) :
    AlphaEq (.cut k t₁ x u₁) (.cut k t₂ x u₂) :=
  .cut ∅ (fun z _ => ht.swapVar x z) hu

/-- Two permutations agreeing on all free variables of `t` produce $\alpha$-equivalent terms. -/
theorem perm_of_eqOn_fv {π₁ π₂ : Equiv.Perm ℕ} {t : Term}
    (h : ∀ v ∈ t.fv, π₁ v = π₂ v) : AlphaEq (t.perm π₁) (t.perm π₂) := by
  induction t generalizing π₁ π₂ with
  | var y =>
    simp only [Term.perm_var]
    rw [h y (by simp)]
    exact .var _
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [Term.perm_app]
    exact .app (ih₁ fun v hv => h v (by simp [hv])) (ih₂ fun v hv => h v (by simp [hv]))
  | lam x body ih =>
    simp only [Term.perm_lam]
    let L : Finset ℕ :=
      body.fv.map π₁.toEmbedding ∪ body.fv.map π₂.toEmbedding ∪ {π₁ x, π₂ x}
    refine .lam L fun z hz => ?_
    simp only [L, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, not_or, not_exists, not_and] at hz
    rw [Term.swapVar_def, Term.swapVar_def, Term.perm_comp, Term.perm_comp]
    refine ih fun v hv => ?_
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hv_eq : π₁ v = π₂ v := h v (by simp [hvx, hv])
      have h1 : π₁ v ≠ π₁ x := fun heq => hvx (π₁.injective heq)
      have h2 : π₂ v ≠ π₂ x := fun heq => hvx (π₂.injective heq)
      rw [Equiv.swap_apply_of_ne_of_ne h1 (hz.1.1 v hv),
        Equiv.swap_apply_of_ne_of_ne h2 (hz.1.2 v hv), hv_eq]
  | cut k body x u ih₁ ih₂ =>
    simp only [Term.perm_cut]
    let L : Finset ℕ :=
      body.fv.map π₁.toEmbedding ∪ body.fv.map π₂.toEmbedding ∪ {π₁ x, π₂ x}
    refine .cut L (fun z hz => ?_) (ih₂ fun v hv => h v (by simp [hv]))
    simp only [L, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, not_or, not_exists, not_and] at hz
    rw [Term.swapVar_def, Term.swapVar_def, Term.perm_comp, Term.perm_comp]
    refine ih₁ fun v hv => ?_
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hv_eq : π₁ v = π₂ v := h v (by simp [hvx, hv])
      have h1 : π₁ v ≠ π₁ x := fun heq => hvx (π₁.injective heq)
      have h2 : π₂ v ≠ π₂ x := fun heq => hvx (π₂.injective heq)
      rw [Equiv.swap_apply_of_ne_of_ne h1 (hz.1.1 v hv),
        Equiv.swap_apply_of_ne_of_ne h2 (hz.1.2 v hv), hv_eq]

private theorem swapVar_of_notMem_fv {x y : ℕ} {t : Term}
    (hx : x ∉ t.fv) (hy : y ∉ t.fv) : AlphaEq (t.swapVar x y) t := by
  rw [Term.swapVar_def]
  have h : AlphaEq (t.perm (Equiv.swap x y)) (t.perm 1) := by
    refine perm_of_eqOn_fv fun v hv => ?_
    have h1 : v ≠ x := fun heq => hx (heq ▸ hv)
    have h2 : v ≠ y := fun heq => hy (heq ▸ hv)
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rwa [Term.perm_id] at h

private theorem swapVar_comp_eq_swapVar {x z w : ℕ} {t : Term}
    (hz : z = x ∨ z ∉ t.fv) (hw : w ∉ t.fv) :
    AlphaEq (t.swapVar x w) ((t.swapVar x z).swapVar z w) := by
  rw [Term.swapVar_def, Term.swapVar_def, Term.swapVar_def, Term.perm_comp]
  refine perm_of_eqOn_fv fun v hv => ?_
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have hvw : v ≠ w := fun h => hw (h ▸ hv)
  by_cases hvx : v = x
  · subst hvx; simp
  · have hvz : v ≠ z := by
      rcases hz with rfl | hz
      · exact hvx
      · exact fun h => hz (h ▸ hv)
    rw [Equiv.swap_apply_of_ne_of_ne hvx hvw, Equiv.swap_apply_of_ne_of_ne hvx hvz,
      Equiv.swap_apply_of_ne_of_ne hvz hvw]

/-- Renaming the binder of a lambda abstraction to a fresh variable preserves
$\alpha$-equivalence. -/
theorem lam_swap (x z : ℕ) (t : Term) (hz : z = x ∨ z ∉ t.fv) :
    AlphaEq (.lam x t) (.lam z (t.swapVar x z)) :=
  .lam t.fv fun _ hw => swapVar_comp_eq_swapVar hz hw

/-- Renaming the binder of an explicit cut to a fresh variable preserves $\alpha$-equivalence. -/
theorem cut_swap (k : CutKind) (x z : ℕ) (t u : Term) (hz : z = x ∨ z ∉ t.fv) :
    AlphaEq (.cut k t x u) (.cut k (t.swapVar x z) z u) :=
  .cut t.fv (fun _ hw => swapVar_comp_eq_swapVar hz hw) (.refl u)

/-- $\alpha$-equivalent terms have equal structural size. -/
theorem size_eq {t u : Term} (h : AlphaEq t u) : t.size = u.size := by
  induction h with
  | var x => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @lam x₁ x₂ t₁ t₂ L _ ih =>
    have hstep := ih (freshVar L) (freshVar_notMem L)
    simp only [Term.swapVar_size] at hstep
    simp [hstep]
  | @cut k x₁ x₂ t₁ t₂ u₁ u₂ L _ _ ih₁ ih₂ =>
    have hstep := ih₁ (freshVar L) (freshVar_notMem L)
    simp only [Term.swapVar_size] at hstep
    simp [hstep, ih₂]

/-- $\alpha$-equivalent terms have identical sets of free variables. -/
theorem fv_eq {t u : Term} (h : AlphaEq t u) : t.fv = u.fv := by
  induction h with
  | var x => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @lam x₁ x₂ t₁ t₂ L _ ih =>
    ext y
    let S := L ∪ {y} ∪ t₁.fv ∪ t₂.fv
    let z := freshVar S
    have hz : z ∉ S := freshVar_notMem S
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hz
    have hfv := ih z hz.1.1.1
    have hyz : y ≠ z := Ne.symm hz.1.1.2
    simp only [Term.fv_lam]
    rw [← Term.mem_fv_swapVar_iff hyz hz.1.2, hfv, Term.mem_fv_swapVar_iff hyz hz.2]
  | @cut k x₁ x₂ t₁ t₂ u₁ u₂ L _ _ ih₁ ih₂ =>
    ext y
    let S := L ∪ {y} ∪ t₁.fv ∪ t₂.fv
    let z := freshVar S
    have hz : z ∉ S := freshVar_notMem S
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hz
    have hfv := ih₁ z hz.1.1.1
    have hyz : y ≠ z := Ne.symm hz.1.1.2
    simp only [Term.fv_cut, Finset.mem_union, ih₂]
    rw [← Term.mem_fv_swapVar_iff hyz hz.1.2, hfv, Term.mem_fv_swapVar_iff hyz hz.2]

/-- $\alpha$-equivalent terms have identical free occurrence counts for every variable. -/
theorem occCount_eq {t u : Term} (h : AlphaEq t u) (x : ℕ) : t.occCount x = u.occCount x := by
  induction h generalizing x with
  | var y => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @lam x₁ x₂ t₁ t₂ L _ ih =>
    let S := L ∪ {x} ∪ t₁.fv ∪ t₂.fv
    let z := freshVar S
    have hz : z ∉ S := freshVar_notMem S
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hz
    have hocc := ih z hz.1.1.1 x
    have hxz : x ≠ z := Ne.symm hz.1.1.2
    simp only [Term.occCount_lam]
    rw [← Term.occCount_swapVar_of_ne hxz hz.1.2, hocc, Term.occCount_swapVar_of_ne hxz hz.2]
  | @cut k x₁ x₂ t₁ t₂ u₁ u₂ L _ _ ih₁ ih₂ =>
    let S := L ∪ {x} ∪ t₁.fv ∪ t₂.fv
    let z := freshVar S
    have hz : z ∉ S := freshVar_notMem S
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hz
    have hocc := ih₁ z hz.1.1.1 x
    have hxz : x ≠ z := Ne.symm hz.1.1.2
    simp only [Term.occCount_cut, ih₂ x]
    rw [← Term.occCount_swapVar_of_ne hxz hz.1.2, hocc, Term.occCount_swapVar_of_ne hxz hz.2]

/-- $\alpha$-equivalent terms agree on whether their outermost constructor is an abstraction. -/
theorem isLam_eq {t u : Term} (h : AlphaEq t u) : t.isLam = u.isLam := by
  cases h <;> simp

/-- $\alpha$-equivalence preserves purity of terms. -/
theorem isPure_iff {t u : Term} (h : AlphaEq t u) : t.IsPure ↔ u.IsPure := by
  induction h with
  | var x => exact Iff.rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @lam x₁ x₂ t₁ t₂ L _ ih =>
    have hstep := ih (freshVar L) (freshVar_notMem L)
    simp only [Term.swapVar_def, Term.perm_isPure_iff] at hstep
    simpa using hstep
  | cut _ _ _ _ _ => simp

/-- $\alpha$-equivalence preserves well-formedness of $\lambda_R$-terms. -/
theorem isRTerm_iff {t u : Term} (h : AlphaEq t u) : t.IsRTerm ↔ u.IsRTerm := by
  induction h with
  | var x => exact Iff.rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @lam x₁ x₂ t₁ t₂ L _ ih =>
    have hstep := ih (freshVar L) (freshVar_notMem L)
    simp only [Term.swapVar_def, Term.perm_isRTerm_iff] at hstep
    simpa using hstep
  | @cut k x₁ x₂ t₁ t₂ u₁ u₂ L _ hu ih₁ ih₂ =>
    have hstep := ih₁ (freshVar L) (freshVar_notMem L)
    simp only [Term.swapVar_def, Term.perm_isRTerm_iff] at hstep
    cases k with
    | esub => simp [hstep, ih₂]
    | dist => simp [hstep, ih₂, hu.isLam_eq]

/-- $\alpha$-equivalent terms have identical variable levels for every variable. -/
theorem level_eq {t u : Term} (h : AlphaEq t u) (z : ℕ) : t.level z = u.level z := by
  induction h generalizing z with
  | var y => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @lam x₁ x₂ t₁ t₂ L _ ih =>
    let S := L ∪ {z} ∪ t₁.fv ∪ t₂.fv
    let w := freshVar S
    have hw : w ∉ S := freshVar_notMem S
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hw
    have hlv := ih w hw.1.1.1 z
    have hzw : z ≠ w := Ne.symm hw.1.1.2
    simp only [Term.level_lam]
    rw [← Term.level_swapVar_of_ne hzw hw.1.2, hlv, Term.level_swapVar_of_ne hzw hw.2]
  | @cut k x₁ x₂ t₁ t₂ u₁ u₂ L _ hu ih₁ ih₂ =>
    let S := L ∪ {z} ∪ t₁.fv ∪ t₂.fv
    let w := freshVar S
    have hw : w ∉ S := freshVar_notMem S
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hw
    have hlv_z := ih₁ w hw.1.1.1 z
    have hlv_w := ih₁ w hw.1.1.1 w
    rw [Term.level_swapVar_right, Term.level_swapVar_right] at hlv_w
    have hzw : z ≠ w := Ne.symm hw.1.1.2
    have hbody : (if z = x₁ then 0 else t₁.level z) = if z = x₂ then 0 else t₂.level z := by
      rw [← Term.level_swapVar_of_ne hzw hw.1.2, hlv_z, Term.level_swapVar_of_ne hzw hw.2]
    simp only [Term.level_cut, hu.fv_eq, hbody, hlv_w, ih₂ z]

end AlphaEq

/-- The setoid on raw terms induced by cofinite $\alpha$-equivalence. -/
def alphaSetoid : Setoid Term :=
  ⟨AlphaEq, AlphaEq.equivalence⟩

theorem alphaSetoid_def : alphaSetoid = ⟨AlphaEq, AlphaEq.equivalence⟩ := by rfl

@[simp] theorem alphaSetoid_r (t u : Term) : alphaSetoid.r t u ↔ AlphaEq t u := Iff.rfl

/-- Raw $\lambda_R$-terms quotiented by $\alpha$-equivalence. -/
public abbrev AlphaTerm : Type :=
  Quotient alphaSetoid

/-! ### Capture-avoiding substitution and unfolding properties -/

namespace Term

private theorem fv_swapVar_erase {x z : ℕ} {t : Term} (hz : z ∉ t.fv) :
    (t.swapVar x z).fv.erase z = t.fv.erase x := by
  ext y
  by_cases hyz : y = z
  · subst hyz; simp [hz]
  · simp [hyz, mem_fv_swapVar_iff hyz hz]

private theorem fv_subst_union (x : ℕ) (A B U : Finset ℕ) :
    (if x ∈ A then A.erase x ∪ U else A) ∪ (if x ∈ B then B.erase x ∪ U else B) =
    if x ∈ A ∪ B then (A ∪ B).erase x ∪ U else A ∪ B := by
  ext v
  by_cases hvx : v = x
  · subst hvx
    by_cases hxA : v ∈ A <;> by_cases hxB : v ∈ B <;> simp [hxA, hxB]
  · by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, hvx] <;> tauto

/-- Free variables of a capture-avoiding substitution `subst x u t`. -/
theorem fv_subst (x : ℕ) (u t : Term) :
    (subst x u t).fv = if x ∈ t.fv then t.fv.erase x ∪ u.fv else t.fv := by
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | var y =>
      rw [subst_var]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, Ne.symm hyx]
    | app t₁ t₂ =>
      simp only [size_app] at hn
      rw [subst_app, fv_app, ih t₁.size (by omega) t₁ rfl, ih t₂.size (by omega) t₂ rfl, fv_app]
      exact fv_subst_union x t₁.fv t₂.fv u.fv
    | lam y body =>
      simp only [size_lam] at hn
      rw [subst_lam_eq_fresh]
      by_cases hyx : y = x
      · subst hyx; simp
      · have hxy : x ≠ y := Ne.symm hyx
        by_cases hyu : y ∈ u.fv
        · simp only [hyx, hyu, ↓reduceIte]
          set z := freshVar (({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv)
          have hz : z ∉ ({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv := freshVar_notMem _
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          have hih := ih (body.swapVar y z).size (by rw [swapVar_size]; omega)
            (body.swapVar y z) rfl
          have hmem : x ∈ (body.swapVar y z).fv ↔ x ∈ body.fv := by
            rw [mem_fv_swapVar_iff (Ne.symm hz.1.1.1) hz.1.2]; simp [hxy]
          simp only [fv_lam, hih, hmem, Finset.mem_erase, hxy, ne_eq, not_false_eq_true, true_and]
          by_cases hxbody : x ∈ body.fv
          · simp only [hxbody, ↓reduceIte]
            rw [Finset.erase_union_distrib, Finset.erase_right_comm, fv_swapVar_erase hz.1.2,
              Finset.erase_eq_of_notMem hz.2, Finset.erase_right_comm]
          · simp only [hxbody, ↓reduceIte]
            exact fv_swapVar_erase hz.1.2
        · simp only [hyx, hyu, ↓reduceIte]
          have hih := ih body.size (by omega) body rfl
          simp only [fv_lam, hih, Finset.mem_erase, hxy, ne_eq, not_false_eq_true, true_and]
          by_cases hxbody : x ∈ body.fv
          · simp only [hxbody, ↓reduceIte]
            rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hyu, Finset.erase_right_comm]
          · simp [hxbody]
    | cut k body y s =>
      simp only [size_cut] at hn
      have ihs := ih s.size (by omega) s rfl
      rw [subst_cut_eq_fresh]
      by_cases hyx : y = x
      · subst y
        simp only [↓reduceIte, fv_cut, ihs]
        have hnot : x ∉ body.fv.erase x := Finset.notMem_erase x body.fv
        simpa [hnot] using fv_subst_union x (body.fv.erase x) s.fv u.fv
      · have hxy : x ≠ y := Ne.symm hyx
        by_cases hyu : y ∈ u.fv
        · simp only [hyx, hyu, ↓reduceIte]
          set z := freshVar (({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv)
          have hz : z ∉ ({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv := freshVar_notMem _
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          have hih := ih (body.swapVar y z).size (by rw [swapVar_size]; omega)
            (body.swapVar y z) rfl
          have hmem : x ∈ (body.swapVar y z).fv ↔ x ∈ body.fv.erase y :=
            mem_fv_swapVar_iff (Ne.symm hz.1.1.1) hz.1.2
          have hbody : (subst x u (body.swapVar y z)).fv.erase z =
              if x ∈ body.fv.erase y then (body.fv.erase y).erase x ∪ u.fv
              else body.fv.erase y := by
            simp only [hih, hmem]
            by_cases hxbody : x ∈ body.fv.erase y
            · simp only [hxbody, ↓reduceIte]
              rw [Finset.erase_union_distrib, Finset.erase_right_comm, fv_swapVar_erase hz.1.2,
                Finset.erase_eq_of_notMem hz.2]
            · simp only [hxbody, ↓reduceIte]
              exact fv_swapVar_erase hz.1.2
          simp only [fv_cut, hbody, ihs]
          exact fv_subst_union x (body.fv.erase y) s.fv u.fv
        · simp only [hyx, hyu, ↓reduceIte]
          have hih := ih body.size (by omega) body rfl
          have hbody : (subst x u body).fv.erase y =
              if x ∈ body.fv.erase y then (body.fv.erase y).erase x ∪ u.fv
              else body.fv.erase y := by
            rw [hih]
            simp only [Finset.mem_erase, hxy, ne_eq, not_false_eq_true, true_and]
            by_cases hxbody : x ∈ body.fv
            · simp only [hxbody, ↓reduceIte]
              rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hyu,
                Finset.erase_right_comm]
            · simp [hxbody]
          simp only [fv_cut, hbody, ihs]
          exact fv_subst_union x (body.fv.erase y) s.fv u.fv

/-- Substituting for a variable not free in `t` yields a term $\alpha$-equivalent to `t`. -/
theorem subst_of_notMem_fv {x : ℕ} {u t : Term} (hx : x ∉ t.fv) : AlphaEq (subst x u t) t := by
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | var y =>
      simp only [fv_var, Finset.mem_singleton] at hx
      rw [subst_var_ne (Ne.symm hx)]
      exact .var y
    | app t₁ t₂ =>
      simp only [size_app] at hn
      simp only [fv_app, Finset.mem_union, not_or] at hx
      rw [subst_app]
      exact .app (ih t₁.size (by omega) hx.1 rfl) (ih t₂.size (by omega) hx.2 rfl)
    | lam y body =>
      simp only [size_lam] at hn
      simp only [fv_lam, Finset.mem_erase, not_and] at hx
      rw [subst_lam_eq_fresh]
      by_cases hyx : y = x
      · simp [hyx, AlphaEq.refl]
      · have hxbody : x ∉ body.fv := hx (Ne.symm hyx)
        by_cases hyu : y ∈ u.fv
        · simp only [hyx, hyu, ↓reduceIte]
          let S := ({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv
          let z := freshVar S
          have hz : z ∉ S := freshVar_notMem S
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          have hxswap : x ∉ (body.swapVar y z).fv := by
            rw [mem_fv_swapVar_iff (Ne.symm hz.1.1.1) hz.1.2]; simp [hxbody]
          have hstep := ih (body.swapVar y z).size (by rw [swapVar_size]; omega) hxswap rfl
          exact (AlphaEq.lam_congr hstep).trans (AlphaEq.lam_swap y z body (Or.inr hz.1.2)).symm
        · simp only [hyx, hyu, ↓reduceIte]
          exact AlphaEq.lam_congr (ih body.size (by omega) hxbody rfl)
    | cut k body y s =>
      simp only [size_cut] at hn
      simp only [fv_cut, Finset.mem_union, Finset.mem_erase, not_or, not_and] at hx
      have ihs := ih s.size (by omega) hx.2 rfl
      rw [subst_cut_eq_fresh]
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte]
        exact AlphaEq.cut_congr (.refl body) ihs
      · have hxbody : x ∉ body.fv := hx.1 (Ne.symm hyx)
        by_cases hyu : y ∈ u.fv
        · simp only [hyx, hyu, ↓reduceIte]
          let S := ({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv
          let z := freshVar S
          have hz : z ∉ S := freshVar_notMem S
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          have hxswap : x ∉ (body.swapVar y z).fv := by
            rw [mem_fv_swapVar_iff (Ne.symm hz.1.1.1) hz.1.2]; simp [hxbody]
          have hstep := ih (body.swapVar y z).size (by rw [swapVar_size]; omega) hxswap rfl
          exact (AlphaEq.cut_congr hstep ihs).trans
            (AlphaEq.cut_swap k y z body s (Or.inr hz.1.2)).symm
        · simp only [hyx, hyu, ↓reduceIte]
          exact AlphaEq.cut_congr (ih body.size (by omega) hxbody rfl) ihs

/-- Substituting a variable for itself leaves a term unchanged up to $\alpha$-equivalence. -/
theorem subst_var_eq_self (x : ℕ) (t : Term) : AlphaEq (subst x (.var x) t) t := by
  have heq : subst x (.var x) t = t := by
    induction t with
    | var y =>
      rw [subst_var]
      split_ifs with h
      · subst h; rfl
      · rfl
    | app t₁ t₂ ih₁ ih₂ => rw [subst_app, ih₁, ih₂]
    | lam y body ih =>
      by_cases hyx : y = x
      · subst hyx; exact subst_lam_eq y (.var y) body
      · rw [subst_lam_of_notMem hyx (by simp [hyx]), ih]
    | cut k body y s ih₁ ih₂ =>
      by_cases hyx : y = x
      · subst hyx; rw [subst_cut_eq, ih₂]
      · rw [subst_cut_of_notMem hyx (by simp [hyx]), ih₁, ih₂]
  rw [heq]
  exact AlphaEq.refl t

private theorem isLam_subst_of_isLam {x : ℕ} {u t : Term} (h : t.isLam = true) :
    (subst x u t).isLam = true := by
  rcases (isLam_eq_true_iff t).mp h with ⟨y, body, rfl⟩
  rw [subst_lam_eq_fresh]
  split_ifs <;> simp

/-- Substituting a well-formed $\lambda_R$-term into a well-formed $\lambda_R$-term yields a
well-formed $\lambda_R$-term. -/
theorem isRTerm_subst {x : ℕ} {u t : Term} (ht : t.IsRTerm) (hu : u.IsRTerm) :
    (subst x u t).IsRTerm := by
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | var y =>
      rw [subst_var]
      split_ifs
      · exact hu
      · simp
    | app t₁ t₂ =>
      simp only [size_app] at hn
      rcases (isRTerm_app_iff t₁ t₂).mp ht with ⟨ht₁, ht₂⟩
      rw [subst_app, isRTerm_app_iff]
      exact ⟨ih t₁.size (by omega) ht₁ rfl, ih t₂.size (by omega) ht₂ rfl⟩
    | lam y body =>
      simp only [size_lam] at hn
      have hbody : body.IsRTerm := (isRTerm_lam_iff y body).mp ht
      rw [subst_lam_eq_fresh]
      split_ifs with h₁ h₂
      · exact ht
      · dsimp only
        rw [isRTerm_lam_iff]
        refine ih (body.swapVar y _).size (by rw [swapVar_size]; omega) ?_ rfl
        rw [swapVar_def, perm_isRTerm_iff]
        exact hbody
      · rw [isRTerm_lam_iff]
        exact ih body.size (by omega) hbody rfl
    | cut k body y s =>
      simp only [size_cut] at hn
      cases k with
      | esub =>
        rcases (isRTerm_esub_iff body y s).mp ht with ⟨hbody, hs⟩
        have ihs := ih s.size (by omega) hs rfl
        rw [subst_cut_eq_fresh]
        split_ifs with h₁ h₂
        · exact (isRTerm_esub_iff body y _).mpr ⟨hbody, ihs⟩
        · dsimp only
          refine (isRTerm_esub_iff _ _ _).mpr ⟨?_, ihs⟩
          refine ih (body.swapVar y _).size (by rw [swapVar_size]; omega) ?_ rfl
          rw [swapVar_def, perm_isRTerm_iff]
          exact hbody
        · exact (isRTerm_esub_iff _ _ _).mpr ⟨ih body.size (by omega) hbody rfl, ihs⟩
      | dist =>
        rcases (isRTerm_dist_iff body y s).mp ht with ⟨hbody, hs, hslam⟩
        have ihs := ih s.size (by omega) hs rfl
        have hslam' := isLam_subst_of_isLam (x := x) (u := u) hslam
        rw [subst_cut_eq_fresh]
        split_ifs with h₁ h₂
        · exact (isRTerm_dist_iff body y _).mpr ⟨hbody, ihs, hslam'⟩
        · dsimp only
          refine (isRTerm_dist_iff _ _ _).mpr ⟨?_, ihs, hslam'⟩
          refine ih (body.swapVar y _).size (by rw [swapVar_size]; omega) ?_ rfl
          rw [swapVar_def, perm_isRTerm_iff]
          exact hbody
        · exact (isRTerm_dist_iff _ _ _).mpr ⟨ih body.size (by omega) hbody rfl, ihs, hslam'⟩

private theorem alphaEq_subst_perm_congr :
    ∀ n : ℕ, ∀ (π : Equiv.Perm ℕ) (x : ℕ) (u₁ u₂ t₁ t₂ : Term),
      t₁.size = n → AlphaEq (t₁.perm π) t₂ → AlphaEq (u₁.perm π) u₂ →
      AlphaEq ((subst x u₁ t₁).perm π) (subst (π x) u₂ t₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hlam_fresh :
        ∀ (x y w : ℕ) (u body : Term),
          body.size < n → w ∉ ({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv →
          AlphaEq (subst x u (.lam y body)) (.lam w (subst x u (body.swapVar y w))) := by
      intro x y w u body hsz hw
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hwx : w ≠ x := hw.1.1.1
      have hwy : w ≠ y := hw.1.1.2
      have hwbody : w ∉ body.fv := hw.1.2
      have hwu : w ∉ u.fv := hw.2
      rw [subst_lam_eq_fresh]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        have hxswap : y ∉ (body.swapVar y w).fv := by
          rw [mem_fv_swapVar_iff (Ne.symm hwy) hwbody]; simp
        exact (AlphaEq.lam_swap y w body (Or.inr hwbody)).trans
          (AlphaEq.lam_congr (subst_of_notMem_fv hxswap).symm)
      · by_cases hyu : y ∈ u.fv
        · simp only [hyx, hyu, ↓reduceIte]
          let S := ({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv
          let z := freshVar S
          have hz : z ∉ S := freshVar_notMem S
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          have hw_not_sub : w = z ∨ w ∉ (subst x u (body.swapVar y z)).fv := by
            by_cases hwz : w = z
            · exact Or.inl hwz
            · right
              rw [fv_subst]
              have hw_not_swap : w ∉ (body.swapVar y z).fv := by
                rw [mem_fv_swapVar_iff hwz hz.1.2]; simp [hwbody]
              split_ifs <;> simp [hw_not_swap, hwu]
          refine (AlphaEq.lam_swap z w (subst x u (body.swapVar y z)) hw_not_sub).trans ?_
          refine AlphaEq.lam_congr ?_
          rw [swapVar_def]
          have hswap_x : Equiv.swap z w x = x :=
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hz.1.1.1) (Ne.symm hwx)
          have hstep := ih (body.swapVar y z).size (by rw [swapVar_size]; exact hsz)
            (Equiv.swap z w) x u u (body.swapVar y z) (body.swapVar y w) rfl
            (by
              rw [← swapVar_def]
              exact (AlphaEq.swapVar_comp_eq_swapVar (Or.inr hz.1.2) hwbody).symm)
            (by rw [← swapVar_def]; exact AlphaEq.swapVar_of_notMem_fv hz.2 hwu)
          rwa [hswap_x] at hstep
        · simp only [hyx, hyu, ↓reduceIte]
          have hw_not_sub : w ∉ (subst x u body).fv := by
            rw [fv_subst]; split_ifs <;> simp [hwbody, hwu]
          refine (AlphaEq.lam_swap y w (subst x u body) (Or.inr hw_not_sub)).trans ?_
          refine AlphaEq.lam_congr ?_
          rw [swapVar_def]
          have hswap_x : Equiv.swap y w x = x :=
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hyx) (Ne.symm hwx)
          have hstep := ih body.size hsz (Equiv.swap y w) x u u body (body.swapVar y w) rfl
            (by rw [← swapVar_def]; exact .refl _)
            (by rw [← swapVar_def]; exact AlphaEq.swapVar_of_notMem_fv hyu hwu)
          rwa [hswap_x] at hstep
    have hcut_fresh :
        ∀ (k : CutKind) (x y w : ℕ) (u body s : Term),
          body.size < n → w ∉ ({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv →
          AlphaEq (subst x u (.cut k body y s))
            (.cut k (subst x u (body.swapVar y w)) w (subst x u s)) := by
      intro k x y w u body s hsz hw
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hwx : w ≠ x := hw.1.1.1
      have hwy : w ≠ y := hw.1.1.2
      have hwbody : w ∉ body.fv := hw.1.2
      have hwu : w ∉ u.fv := hw.2
      rw [subst_cut_eq_fresh]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        have hxswap : y ∉ (body.swapVar y w).fv := by
          rw [mem_fv_swapVar_iff (Ne.symm hwy) hwbody]; simp
        exact (AlphaEq.cut_swap k y w body (subst y u s) (Or.inr hwbody)).trans
          (AlphaEq.cut_congr (subst_of_notMem_fv hxswap).symm (.refl _))
      · by_cases hyu : y ∈ u.fv
        · simp only [hyx, hyu, ↓reduceIte]
          let S := ({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv
          let z := freshVar S
          have hz : z ∉ S := freshVar_notMem S
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          have hw_not_sub : w = z ∨ w ∉ (subst x u (body.swapVar y z)).fv := by
            by_cases hwz : w = z
            · exact Or.inl hwz
            · right
              rw [fv_subst]
              have hw_not_swap : w ∉ (body.swapVar y z).fv := by
                rw [mem_fv_swapVar_iff hwz hz.1.2]; simp [hwbody]
              split_ifs <;> simp [hw_not_swap, hwu]
          refine (AlphaEq.cut_swap k z w (subst x u (body.swapVar y z)) (subst x u s)
            hw_not_sub).trans ?_
          refine AlphaEq.cut_congr ?_ (.refl _)
          rw [swapVar_def]
          have hswap_x : Equiv.swap z w x = x :=
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hz.1.1.1) (Ne.symm hwx)
          have hstep := ih (body.swapVar y z).size (by rw [swapVar_size]; exact hsz)
            (Equiv.swap z w) x u u (body.swapVar y z) (body.swapVar y w) rfl
            (by
              rw [← swapVar_def]
              exact (AlphaEq.swapVar_comp_eq_swapVar (Or.inr hz.1.2) hwbody).symm)
            (by rw [← swapVar_def]; exact AlphaEq.swapVar_of_notMem_fv hz.2 hwu)
          rwa [hswap_x] at hstep
        · simp only [hyx, hyu, ↓reduceIte]
          have hw_not_sub : w ∉ (subst x u body).fv := by
            rw [fv_subst]; split_ifs <;> simp [hwbody, hwu]
          refine (AlphaEq.cut_swap k y w (subst x u body) (subst x u s)
            (Or.inr hw_not_sub)).trans ?_
          refine AlphaEq.cut_congr ?_ (.refl _)
          rw [swapVar_def]
          have hswap_x : Equiv.swap y w x = x :=
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hyx) (Ne.symm hwx)
          have hstep := ih body.size hsz (Equiv.swap y w) x u u body (body.swapVar y w) rfl
            (by rw [← swapVar_def]; exact .refl _)
            (by rw [← swapVar_def]; exact AlphaEq.swapVar_of_notMem_fv hyu hwu)
          rwa [hswap_x] at hstep
    intro π x u₁ u₂ t₁ t₂ hn ht hu
    cases t₁ with
    | var y =>
      simp only [perm_var] at ht
      cases ht
      rw [subst_var, subst_var]
      by_cases hyx : y = x
      · subst hyx; simpa using hu
      · have hne : π y ≠ π x := fun h => hyx (π.injective h)
        simp [hyx, hne, AlphaEq.refl]
    | app a₁ b₁ =>
      simp only [size_app] at hn
      simp only [perm_app] at ht
      cases ht with
      | app ha hb =>
        rw [subst_app, perm_app, subst_app]
        exact .app
          (ih a₁.size (by omega) π x u₁ u₂ a₁ _ rfl ha hu)
          (ih b₁.size (by omega) π x u₁ u₂ b₁ _ rfl hb hu)
    | lam y₁ body₁ =>
      simp only [size_lam] at hn
      simp only [perm_lam] at ht
      cases ht with
      | @lam _ y₂ _ body₂ L hbody =>
        have hsz₁ : body₁.size < n := by omega
        have hsz₂ : body₂.size < n := by
          have hsz_eq := (hbody (freshVar L) (freshVar_notMem L)).size_eq
          simp only [swapVar_size, perm_size] at hsz_eq
          omega
        let S := L ∪ {π x, π y₁, y₂} ∪ (body₁.perm π).fv ∪ body₂.fv ∪ (u₁.perm π).fv ∪ u₂.fv
        let w₂ := freshVar S
        have hw₂ : w₂ ∉ S := freshVar_notMem S
        simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₂
        let w₁ := π.symm w₂
        have hw₁ : w₁ ∉ ({x, y₁} : Finset ℕ) ∪ body₁.fv ∪ u₁.fv := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · intro h; exact hw₂.1.1.1.1.2.1 (by simpa [w₁] using congrArg π h)
          · intro h; exact hw₂.1.1.1.1.2.2.1 (by simpa [w₁] using congrArg π h)
          · intro h; exact hw₂.1.1.1.2 (by simpa [w₁] using h)
          · intro h; exact hw₂.1.2 (by simpa [w₁] using h)
        have hw₂' : w₂ ∉ ({π x, y₂} : Finset ℕ) ∪ body₂.fv ∪ u₂.fv := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨⟨⟨hw₂.1.1.1.1.2.1, hw₂.1.1.1.1.2.2.2⟩, hw₂.1.1.2⟩, hw₂.2⟩
        have hL := (hlam_fresh x y₁ w₁ u₁ body₁ hsz₁ hw₁).perm π
        simp only [perm_lam, w₁, Equiv.apply_symm_apply] at hL
        have hR := hlam_fresh (π x) y₂ w₂ u₂ body₂ hsz₂ hw₂'
        have hmid := ih (body₁.swapVar y₁ w₁).size (by rw [swapVar_size]; exact hsz₁)
          π x u₁ u₂ (body₁.swapVar y₁ w₁) (body₂.swapVar y₂ w₂) rfl
          (by rw [perm_swap_eq, Equiv.apply_symm_apply]; exact hbody w₂ hw₂.1.1.1.1.1) hu
        exact (hL.trans (AlphaEq.lam_congr hmid)).trans hR.symm
    | cut k body₁ y₁ s₁ =>
      simp only [size_cut] at hn
      simp only [perm_cut] at ht
      cases ht with
      | @cut _ _ y₂ _ body₂ _ s₂ L hbody hs =>
        have hsz₁ : body₁.size < n := by omega
        have hsz₂ : body₂.size < n := by
          have hsz_eq := (hbody (freshVar L) (freshVar_notMem L)).size_eq
          simp only [swapVar_size, perm_size] at hsz_eq
          omega
        let S := L ∪ {π x, π y₁, y₂} ∪ (body₁.perm π).fv ∪ body₂.fv ∪ (u₁.perm π).fv ∪ u₂.fv
        let w₂ := freshVar S
        have hw₂ : w₂ ∉ S := freshVar_notMem S
        simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₂
        let w₁ := π.symm w₂
        have hw₁ : w₁ ∉ ({x, y₁} : Finset ℕ) ∪ body₁.fv ∪ u₁.fv := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · intro h; exact hw₂.1.1.1.1.2.1 (by simpa [w₁] using congrArg π h)
          · intro h; exact hw₂.1.1.1.1.2.2.1 (by simpa [w₁] using congrArg π h)
          · intro h; exact hw₂.1.1.1.2 (by simpa [w₁] using h)
          · intro h; exact hw₂.1.2 (by simpa [w₁] using h)
        have hw₂' : w₂ ∉ ({π x, y₂} : Finset ℕ) ∪ body₂.fv ∪ u₂.fv := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨⟨⟨hw₂.1.1.1.1.2.1, hw₂.1.1.1.1.2.2.2⟩, hw₂.1.1.2⟩, hw₂.2⟩
        have hL := (hcut_fresh k x y₁ w₁ u₁ body₁ s₁ hsz₁ hw₁).perm π
        simp only [perm_cut, w₁, Equiv.apply_symm_apply] at hL
        have hR := hcut_fresh k (π x) y₂ w₂ u₂ body₂ s₂ hsz₂ hw₂'
        have hmid_body := ih (body₁.swapVar y₁ w₁).size (by rw [swapVar_size]; exact hsz₁)
          π x u₁ u₂ (body₁.swapVar y₁ w₁) (body₂.swapVar y₂ w₂) rfl
          (by rw [perm_swap_eq, Equiv.apply_symm_apply]; exact hbody w₂ hw₂.1.1.1.1.1) hu
        have hmid_s := ih s₁.size (by omega) π x u₁ u₂ s₁ s₂ rfl hs hu
        exact (hL.trans (AlphaEq.cut_congr hmid_body hmid_s)).trans hR.symm

/-- Permutations commute with capture-avoiding substitution up to $\alpha$-equivalence. -/
theorem alphaEq_perm_subst (π : Equiv.Perm ℕ) (x : ℕ) (u t : Term) :
    AlphaEq ((subst x u t).perm π) (subst (π x) (u.perm π) (t.perm π)) :=
  alphaEq_subst_perm_congr t.size π x u (u.perm π) t (t.perm π) rfl (.refl _) (.refl _)

end Term

/-- Capture-avoiding substitution respects $\alpha$-equivalence in both arguments. -/
theorem AlphaEq.subst_congr {x : ℕ} {u₁ u₂ t₁ t₂ : Term}
    (ht : AlphaEq t₁ t₂) (hu : AlphaEq u₁ u₂) :
    AlphaEq (Term.subst x u₁ t₁) (Term.subst x u₂ t₂) := by
  have h := Term.alphaEq_subst_perm_congr t₁.size 1 x u₁ u₂ t₁ t₂ rfl
    (by simpa using ht) (by simpa using hu)
  simpa using h

namespace Term

/-- Substituting into an abstraction after renaming its binder to a fresh variable `w`. -/
theorem alphaEq_subst_lam_of_fresh {x y w : ℕ} {u body : Term}
    (hw : w ∉ ({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv) :
    AlphaEq (subst x u (.lam y body)) (.lam w (subst x u (body.swapVar y w))) := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  have h2 := (AlphaEq.lam_swap y w body (Or.inr hw.1.2)).subst_congr (x := x) (.refl u)
  rwa [subst_lam_of_notMem hw.1.1.1 hw.2] at h2

/-- Substituting into an explicit cut after renaming its binder to a fresh variable `w`. -/
theorem alphaEq_subst_cut_of_fresh {k : CutKind} {x y w : ℕ} {u body s : Term}
    (hw : w ∉ ({x, y} : Finset ℕ) ∪ body.fv ∪ u.fv) :
    AlphaEq (subst x u (.cut k body y s))
      (.cut k (subst x u (body.swapVar y w)) w (subst x u s)) := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  have h2 := (AlphaEq.cut_swap k y w body s (Or.inr hw.1.2)).subst_congr (x := x) (.refl u)
  rwa [subst_cut_of_notMem hw.1.1.1 hw.2] at h2

/-- Substitution lemma: sequential capture-avoiding substitutions commute up to
$\alpha$-equivalence when `x ≠ y` and `x ∉ v.fv`. -/
theorem alphaEq_subst_comm {x y : ℕ} {u v t : Term} (hxy : x ≠ y) (hx : x ∉ v.fv) :
    AlphaEq (subst y v (subst x u t)) (subst x (subst y v u) (subst y v t)) := by
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | var z =>
      by_cases hzx : z = x
      · subst hzx
        rw [subst_var_self, subst_var_ne hxy, subst_var_self]
        exact .refl _
      · by_cases hzy : z = y
        · subst hzy
          rw [subst_var_ne (Ne.symm hxy), subst_var_self]
          exact (subst_of_notMem_fv hx).symm
        · rw [subst_var_ne hzx, subst_var_ne hzy, subst_var_ne hzx]
          exact .var z
    | app t₁ t₂ =>
      simp only [size_app] at hn
      rw [subst_app, subst_app, subst_app, subst_app]
      exact .app (ih t₁.size (by omega) rfl) (ih t₂.size (by omega) rfl)
    | lam z body =>
      simp only [size_lam] at hn
      let S := ({x, y, z} : Finset ℕ) ∪ body.fv ∪ u.fv ∪ v.fv
      let w := freshVar S
      have hw : w ∉ S := freshVar_notMem S
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hwx : w ≠ x := hw.1.1.1.1
      have hwy : w ≠ y := hw.1.1.1.2.1
      have hwz : w ≠ z := hw.1.1.1.2.2
      have hwbody : w ∉ body.fv := hw.1.1.2
      have hwu : w ∉ u.fv := hw.1.2
      have hwv : w ∉ v.fv := hw.2
      have hw_uv : w ∉ (subst y v u).fv := by
        rw [fv_subst]; split_ifs <;> simp [hwu, hwv]
      have hL : AlphaEq (subst y v (subst x u (.lam z body)))
          (.lam w (subst y v (subst x u (body.swapVar z w)))) := by
        have h1 : AlphaEq (subst x u (.lam z body)) (.lam w (subst x u (body.swapVar z w))) :=
          alphaEq_subst_lam_of_fresh (by simp [hwx, hwz, hwbody, hwu])
        have h2 := h1.subst_congr (x := y) (.refl v)
        rwa [subst_lam_of_notMem hwy hwv] at h2
      have hR : AlphaEq (subst x (subst y v u) (subst y v (.lam z body)))
          (.lam w (subst x (subst y v u) (subst y v (body.swapVar z w)))) := by
        have h1 : AlphaEq (subst y v (.lam z body)) (.lam w (subst y v (body.swapVar z w))) :=
          alphaEq_subst_lam_of_fresh (by simp [hwy, hwz, hwbody, hwv])
        have h2 := h1.subst_congr (x := x) (.refl (subst y v u))
        rwa [subst_lam_of_notMem hwx hw_uv] at h2
      have hmid := ih (body.swapVar z w).size (by rw [swapVar_size]; omega)
        (t := body.swapVar z w) rfl
      exact (hL.trans (AlphaEq.lam_congr hmid)).trans hR.symm
    | cut k body z s =>
      simp only [size_cut] at hn
      let S := ({x, y, z} : Finset ℕ) ∪ body.fv ∪ u.fv ∪ v.fv
      let w := freshVar S
      have hw : w ∉ S := freshVar_notMem S
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hwx : w ≠ x := hw.1.1.1.1
      have hwy : w ≠ y := hw.1.1.1.2.1
      have hwz : w ≠ z := hw.1.1.1.2.2
      have hwbody : w ∉ body.fv := hw.1.1.2
      have hwu : w ∉ u.fv := hw.1.2
      have hwv : w ∉ v.fv := hw.2
      have hw_uv : w ∉ (subst y v u).fv := by
        rw [fv_subst]; split_ifs <;> simp [hwu, hwv]
      have hL : AlphaEq (subst y v (subst x u (.cut k body z s)))
          (.cut k (subst y v (subst x u (body.swapVar z w))) w (subst y v (subst x u s))) := by
        have h1 : AlphaEq (subst x u (.cut k body z s))
            (.cut k (subst x u (body.swapVar z w)) w (subst x u s)) :=
          alphaEq_subst_cut_of_fresh (by simp [hwx, hwz, hwbody, hwu])
        have h2 := h1.subst_congr (x := y) (.refl v)
        rwa [subst_cut_of_notMem hwy hwv] at h2
      have hR : AlphaEq (subst x (subst y v u) (subst y v (.cut k body z s)))
          (.cut k (subst x (subst y v u) (subst y v (body.swapVar z w))) w
            (subst x (subst y v u) (subst y v s))) := by
        have h1 : AlphaEq (subst y v (.cut k body z s))
            (.cut k (subst y v (body.swapVar z w)) w (subst y v s)) :=
          alphaEq_subst_cut_of_fresh (by simp [hwy, hwz, hwbody, hwv])
        have h2 := h1.subst_congr (x := x) (.refl (subst y v u))
        rwa [subst_cut_of_notMem hwx hw_uv] at h2
      have hmid_body :=
        ih (body.swapVar z w).size (by rw [swapVar_size]; omega) (t := body.swapVar z w) rfl
      have hmid_s := ih s.size (by omega) (t := s) rfl
      exact (hL.trans (AlphaEq.cut_congr hmid_body hmid_s)).trans hR.symm

/-- Renaming a substituted variable `x` to a fresh variable `z ∉ t.fv` via `swapVar` preserves
the result of substitution up to $\alpha$-equivalence. -/
theorem alphaEq_subst_swapVar {x z : ℕ} {u t : Term} (hz : z ∉ t.fv) :
    AlphaEq (subst z u (t.swapVar x z)) (subst x u t) := by
  induction hn : t.size using Nat.strong_induction_on generalizing x z t with
  | _ n ih =>
    cases t with
    | var y =>
      simp only [fv_var, Finset.mem_singleton] at hz
      rw [swapVar_def, perm_var]
      by_cases hyx : y = x
      · subst hyx
        rw [Equiv.swap_apply_left, subst_var_self, subst_var_self]
        exact .refl u
      · rw [Equiv.swap_apply_of_ne_of_ne hyx (Ne.symm hz), subst_var_ne (Ne.symm hz),
          subst_var_ne hyx]
        exact .var y
    | app t₁ t₂ =>
      simp only [size_app] at hn
      simp only [fv_app, Finset.mem_union, not_or] at hz
      rw [swapVar_def, perm_app, ← swapVar_def, ← swapVar_def, subst_app, subst_app]
      exact .app (ih t₁.size (by omega) hz.1 rfl) (ih t₂.size (by omega) hz.2 rfl)
    | lam y body =>
      simp only [size_lam] at hn
      simp only [fv_lam, Finset.mem_erase, not_and] at hz
      let S := ({x, y, z} : Finset ℕ) ∪ body.fv ∪ u.fv
      let w := freshVar S
      have hw : w ∉ S := freshVar_notMem S
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hwx : w ≠ x := hw.1.1.1
      have hwy : w ≠ y := hw.1.1.2.1
      have hwz : w ≠ z := hw.1.1.2.2
      have hwbody : w ∉ body.fv := hw.1.2
      have hwu : w ∉ u.fv := hw.2
      have hswap_w : Equiv.swap x z w = w := Equiv.swap_apply_of_ne_of_ne hwx hwz
      have hw_swap_y : w ≠ Equiv.swap x z y := fun h => by
        have h' := congrArg (Equiv.swap x z) h
        simp only [hswap_w, Equiv.swap_apply_self] at h'
        exact hwy h'
      have hw_swap_body : w ∉ (body.swapVar x z).fv := by
        rw [swapVar_def, mem_fv_perm, Equiv.symm_swap, hswap_w]
        exact hwbody
      have hL : AlphaEq (subst z u ((Term.lam y body).swapVar x z))
          (.lam w (subst z u ((body.swapVar x z).swapVar (Equiv.swap x z y) w))) := by
        rw [swapVar_def, perm_lam, ← swapVar_def]
        exact alphaEq_subst_lam_of_fresh (by simp [hwz, hw_swap_y, hw_swap_body, hwu])
      have hR : AlphaEq (subst x u (.lam y body)) (.lam w (subst x u (body.swapVar y w))) :=
        alphaEq_subst_lam_of_fresh (by simp [hwx, hwy, hwbody, hwu])
      have hperm_eq :
          (body.swapVar x z).swapVar (Equiv.swap x z y) w = (body.swapVar y w).swapVar x z := by
        have h := perm_swap_eq (Equiv.swap x z) y w body
        rw [hswap_w, ← swapVar_def, ← swapVar_def] at h
        exact h.symm
      have hz_swap : z ∉ (body.swapVar y w).fv := by
        rw [mem_fv_swapVar_iff (Ne.symm hwz) hwbody, Finset.mem_erase]
        exact fun h => hz h.1 h.2
      rw [hperm_eq] at hL
      have hmid := ih (body.swapVar y w).size (by rw [swapVar_size]; omega) (x := x) hz_swap rfl
      exact (hL.trans (AlphaEq.lam_congr hmid)).trans hR.symm
    | cut k body y s =>
      simp only [size_cut] at hn
      simp only [fv_cut, Finset.mem_union, Finset.mem_erase, not_or, not_and] at hz
      let S := ({x, y, z} : Finset ℕ) ∪ body.fv ∪ u.fv
      let w := freshVar S
      have hw : w ∉ S := freshVar_notMem S
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hwx : w ≠ x := hw.1.1.1
      have hwy : w ≠ y := hw.1.1.2.1
      have hwz : w ≠ z := hw.1.1.2.2
      have hwbody : w ∉ body.fv := hw.1.2
      have hwu : w ∉ u.fv := hw.2
      have hswap_w : Equiv.swap x z w = w := Equiv.swap_apply_of_ne_of_ne hwx hwz
      have hw_swap_y : w ≠ Equiv.swap x z y := fun h => by
        have h' := congrArg (Equiv.swap x z) h
        simp only [hswap_w, Equiv.swap_apply_self] at h'
        exact hwy h'
      have hw_swap_body : w ∉ (body.swapVar x z).fv := by
        rw [swapVar_def, mem_fv_perm, Equiv.symm_swap, hswap_w]
        exact hwbody
      have hL : AlphaEq (subst z u ((Term.cut k body y s).swapVar x z))
          (.cut k (subst z u ((body.swapVar x z).swapVar (Equiv.swap x z y) w)) w
            (subst z u (s.swapVar x z))) := by
        rw [swapVar_def, perm_cut, ← swapVar_def, ← swapVar_def]
        exact alphaEq_subst_cut_of_fresh (by simp [hwz, hw_swap_y, hw_swap_body, hwu])
      have hR : AlphaEq (subst x u (.cut k body y s))
          (.cut k (subst x u (body.swapVar y w)) w (subst x u s)) :=
        alphaEq_subst_cut_of_fresh (by simp [hwx, hwy, hwbody, hwu])
      have hperm_eq :
          (body.swapVar x z).swapVar (Equiv.swap x z y) w = (body.swapVar y w).swapVar x z := by
        have h := perm_swap_eq (Equiv.swap x z) y w body
        rw [hswap_w, ← swapVar_def, ← swapVar_def] at h
        exact h.symm
      have hz_swap : z ∉ (body.swapVar y w).fv := by
        rw [mem_fv_swapVar_iff (Ne.symm hwz) hwbody, Finset.mem_erase]
        exact fun h => hz.1 h.1 h.2
      rw [hperm_eq] at hL
      have hmid_body :=
        ih (body.swapVar y w).size (by rw [swapVar_size]; omega) (x := x) hz_swap rfl
      have hmid_s := ih s.size (by omega) (x := x) hz.2 rfl
      exact (hL.trans (AlphaEq.cut_congr hmid_body hmid_s)).trans hR.symm

/-- Permutations commute with cut unfolding up to $\alpha$-equivalence. -/
theorem alphaEq_perm_unfold (π : Equiv.Perm ℕ) (t : Term) :
    AlphaEq (t.unfold.perm π) (t.perm π).unfold := by
  induction t with
  | var x =>
    simp only [unfold_var, perm_var]
    exact .var (π x)
  | lam x body ih =>
    simp only [unfold_lam, perm_lam]
    exact AlphaEq.lam_congr ih
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [unfold_app, perm_app]
    exact .app ih₁ ih₂
  | cut k body x u ih₁ ih₂ =>
    simp only [unfold_cut, perm_cut]
    exact (alphaEq_perm_subst π x u.unfold body.unfold).trans (ih₁.subst_congr ih₂)

end Term

/-- Cut unfolding respects $\alpha$-equivalence. -/
theorem AlphaEq.unfold_congr {t u : Term} (h : AlphaEq t u) : AlphaEq t.unfold u.unfold := by
  induction h with
  | var x =>
    simp only [Term.unfold_var]
    exact .var x
  | app _ _ ih₁ ih₂ =>
    simp only [Term.unfold_app]
    exact .app ih₁ ih₂
  | @lam x₁ x₂ t₁ t₂ L _ ih =>
    simp only [Term.unfold_lam]
    refine .lam L fun z hz => ?_
    have h1 := Term.alphaEq_perm_unfold (Equiv.swap x₁ z) t₁
    have h2 := Term.alphaEq_perm_unfold (Equiv.swap x₂ z) t₂
    rw [← Term.swapVar_def, ← Term.swapVar_def] at h1 h2
    exact (h1.trans (ih z hz)).trans h2.symm
  | @cut k x₁ x₂ t₁ t₂ u₁ u₂ L _ _ ih₁ ih₂ =>
    simp only [Term.unfold_cut]
    let S := L ∪ t₁.unfold.fv ∪ t₂.unfold.fv
    let z := freshVar S
    have hz : z ∉ S := freshVar_notMem S
    simp only [S, Finset.mem_union, not_or] at hz
    have h1 := (Term.alphaEq_subst_swapVar (x := x₁) (u := u₁.unfold) hz.1.2).symm
    have hp1 := Term.alphaEq_perm_unfold (Equiv.swap x₁ z) t₁
    have hp2 := Term.alphaEq_perm_unfold (Equiv.swap x₂ z) t₂
    rw [← Term.swapVar_def, ← Term.swapVar_def] at hp1 hp2
    have hmid := (hp1.trans (ih₁ z hz.1.1)).trans hp2.symm
    have h2 := hmid.subst_congr (x := z) ih₂
    have h3 := Term.alphaEq_subst_swapVar (x := x₂) (u := u₂.unfold) hz.2
    exact (h1.trans h2).trans h3

namespace AlphaTerm

/-- Cut unfolding lifted to $\alpha$-equivalence classes of terms. -/
def unfold : AlphaTerm → AlphaTerm :=
  Quotient.map (sa := alphaSetoid) (sb := alphaSetoid) Term.unfold
    fun _ _ h => (alphaSetoid_r _ _).mpr (AlphaEq.unfold_congr ((alphaSetoid_r _ _).mp h))

theorem unfold_def :
    unfold = Quotient.map (sa := alphaSetoid) (sb := alphaSetoid) Term.unfold
      (fun _ _ h => (alphaSetoid_r _ _).mpr (AlphaEq.unfold_congr ((alphaSetoid_r _ _).mp h))) :=
  by rfl

@[simp] theorem unfold_mk (t : Term) :
    unfold (Quotient.mk alphaSetoid t) = Quotient.mk alphaSetoid t.unfold := by rfl

end AlphaTerm

/-! ### Context structural lemmas -/

namespace Ctx

private theorem mem_fv_apply_var_of_notMem_capturedVars {C : Ctx} {x : ℕ}
    (hx : x ∉ C.capturedVars) : x ∈ (C.apply (.var x)).fv := by
  induction C with
  | hole => simp
  | lam y C ih =>
    simp only [capturedVars_lam, Finset.mem_insert, not_or] at hx
    simp [hx.1, ih hx.2]
  | appL C t ih =>
    simp only [capturedVars_appL] at hx
    simp [ih hx]
  | appR t C ih =>
    simp only [capturedVars_appR] at hx
    simp [ih hx]
  | esubL C y t ih =>
    simp only [capturedVars_esubL, Finset.mem_insert, not_or] at hx
    simp [hx.1, ih hx.2]
  | distL C y z u ih =>
    simp only [capturedVars_distL, Finset.mem_insert, not_or] at hx
    simp [hx.1, ih hx.2]
  | esubR t y C ih =>
    simp only [capturedVars_esubR] at hx
    simp [ih hx]
  | distR t y z C ih =>
    simp only [capturedVars_distR, Finset.mem_insert, not_or] at hx
    simp [hx.1, ih hx.2]

/-- If a term context `C` does not capture `x`, then the hole level `C.level` is bounded above by
the level of `x` in `C.apply (.var x)`. -/
theorem level_le_level_var (C : Ctx) {x : ℕ} (hx : C.NoCapture (.var x)) :
    C.level ≤ (C.apply (.var x)).level x := by
  have hcap : x ∉ C.capturedVars := by
    simpa [noCapture_def] using hx
  clear hx
  induction C with
  | hole => simp
  | lam y C ih =>
    simp only [capturedVars_lam, Finset.mem_insert, not_or] at hcap
    simp [hcap.1, ih hcap.2]
  | appL C t ih =>
    simp only [capturedVars_appL] at hcap
    simp only [level_appL, apply_appL, Term.level_app]
    exact le_trans (ih hcap) (le_max_left _ _)
  | appR t C ih =>
    simp only [capturedVars_appR] at hcap
    simp only [level_appR, apply_appR, Term.level_app]
    exact le_trans (ih hcap) (le_max_right _ _)
  | esubL C y t ih =>
    simp only [capturedVars_esubL, Finset.mem_insert, not_or] at hcap
    simp only [level_esubL, apply_esubL, Term.level_cut, hcap.1, ↓reduceIte]
    split_ifs
    · exact le_trans (ih hcap.2) (le_max_left _ _)
    · exact ih hcap.2
  | distL C y z u ih =>
    simp only [capturedVars_distL, Finset.mem_insert, not_or] at hcap
    simp only [level_distL, apply_distL, Term.level_cut, hcap.1, ↓reduceIte]
    split_ifs
    · exact le_trans (ih hcap.2) (le_max_left _ _)
    · exact ih hcap.2
  | esubR t y C ih =>
    simp only [capturedVars_esubR] at hcap
    have hmem : x ∈ (C.apply (.var x)).fv := mem_fv_apply_var_of_notMem_capturedVars hcap
    simp only [level_esubR, apply_esubR, Term.level_cut, CutKind.isES_esub, hmem,
      not_true_eq_false, ↓reduceIte]
    have hle := ih hcap
    exact le_trans (by omega : t.level y + C.level + 1 ≤
      t.level y + (C.apply (.var x)).level x + 1) (le_max_right _ _)
  | distR t y z C ih =>
    simp only [capturedVars_distR, Finset.mem_insert, not_or] at hcap
    have hmem : x ∈ (Term.lam z (C.apply (.var x))).fv := by
      simp [hcap.1, mem_fv_apply_var_of_notMem_capturedVars hcap.2]
    simp only [level_distR, apply_distR, Term.level_cut, CutKind.isES_dist, hmem,
      not_true_eq_false, ↓reduceIte, Term.level_lam, hcap.1, add_zero]
    have hle := ih hcap.2
    exact le_trans (by omega : t.level y + C.level ≤
      t.level y + (C.apply (.var x)).level x) (le_max_right _ _)

end Ctx

namespace ListCtx

/-- Free variables of a term plugged into a list context. -/
theorem fv_apply (L : ListCtx) (t : Term) : (L.apply t).fv = (t.fv \ L.dom) ∪ L.fv := by
  induction L with
  | hole => simp
  | esub L x u ih =>
    simp only [apply_esub, Term.fv_cut, ih, dom_esub, fv_esub, Finset.erase_union_distrib,
      Finset.union_assoc]
    congr 1
    ext y
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto
  | dist L x y u ih =>
    simp only [apply_dist, Term.fv_cut, Term.fv_lam, ih, dom_dist, fv_dist,
      Finset.erase_union_distrib, Finset.union_assoc]
    congr 1
    ext z
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto

end ListCtx

end

end NodeReplication
