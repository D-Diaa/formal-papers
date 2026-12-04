module

public import PaperLib.Computability.LambdaCalculus.CallByValue
public import Mathlib.Logic.Relation

/-!
# Untyped Call-by-Value Lambda Calculus: Substitution and Operational Semantics

This module extends `PaperLib.Computability.LambdaCalculus.CallByValue` with capture-avoiding
substitution, left-to-right small-step call-by-value ($\mathrm{CBV}$) reduction, eager normal
forms, convergence, divergence, unique evaluation-context decomposition, determinism,
$\alpha$-invariance, permutation equivariance, and canonical convergent/divergent examples.

## Main declarations

- `LambdaCalculus.CBV.Term.subst`: capture-avoiding substitution defined by well-founded recursion
  on `Term.size`, with unfolding equations, free-variable upper bound (`Term.fv_subst_subset`),
  vacuous substitution (`Term.subst_notMem_fv_alpha`), $\alpha$-congruence
  (`Term.EquivAlpha.subst`, `Term.EquivAlpha.subst_lam`), and permutation equivariance
  (`Term.subst_perm_alpha`).
- `LambdaCalculus.CBV.Step`, `LambdaCalculus.CBV.Steps`: one-step and multi-step left-to-right
  call-by-value $\beta_v$-reduction.
- `LambdaCalculus.CBV.Term.IsStuck`, `LambdaCalculus.CBV.Term.IsEnf`,
  `LambdaCalculus.CBV.ConvergesTo`, `LambdaCalculus.CBV.Diverges`: stuck terms, eager normal forms,
  convergence, and divergence.
- `LambdaCalculus.CBV.Term.decomp_cases`, `LambdaCalculus.CBV.EvalCtx.plug_app_val_unique`,
  `LambdaCalculus.CBV.Step.deterministic`, `LambdaCalculus.CBV.ConvergesTo.deterministic`,
  `LambdaCalculus.CBV.diverges_iff_not_exists_convergesTo`: unique evaluation-context
  decomposition, determinism of evaluation, and convergence/divergence dichotomy.
- `LambdaCalculus.CBV.Step.alpha_step`, `LambdaCalculus.CBV.Steps.alpha_steps`,
  `LambdaCalculus.CBV.ConvergesTo.alpha`, `LambdaCalculus.CBV.Diverges.alpha`,
  `LambdaCalculus.CBV.Step.perm`, `LambdaCalculus.CBV.ConvergesTo.perm`,
  `LambdaCalculus.CBV.Diverges.perm`: $\alpha$-invariance and permutation equivariance of
  operational semantics.
- `LambdaCalculus.CBV.idTerm`, `LambdaCalculus.CBV.convergesTo_id_app`,
  `LambdaCalculus.CBV.selfApp`, `LambdaCalculus.CBV.omega`, `LambdaCalculus.CBV.omega_diverges`:
  canonical convergent and divergent examples.

All proofs use only standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace LambdaCalculus.CBV

universe u

variable {Var : Type u}

private theorem perm_mul_swap [DecidableEq Var] (π : Equiv.Perm Var) (x z : Var) :
    π * Equiv.swap x z = Equiv.swap (π x) (π z) * π := by
  ext y
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs with h₁ h₂ <;> simp_all

/-! ### Capture-Avoiding Substitution -/

/-- Capture-avoiding substitution `M.subst x N` (replacing free occurrences of `x` in `M` by `N`),
defined by well-founded recursion on `M.size`. -/
noncomputable def Term.subst [DecidableEq Var] [Infinite Var] (M : Term Var) (x : Var)
    (N : Term Var) : Term Var :=
  match M with
  | .var y => if y = x then N else .var y
  | .app M₁ M₂ => .app (M₁.subst x N) (M₂.subst x N)
  | .lam y body =>
    if y = x then
      .lam y body
    else if y ∉ N.fv then
      .lam y (body.subst x N)
    else
      let z := Classical.choose
        (Infinite.exists_notMem_finset ({x, y} ∪ N.fv ∪ body.fv))
      .lam z ((body.perm (Equiv.swap y z)).subst x N)
termination_by M.size
decreasing_by all_goals (simp only [Term.size_app, Term.size_lam, Term.size_perm]; omega)

/-- Substituting for a variable in the same variable yields the replacement term. -/
@[simp]
theorem Term.subst_var_self [DecidableEq Var] [Infinite Var] (x : Var) (N : Term Var) :
    (Term.var x).subst x N = N := by rw [Term.subst.eq_def]; simp

/-- Substituting for a variable in a distinct variable leaves it unchanged. -/
@[simp]
theorem Term.subst_var_ne [DecidableEq Var] [Infinite Var] {x y : Var} (h : y ≠ x)
    (N : Term Var) : (Term.var y).subst x N = .var y := by rw [Term.subst.eq_def]; simp [h]

/-- Substitution distributes over application. -/
@[simp]
theorem Term.subst_app [DecidableEq Var] [Infinite Var] (x : Var) (N M₁ M₂ : Term Var) :
    (Term.app M₁ M₂).subst x N = .app (M₁.subst x N) (M₂.subst x N) := by rw [Term.subst.eq_def]

/-- Substitution under a binder for the same variable leaves the abstraction unchanged. -/
@[simp]
theorem Term.subst_lam_self [DecidableEq Var] [Infinite Var] (x : Var) (N body : Term Var) :
    (Term.lam x body).subst x N = .lam x body := by rw [Term.subst.eq_def]; simp

/-- Substitution under a binder that is neither `x` nor free in `N` pushes straight under the
binder. -/
@[simp]
theorem Term.subst_lam_notMem_fv [DecidableEq Var] [Infinite Var] {x y : Var} {N body : Term Var}
    (hyx : y ≠ x) (hyN : y ∉ N.fv) :
    (Term.lam y body).subst x N = .lam y (body.subst x N) := by
  rw [Term.subst.eq_def]; simp [hyx, hyN]

/-- Unfolding equation for capture-avoiding substitution under a binder occurring free in `N`. -/
theorem Term.subst_lam_mem_fv [DecidableEq Var] [Infinite Var] {x y : Var} {N body : Term Var}
    (hyx : y ≠ x) (hyN : y ∈ N.fv) :
    (Term.lam y body).subst x N =
      let z := Classical.choose (Infinite.exists_notMem_finset ({x, y} ∪ N.fv ∪ body.fv))
      .lam z ((body.perm (Equiv.swap y z)).subst x N) := by
  rw [Term.subst.eq_def]; simp [hyx, hyN]

/-- Free variables of `M.subst x N` are contained in `(M.fv.erase x) ∪ N.fv`. -/
theorem Term.fv_subst_subset [DecidableEq Var] [Infinite Var] (x : Var) (N M : Term Var) :
    (M.subst x N).fv ⊆ M.fv.erase x ∪ N.fv := by
  suffices ∀ n (M : Term Var), M.size ≤ n → (M.subst x N).fv ⊆ M.fv.erase x ∪ N.fv from
    this M.size M le_rfl
  intro n
  induction n with
  | zero => intro M hM; exact absurd hM (Nat.not_le_of_lt M.size_pos)
  | succ n ih =>
    intro M hM
    cases M with
    | var y =>
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    | app M₁ M₂ =>
      simp only [Term.size_app] at hM
      rw [Term.subst_app, Term.fv_app, Term.fv_app]
      have h₁ := ih M₁ (by omega)
      have h₂ := ih M₂ (by omega)
      intro v hv
      simp only [Finset.mem_union, Finset.mem_erase] at hv ⊢
      rcases hv with hv | hv
      · have := h₁ hv; simp only [Finset.mem_union, Finset.mem_erase] at this; tauto
      · have := h₂ hv; simp only [Finset.mem_union, Finset.mem_erase] at this; tauto
    | lam y body =>
      simp only [Term.size_lam] at hM
      by_cases hyx : y = x
      · subst hyx; rw [Term.subst_lam_self]
        intro v hv; rw [Term.fv_lam] at hv
        exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, by rw [Term.fv_lam]; exact hv⟩)
      · by_cases hyN : y ∉ N.fv
        · rw [Term.subst_lam_notMem_fv hyx hyN]
          have hsub := ih body (by omega)
          intro v hv
          simp only [Term.fv_lam, Finset.mem_erase] at hv
          have := hsub hv.2
          simp only [Finset.mem_union, Finset.mem_erase, Term.fv_lam] at this ⊢; tauto
        · rw [Term.subst.eq_def]; simp only [hyx, ↓reduceIte, hyN]
          set z := Classical.choose (Infinite.exists_notMem_finset ({x, y} ∪ N.fv ∪ body.fv))
          have hz : z ∉ ({x, y} ∪ N.fv ∪ body.fv) :=
            Classical.choose_spec (Infinite.exists_notMem_finset ({x, y} ∪ N.fv ∪ body.fv))
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          rcases hz with ⟨⟨⟨hzx, hzy⟩, hzN⟩, hzbody⟩
          have hsub := ih (body.perm (Equiv.swap y z)) (by rw [Term.size_perm]; omega)
          intro v hv
          simp only [Term.fv_lam, Finset.mem_erase] at hv
          have := hsub hv.2
          simp only [Finset.mem_union, Finset.mem_erase, Term.fv_lam] at this ⊢
          rcases this with ⟨hvx, hvperm⟩ | hvN
          · left
            rw [Term.mem_fv_perm_iff, Equiv.symm_swap] at hvperm
            have hvy : v ≠ y := fun h => by
              subst h; rw [Equiv.swap_apply_left] at hvperm; exact hzbody hvperm
            rw [Equiv.swap_apply_of_ne_of_ne hvy hv.1] at hvperm
            exact ⟨hvx, hvy, hvperm⟩
          · exact Or.inr hvN

/-- Substituting for a variable that is not free in `M` yields an $\alpha$-equivalent term. -/
theorem Term.subst_notMem_fv_alpha [DecidableEq Var] [Infinite Var] {x : Var} {N M : Term Var}
    (hx : x ∉ M.fv) : (M.subst x N).EquivAlpha M := by
  suffices ∀ n (M : Term Var), M.size ≤ n → x ∉ M.fv → (M.subst x N).EquivAlpha M from
    this M.size M le_rfl hx
  intro n
  induction n with
  | zero => intro M hM _; exact absurd hM (Nat.not_le_of_lt M.size_pos)
  | succ n ih =>
    intro M hM hx
    cases M with
    | var y =>
      simp only [Term.fv_var, Finset.mem_singleton] at hx
      rw [Term.subst_var_ne (Ne.symm hx)]; exact .var y
    | app M₁ M₂ =>
      simp only [Term.size_app] at hM
      simp only [Term.fv_app, Finset.mem_union, not_or] at hx
      rw [Term.subst_app]; exact .app (ih M₁ (by omega) hx.1) (ih M₂ (by omega) hx.2)
    | lam y body =>
      simp only [Term.size_lam] at hM
      by_cases hyx : y = x
      · subst hyx; rw [Term.subst_lam_self]; exact .refl _
      · have hxbody : x ∉ body.fv := by
          simp only [Term.fv_lam, Finset.mem_erase, not_and] at hx; exact hx (Ne.symm hyx)
        by_cases hyN : y ∉ N.fv
        · rw [Term.subst_lam_notMem_fv hyx hyN]; exact .lam_congr (ih body (by omega) hxbody)
        · rw [Term.subst.eq_def]; simp only [hyx, ↓reduceIte, hyN]
          set z := Classical.choose (Infinite.exists_notMem_finset ({x, y} ∪ N.fv ∪ body.fv))
          have hz : z ∉ ({x, y} ∪ N.fv ∪ body.fv) :=
            Classical.choose_spec (Infinite.exists_notMem_finset ({x, y} ∪ N.fv ∪ body.fv))
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          rcases hz with ⟨⟨⟨hzx, _⟩, _⟩, hzbody⟩
          have hxperm : x ∉ (body.perm (Equiv.swap y z)).fv := by
            rw [Term.mem_fv_perm_iff, Equiv.symm_swap,
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hyx) (Ne.symm hzx)]
            exact hxbody
          have h1 := Term.EquivAlpha.lam_congr
            (x := z) (ih (body.perm (Equiv.swap y z)) (by rw [Term.size_perm]; omega) hxperm)
          exact h1.trans (Term.EquivAlpha.lam_swap y z body hzbody).symm

private theorem subst_alpha_and_perm_aux [DecidableEq Var] [Infinite Var] (n : ℕ) :
    (∀ (M₁ M₂ N₁ N₂ : Term Var) (x : Var), M₁.size ≤ n →
      M₁.EquivAlpha M₂ → N₁.EquivAlpha N₂ →
      (M₁.subst x N₁).EquivAlpha (M₂.subst x N₂)) ∧
    (∀ (M N : Term Var) (x : Var) (π : Equiv.Perm Var), M.size ≤ n →
      ((M.subst x N).perm π).EquivAlpha ((M.perm π).subst (π x) (N.perm π))) := by
  induction n with
  | zero =>
    constructor
    · intro M₁ _ _ _ _ hM _ _
      exact absurd hM (Nat.not_le_of_lt M₁.size_pos)
    · intro M _ _ _ hM
      exact absurd hM (Nat.not_le_of_lt M.size_pos)
  | succ n ih =>
    rcases ih with ⟨ihSubst, ihPerm⟩
    have hfreshPair : ∀ (body N : Term Var) (y x u₁ u₂ : Var),
        body.size ≤ n →
        u₁ ≠ x → u₁ ∉ N.fv → u₁ ∉ body.fv →
        u₂ ≠ x → u₂ ∉ N.fv → u₂ ∉ body.fv →
        (Term.lam u₁ ((body.perm (Equiv.swap y u₁)).subst x N)).EquivAlpha
          (Term.lam u₂ ((body.perm (Equiv.swap y u₂)).subst x N)) := by
      intro body N y x u₁ u₂ hsize hu₁x hu₁N hu₁b hu₂x hu₂N hu₂b
      by_cases hu : u₁ = u₂
      · subst hu
        exact .refl _
      · have hu₂fv : u₂ ∉ ((body.perm (Equiv.swap y u₁)).subst x N).fv := by
          intro hmem
          have hsub := Term.fv_subst_subset x N (body.perm (Equiv.swap y u₁)) hmem
          simp only [Finset.mem_union, Finset.mem_erase] at hsub
          rcases hsub with ⟨_, hperm⟩ | hN
          · rw [Term.mem_fv_perm_iff, Equiv.symm_swap] at hperm
            by_cases hu₂y : u₂ = y
            · subst hu₂y
              rw [Equiv.swap_apply_left] at hperm
              exact hu₁b hperm
            · rw [Equiv.swap_apply_of_ne_of_ne hu₂y (Ne.symm hu)] at hperm
              exact hu₂b hperm
          · exact hu₂N hN
        have hstep1 := Term.EquivAlpha.lam_swap u₁ u₂
          ((body.perm (Equiv.swap y u₁)).subst x N) hu₂fv
        have hstep2 := ihPerm (body.perm (Equiv.swap y u₁)) N x (Equiv.swap u₁ u₂)
          (by rw [Term.size_perm]; exact hsize)
        have hswapx : Equiv.swap u₁ u₂ x = x :=
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hu₁x) (Ne.symm hu₂x)
        rw [hswapx] at hstep2
        have hNα : (N.perm (Equiv.swap u₁ u₂)).EquivAlpha N :=
          Term.equivAlpha_perm_of_eqOn_fv N (Equiv.swap u₁ u₂) fun v hv =>
            Equiv.swap_apply_of_ne_of_ne (fun h => hu₁N (h ▸ hv)) (fun h => hu₂N (h ▸ hv))
        have hbodyα : ((body.perm (Equiv.swap y u₁)).perm (Equiv.swap u₁ u₂)).EquivAlpha
            (body.perm (Equiv.swap y u₂)) := by
          rw [Term.perm_mul]
          refine Term.equivAlpha_perm_congr body
            (Equiv.swap u₁ u₂ * Equiv.swap y u₁) (Equiv.swap y u₂) fun v hv => ?_
          by_cases hvy : v = y
          · subst hvy
            simp [Equiv.Perm.mul_apply]
          · have hvu₁ : v ≠ u₁ := fun h => hu₁b (h ▸ hv)
            have hvu₂ : v ≠ u₂ := fun h => hu₂b (h ▸ hv)
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hvy hvu₁,
              Equiv.swap_apply_of_ne_of_ne hvu₁ hvu₂, Equiv.swap_apply_of_ne_of_ne hvy hvu₂]
        have hstep3 := ihSubst ((body.perm (Equiv.swap y u₁)).perm (Equiv.swap u₁ u₂))
          (body.perm (Equiv.swap y u₂)) (N.perm (Equiv.swap u₁ u₂)) N x
          (by rw [Term.size_perm, Term.size_perm]; exact hsize) hbodyα hNα
        exact hstep1.trans (Term.EquivAlpha.lam_congr (hstep2.trans hstep3))
    have hlamAny : ∀ (y x z : Var) (body N : Term Var),
        body.size ≤ n →
        z ≠ x → z ∉ N.fv → z ∉ body.fv →
        ((Term.lam y body).subst x N).EquivAlpha
          (Term.lam z ((body.perm (Equiv.swap y z)).subst x N)) := by
      intro y x z body N hsize hzx hzN hzbody
      by_cases hyx : y = x
      · subst hyx
        rw [Term.subst_lam_self]
        have hswap := Term.EquivAlpha.lam_swap y z body hzbody
        have hxperm : y ∉ (body.perm (Equiv.swap y z)).fv := by
          rw [Term.mem_fv_perm_iff, Equiv.symm_swap, Equiv.swap_apply_left]
          exact hzbody
        exact hswap.trans (Term.EquivAlpha.lam_congr (Term.subst_notMem_fv_alpha hxperm).symm)
      · by_cases hyN : y ∉ N.fv
        · rw [Term.subst_lam_notMem_fv hyx hyN]
          by_cases hyz : y = z
          · subst hyz
            have hsw : Equiv.swap y y = (1 : Equiv.Perm Var) := Equiv.swap_self y
            rw [hsw, Term.perm_one]
            exact .refl _
          · have hzfv : z ∉ (body.subst x N).fv := by
              intro hmem
              have hsub := Term.fv_subst_subset x N body hmem
              simp only [Finset.mem_union, Finset.mem_erase] at hsub
              rcases hsub with ⟨_, hb⟩ | hN
              · exact hzbody hb
              · exact hzN hN
            have h1 := Term.EquivAlpha.lam_swap y z (body.subst x N) hzfv
            have h2 := ihPerm body N x (Equiv.swap y z) hsize
            have hswapx : Equiv.swap y z x = x :=
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hyx) (Ne.symm hzx)
            rw [hswapx] at h2
            have hNα : (N.perm (Equiv.swap y z)).EquivAlpha N :=
              Term.equivAlpha_perm_of_eqOn_fv N (Equiv.swap y z) fun v hv =>
                Equiv.swap_apply_of_ne_of_ne (fun h => hyN (h ▸ hv)) (fun h => hzN (h ▸ hv))
            have h3 := ihSubst (body.perm (Equiv.swap y z)) (body.perm (Equiv.swap y z))
              (N.perm (Equiv.swap y z)) N x (by rw [Term.size_perm]; exact hsize) (.refl _) hNα
            exact h1.trans (Term.EquivAlpha.lam_congr (h2.trans h3))
        · rw [Term.subst.eq_def]
          simp only [hyx, ↓reduceIte, hyN]
          set u := Classical.choose (Infinite.exists_notMem_finset ({x, y} ∪ N.fv ∪ body.fv))
          have hu : u ∉ ({x, y} ∪ N.fv ∪ body.fv) :=
            Classical.choose_spec (Infinite.exists_notMem_finset ({x, y} ∪ N.fv ∪ body.fv))
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          rcases hu with ⟨⟨⟨hux, _⟩, huN⟩, hubody⟩
          exact hfreshPair body N y x u z hsize hux huN hubody hzx hzN hzbody
    constructor
    · intro M₁ M₂ N₁ N₂ x hM hMα hNα
      cases hMα with
      | var y =>
        by_cases hyx : y = x
        · subst hyx
          simpa using hNα
        · simp [hyx, Term.EquivAlpha.refl]
      | app h₁ h₂ =>
        simp only [Term.size_app] at hM
        rw [Term.subst_app, Term.subst_app]
        exact .app (ihSubst _ _ _ _ x (by omega) h₁ hNα) (ihSubst _ _ _ _ x (by omega) h₂ hNα)
      | @lam y₁ y₂ body₁ body₂ L hbody =>
        simp only [Term.size_lam] at hM
        obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
          (L ∪ {x} ∪ N₁.fv ∪ N₂.fv ∪ body₁.fv ∪ body₂.fv)
        simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hz
        rcases hz with ⟨⟨⟨⟨⟨hzL, hzx⟩, hzN₁⟩, hzN₂⟩, hzb₁⟩, hzb₂⟩
        have h1 := hlamAny y₁ x z body₁ N₁ (by omega) hzx hzN₁ hzb₁
        have hsz2 : body₂.size ≤ n := by
          have := (hbody z hzL).size_eq
          simp only [Term.size_perm] at this
          omega
        have h2 := hlamAny y₂ x z body₂ N₂ hsz2 hzx hzN₂ hzb₂
        have h3 := ihSubst _ _ _ _ x (by rw [Term.size_perm]; omega) (hbody z hzL) hNα
        exact h1.trans ((Term.EquivAlpha.lam_congr h3).trans h2.symm)
    · intro M N x π hM
      cases M with
      | var y =>
        by_cases hyx : y = x
        · subst hyx
          simp [Term.EquivAlpha.refl]
        · have hπne : π y ≠ π x := fun h => hyx (π.injective h)
          simp [hyx, hπne, Term.EquivAlpha.refl]
      | app M₁ M₂ =>
        simp only [Term.size_app] at hM
        rw [Term.subst_app, Term.perm_app, Term.perm_app, Term.subst_app]
        exact .app (ihPerm M₁ N x π (by omega)) (ihPerm M₂ N x π (by omega))
      | lam y body =>
        simp only [Term.size_lam] at hM
        obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({x} ∪ N.fv ∪ body.fv)
        simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hz
        rcases hz with ⟨⟨hzx, hzN⟩, hzb⟩
        have h1 := (hlamAny y x z body N (by omega) hzx hzN hzb).perm π
        simp only [Term.perm_lam] at h1
        have h2 := ihPerm (body.perm (Equiv.swap y z)) N x π (by rw [Term.size_perm]; omega)
        have hconj : (body.perm (Equiv.swap y z)).perm π =
            (body.perm π).perm (Equiv.swap (π y) (π z)) := by
          rw [Term.perm_mul, Term.perm_mul, perm_mul_swap]
        rw [hconj] at h2
        have h3 := hlamAny (π y) (π x) (π z) (body.perm π) (N.perm π)
          (by rw [Term.size_perm]; omega)
          (fun h => hzx (π.injective h))
          (by simpa using hzN)
          (by simpa using hzb)
        rw [Term.perm_lam]
        exact h1.trans ((Term.EquivAlpha.lam_congr h2).trans h3.symm)

/-- Capture-avoiding substitution respects $\alpha$-equivalence in both arguments. -/
theorem Term.EquivAlpha.subst [DecidableEq Var] [Infinite Var] {M₁ M₂ N₁ N₂ : Term Var}
    (x : Var) (hM : M₁.EquivAlpha M₂) (hN : N₁.EquivAlpha N₂) :
    (M₁.subst x N₁).EquivAlpha (M₂.subst x N₂) :=
  (subst_alpha_and_perm_aux M₁.size).1 M₁ M₂ N₁ N₂ x le_rfl hM hN

/-- Capture-avoiding substitution is equivariant under variable permutations up to
$\alpha$-equivalence. -/
theorem Term.subst_perm_alpha [DecidableEq Var] [Infinite Var] (M N : Term Var) (x : Var)
    (π : Equiv.Perm Var) :
    ((M.subst x N).perm π).EquivAlpha ((M.perm π).subst (π x) (N.perm π)) :=
  (subst_alpha_and_perm_aux M.size).2 M N x π le_rfl

/-- Substituting under a $\lambda$-abstraction is $\alpha$-equivalent to renaming the binder to
any fresh variable and substituting inside the body. -/
theorem Term.subst_lam_alpha [DecidableEq Var] [Infinite Var] (y x z : Var) (body N : Term Var)
    (hzx : z ≠ x) (hzN : z ∉ N.fv) (hzbody : z ∉ body.fv) :
    ((Term.lam y body).subst x N).EquivAlpha
      (Term.lam z ((body.perm (Equiv.swap y z)).subst x N)) := by
  have hlam : (Term.lam y body).EquivAlpha (Term.lam z (body.perm (Equiv.swap y z))) :=
    Term.EquivAlpha.lam_swap y z body hzbody
  have h1 := Term.EquivAlpha.subst x hlam (.refl N)
  rw [Term.subst_lam_notMem_fv hzx hzN] at h1
  exact h1

/-- Swapping the substituted variable with a fresh variable yields an $\alpha$-equivalent
substitution result. -/
theorem Term.subst_swap_binder_alpha [DecidableEq Var] [Infinite Var] (x z : Var)
    (M N : Term Var) (hz : z ∉ M.fv) :
    ((M.perm (Equiv.swap x z)).subst z N).EquivAlpha (M.subst x N) := by
  suffices ∀ n (M : Term Var), M.size ≤ n → z ∉ M.fv →
      ((M.perm (Equiv.swap x z)).subst z N).EquivAlpha (M.subst x N) from
    this M.size M le_rfl hz
  intro n
  induction n with
  | zero =>
    intro M hM _
    exact absurd hM (Nat.not_le_of_lt M.size_pos)
  | succ n ih =>
    intro M hM hz
    cases M with
    | var y =>
      simp only [Term.fv_var, Finset.mem_singleton] at hz
      by_cases hyx : y = x
      · subst hyx
        simp [Term.EquivAlpha.refl]
      · simp [Equiv.swap_apply_of_ne_of_ne hyx (Ne.symm hz), hyx, Ne.symm hz,
          Term.EquivAlpha.refl]
    | app M₁ M₂ =>
      simp only [Term.size_app] at hM
      simp only [Term.fv_app, Finset.mem_union, not_or] at hz
      rw [Term.perm_app, Term.subst_app, Term.subst_app]
      exact .app (ih M₁ (by omega) hz.1) (ih M₂ (by omega) hz.2)
    | lam y body =>
      simp only [Term.size_lam] at hM
      simp only [Term.fv_lam, Finset.mem_erase, not_and] at hz
      obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset
        ({x, y, z} ∪ N.fv ∪ body.fv ∪ (body.perm (Equiv.swap x z)).fv)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      rcases hu with ⟨⟨⟨⟨hux, huy, huz⟩, huN⟩, hubody⟩, huperm⟩
      rw [Term.perm_lam]
      have hL := Term.subst_lam_alpha (Equiv.swap x z y) z u (body.perm (Equiv.swap x z)) N
        huz huN huperm
      have hR := Term.subst_lam_alpha y x u body N hux huN hubody
      have hconj : (body.perm (Equiv.swap x z)).perm (Equiv.swap (Equiv.swap x z y) u) =
          (body.perm (Equiv.swap y u)).perm (Equiv.swap x z) := by
        rw [Term.perm_mul, Term.perm_mul]
        have hswapu : Equiv.swap x z u = u := Equiv.swap_apply_of_ne_of_ne hux huz
        have hc := perm_mul_swap (Equiv.swap x z) y u
        rw [hswapu] at hc
        rw [hc]
      rw [hconj] at hL
      have hzperm : z ∉ (body.perm (Equiv.swap y u)).fv := by
        rw [Term.mem_fv_perm_iff, Equiv.symm_swap]
        by_cases hzy : z = y
        · subst hzy
          rw [Equiv.swap_apply_left]
          exact hubody
        · rw [Equiv.swap_apply_of_ne_of_ne hzy (Ne.symm huz)]
          exact hz hzy
      have hmid := ih (body.perm (Equiv.swap y u)) (by rw [Term.size_perm]; omega) hzperm
      exact hL.trans ((Term.EquivAlpha.lam_congr hmid).trans hR.symm)

/-- Substituting $\alpha$-equivalent arguments into $\alpha$-equivalent $\lambda$-abstractions
yields $\alpha$-equivalent results. -/
theorem Term.EquivAlpha.subst_lam [DecidableEq Var] [Infinite Var]
    {x₁ x₂ : Var} {body₁ body₂ N₁ N₂ : Term Var}
    (hlam : (Term.lam x₁ body₁).EquivAlpha (Term.lam x₂ body₂))
    (hN : N₁.EquivAlpha N₂) :
    (body₁.subst x₁ N₁).EquivAlpha (body₂.subst x₂ N₂) := by
  cases hlam with
  | lam L hbody =>
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (L ∪ body₁.fv ∪ body₂.fv)
    simp only [Finset.mem_union, not_or] at hz
    rcases hz with ⟨⟨hzL, hzb₁⟩, hzb₂⟩
    have h1 := (Term.subst_swap_binder_alpha x₁ z body₁ N₁ hzb₁).symm
    have h2 := Term.EquivAlpha.subst z (hbody z hzL) hN
    have h3 := Term.subst_swap_binder_alpha x₂ z body₂ N₂ hzb₂
    exact h1.trans (h2.trans h3)

/-! ### Call-by-Value Small-Step Operational Semantics -/

/-- One-step left-to-right call-by-value $\beta_v$-reduction. -/
inductive Step [DecidableEq Var] [Infinite Var] : Term Var → Term Var → Prop
  | beta (x : Var) (M : Term Var) (V : Val Var) :
      Step (.app (.lam x M) V.toTerm) (M.subst x V.toTerm)
  | ctx (E : EvalCtx Var) {M N : Term Var} :
      Step M N → Step (E.plug M) (E.plug N)

/-- Reflexive-transitive closure of call-by-value reduction ($\Rightarrow_v$). -/
def Steps [DecidableEq Var] [Infinite Var] : Term Var → Term Var → Prop :=
  Relation.ReflTransGen Step

/-- Unfolding equation for `Steps`. -/
theorem steps_def [DecidableEq Var] [Infinite Var] :
    (@Steps Var _ _) = Relation.ReflTransGen Step := by rfl

/-- Pointwise unfolding characterization of `Steps`. -/
theorem steps_iff [DecidableEq Var] [Infinite Var] (M N : Term Var) :
    Steps M N ↔ Relation.ReflTransGen Step M N := Iff.rfl

/-- Reflexivity of multi-step CBV reduction. -/
theorem Steps.refl [DecidableEq Var] [Infinite Var] (M : Term Var) : Steps M M :=
  Relation.ReflTransGen.refl

/-- A single CBV step induces a multi-step reduction. -/
theorem Steps.single [DecidableEq Var] [Infinite Var] {M N : Term Var} (h : Step M N) :
    Steps M N :=
  Relation.ReflTransGen.single h

/-- Transitivity of multi-step CBV reduction. -/
theorem Steps.trans [DecidableEq Var] [Infinite Var] {M₁ M₂ M₃ : Term Var}
    (h₁₂ : Steps M₁ M₂) (h₂₃ : Steps M₂ M₃) : Steps M₁ M₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Multi-step CBV reduction is congruent under evaluation contexts. -/
theorem Steps.ctx [DecidableEq Var] [Infinite Var] (E : EvalCtx Var) {M N : Term Var}
    (h : Steps M N) : Steps (E.plug M) (E.plug N) := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (Step.ctx E hstep)

/-- A term is stuck when it has the form $E[x\,V]$ for an evaluation context $E$, a free variable
$x$, and a value $V$. -/
def Term.IsStuck (M : Term Var) : Prop :=
  ∃ (E : EvalCtx Var) (x : Var) (V : Val Var), M = E.plug (.app (.var x) V.toTerm)

/-- Unfolding equation for `Term.IsStuck`. -/
theorem Term.isStuck_def (M : Term Var) :
    M.IsStuck ↔ ∃ (E : EvalCtx Var) (x : Var) (V : Val Var),
      M = E.plug (.app (.var x) V.toTerm) := Iff.rfl

/-- An eager normal form (ENF) is either a value or a stuck term. -/
def Term.IsEnf (M : Term Var) : Prop :=
  M.IsVal ∨ M.IsStuck

/-- Unfolding equation for `Term.IsEnf`. -/
theorem Term.isEnf_def (M : Term Var) : M.IsEnf ↔ M.IsVal ∨ M.IsStuck := Iff.rfl

/-- Every value is an eager normal form. -/
theorem Term.IsVal.isEnf {M : Term Var} (h : M.IsVal) : M.IsEnf := Or.inl h

/-- Every stuck term is an eager normal form. -/
theorem Term.IsStuck.isEnf {M : Term Var} (h : M.IsStuck) : M.IsEnf := Or.inr h

/-- Convergence of `M` to an eager normal form `M'` ($M \Downarrow M'$). -/
def ConvergesTo [DecidableEq Var] [Infinite Var] (M M' : Term Var) : Prop :=
  Steps M M' ∧ M'.IsEnf

/-- Unfolding equation for `ConvergesTo`. -/
theorem convergesTo_def [DecidableEq Var] [Infinite Var] (M M' : Term Var) :
    ConvergesTo M M' ↔ Steps M M' ∧ M'.IsEnf := Iff.rfl

/-- Every eager normal form converges to itself. -/
theorem ConvergesTo.of_isEnf [DecidableEq Var] [Infinite Var] {M : Term Var} (h : M.IsEnf) :
    ConvergesTo M M :=
  ⟨Steps.refl M, h⟩

/-- Divergence of `M` ($M \Uparrow$): every reduct can take another CBV step. -/
def Diverges [DecidableEq Var] [Infinite Var] (M : Term Var) : Prop :=
  ∀ M', Steps M M' → ∃ M'', Step M' M''

/-- Unfolding equation for `Diverges`. -/
theorem diverges_def [DecidableEq Var] [Infinite Var] (M : Term Var) :
    Diverges M ↔ ∀ M', Steps M M' → ∃ M'', Step M' M'' := Iff.rfl

/-! ### Unique Decomposition and Determinism -/

/-- Every untyped $\lambda$-term is either a value, a stuck call $E[x\,V]$, or a CBV $\beta_v$-redex
$E[(\lambda x.\,M)\,V]$. -/
theorem Term.decomp_cases (M : Term Var) :
    M.IsVal ∨
    (∃ (E : EvalCtx Var) (x : Var) (V : Val Var), M = E.plug (.app (.var x) V.toTerm)) ∨
    (∃ (E : EvalCtx Var) (x : Var) (body : Term Var) (V : Val Var),
      M = E.plug (.app (.lam x body) V.toTerm)) := by
  induction M with
  | var x => exact Or.inl (Term.isVal_var x)
  | lam x body _ => exact Or.inl (Term.isVal_lam x body)
  | app M₁ M₂ ih₁ ih₂ =>
    rcases ih₁ with hval₁ | ⟨E₁, x, V, rfl⟩ | ⟨E₁, x, body, V, rfl⟩
    · rcases (Term.isVal_def _).mp hval₁ with ⟨V₁, rfl⟩
      rcases ih₂ with hval₂ | ⟨E₂, x, V, rfl⟩ | ⟨E₂, x, body, V, rfl⟩
      · rcases (Term.isVal_def _).mp hval₂ with ⟨V₂, rfl⟩
        cases V₁ with
        | var x => exact Or.inr (Or.inl ⟨.hole, x, V₂, by simp⟩)
        | lam x body => exact Or.inr (Or.inr ⟨.hole, x, body, V₂, by simp⟩)
      · exact Or.inr (Or.inl ⟨.appR V₁ E₂, x, V, by simp⟩)
      · exact Or.inr (Or.inr ⟨.appR V₁ E₂, x, body, V, by simp⟩)
    · exact Or.inr (Or.inl ⟨.appL E₁ M₂, x, V, by simp⟩)
    · exact Or.inr (Or.inr ⟨.appL E₁ M₂, x, body, V, by simp⟩)

/-- An evaluation context produces a value only when it is the empty hole and the plugged term is
that value. -/
theorem EvalCtx.plug_val_eq {E : EvalCtx Var} {M : Term Var} {V : Val Var}
    (h : E.plug M = V.toTerm) : E = .hole ∧ M = V.toTerm := by
  cases E with
  | hole => exact ⟨rfl, by simpa using h⟩
  | appR W E' =>
    exfalso
    simp only [EvalCtx.plug_appR] at h
    exact Term.not_isVal_app W.toTerm (E'.plug M) ((Term.isVal_def _).mpr ⟨V, h⟩)
  | appL E' N =>
    exfalso
    simp only [EvalCtx.plug_appL] at h
    exact Term.not_isVal_app (E'.plug M) N ((Term.isVal_def _).mpr ⟨V, h⟩)

/-- Uniqueness of evaluation-context decomposition for any application of two values. -/
theorem EvalCtx.plug_app_val_unique {E₁ E₂ : EvalCtx Var} {V₁ W₁ V₂ W₂ : Val Var}
    (h : E₁.plug (.app V₁.toTerm W₁.toTerm) = E₂.plug (.app V₂.toTerm W₂.toTerm)) :
    E₁ = E₂ ∧ V₁ = V₂ ∧ W₁ = W₂ := by
  induction E₁ generalizing E₂ with
  | hole =>
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug_hole, Term.app.injEq, Val.toTerm_inj] at h
      exact ⟨rfl, h.1, h.2⟩
    | appR V E₂' =>
      simp only [EvalCtx.plug_hole, EvalCtx.plug_appR, Term.app.injEq] at h
      have ⟨_, hbad⟩ := EvalCtx.plug_val_eq h.2.symm
      exact absurd ((Term.isVal_def _).mpr ⟨W₁, hbad⟩) (Term.not_isVal_app _ _)
    | appL E₂' N =>
      simp only [EvalCtx.plug_hole, EvalCtx.plug_appL, Term.app.injEq] at h
      have ⟨_, hbad⟩ := EvalCtx.plug_val_eq h.1.symm
      exact absurd ((Term.isVal_def _).mpr ⟨V₁, hbad⟩) (Term.not_isVal_app _ _)
  | appR V E₁' ih =>
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug_appR, EvalCtx.plug_hole, Term.app.injEq] at h
      have ⟨_, hbad⟩ := EvalCtx.plug_val_eq h.2
      exact absurd ((Term.isVal_def _).mpr ⟨W₂, hbad⟩) (Term.not_isVal_app _ _)
    | appR V' E₂' =>
      simp only [EvalCtx.plug_appR, Term.app.injEq, Val.toTerm_inj] at h
      rcases ih h.2 with ⟨rfl, rfl, rfl⟩
      exact ⟨congrArg (EvalCtx.appR · E₁') h.1, rfl, rfl⟩
    | appL E₂' N =>
      simp only [EvalCtx.plug_appR, EvalCtx.plug_appL, Term.app.injEq] at h
      have ⟨_, hbad⟩ := EvalCtx.plug_val_eq h.1.symm
      exact absurd ((Term.isVal_def _).mpr ⟨V, hbad⟩) (Term.not_isVal_app _ _)
  | appL E₁' N ih =>
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug_appL, EvalCtx.plug_hole, Term.app.injEq] at h
      have ⟨_, hbad⟩ := EvalCtx.plug_val_eq h.1
      exact absurd ((Term.isVal_def _).mpr ⟨V₂, hbad⟩) (Term.not_isVal_app _ _)
    | appR V' E₂' =>
      simp only [EvalCtx.plug_appL, EvalCtx.plug_appR, Term.app.injEq] at h
      have ⟨_, hbad⟩ := EvalCtx.plug_val_eq h.1
      exact absurd ((Term.isVal_def _).mpr ⟨V', hbad⟩) (Term.not_isVal_app _ _)
    | appL E₂' N' =>
      simp only [EvalCtx.plug_appL, Term.app.injEq] at h
      rcases ih h.1 with ⟨rfl, rfl, rfl⟩
      exact ⟨congrArg (EvalCtx.appL E₁') h.2, rfl, rfl⟩

/-- Uniqueness of stuck-term decomposition $E[x\,V]$. -/
theorem EvalCtx.plug_stuck_unique {E₁ E₂ : EvalCtx Var} {x₁ x₂ : Var} {V₁ V₂ : Val Var}
    (h : E₁.plug (.app (.var x₁) V₁.toTerm) = E₂.plug (.app (.var x₂) V₂.toTerm)) :
    E₁ = E₂ ∧ x₁ = x₂ ∧ V₁ = V₂ := by
  have h' : E₁.plug (.app (Val.var x₁).toTerm V₁.toTerm) =
      E₂.plug (.app (Val.var x₂).toTerm V₂.toTerm) := by simpa using h
  rcases EvalCtx.plug_app_val_unique h' with ⟨rfl, hvar, rfl⟩
  cases hvar
  exact ⟨rfl, rfl, rfl⟩

/-- Uniqueness of redex decomposition $E[(\lambda x.\,M)\,V]$. -/
theorem EvalCtx.plug_redex_unique {E₁ E₂ : EvalCtx Var} {x₁ x₂ : Var} {M₁ M₂ : Term Var}
    {V₁ V₂ : Val Var}
    (h : E₁.plug (.app (.lam x₁ M₁) V₁.toTerm) = E₂.plug (.app (.lam x₂ M₂) V₂.toTerm)) :
    E₁ = E₂ ∧ x₁ = x₂ ∧ M₁ = M₂ ∧ V₁ = V₂ := by
  have h' : E₁.plug (.app (Val.lam x₁ M₁).toTerm V₁.toTerm) =
      E₂.plug (.app (Val.lam x₂ M₂).toTerm V₂.toTerm) := by simpa using h
  rcases EvalCtx.plug_app_val_unique h' with ⟨rfl, hlam, rfl⟩
  cases hlam
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A value is never a stuck term. -/
theorem Term.not_isStuck_of_isVal {M : Term Var} (hval : M.IsVal) : ¬ M.IsStuck := by
  rintro ⟨E, x, V, rfl⟩
  rcases (Term.isVal_def _).mp hval with ⟨W, hW⟩
  have ⟨_, hbad⟩ := EvalCtx.plug_val_eq hW
  exact Term.not_isVal_app (.var x) V.toTerm ((Term.isVal_def _).mpr ⟨W, hbad⟩)

/-- Characterization of a single CBV step as a unique redex contraction inside an evaluation
context. -/
theorem Step.exists_redex [DecidableEq Var] [Infinite Var] {M N : Term Var} (h : Step M N) :
    ∃ (E : EvalCtx Var) (x : Var) (body : Term Var) (V : Val Var),
      M = E.plug (.app (.lam x body) V.toTerm) ∧ N = E.plug (body.subst x V.toTerm) := by
  induction h with
  | beta x body V =>
    exact ⟨.hole, x, body, V, by simp, by simp⟩
  | ctx E _ ih =>
    rcases ih with ⟨E', x, body, V, rfl, rfl⟩
    exact ⟨E.comp E', x, body, V, by simp, by simp⟩

/-- Values cannot take a CBV step. -/
theorem Step.not_isVal [DecidableEq Var] [Infinite Var] {M N : Term Var}
    (hstep : Step M N) : ¬ M.IsVal := by
  rcases hstep.exists_redex with ⟨E, x, body, V, rfl, _⟩
  intro hval
  rcases (Term.isVal_def _).mp hval with ⟨W, hW⟩
  have ⟨_, hbad⟩ := EvalCtx.plug_val_eq hW
  exact Term.not_isVal_app _ _ ((Term.isVal_def _).mpr ⟨W, hbad⟩)

/-- Stuck terms cannot take a CBV step. -/
theorem Step.not_isStuck [DecidableEq Var] [Infinite Var] {M N : Term Var}
    (hstep : Step M N) : ¬ M.IsStuck := by
  rcases hstep.exists_redex with ⟨E₁, x₁, body, V₁, rfl, _⟩
  rintro ⟨E₂, x₂, V₂, heq⟩
  have h' : E₁.plug (.app (Val.lam x₁ body).toTerm V₁.toTerm) =
      E₂.plug (.app (Val.var x₂).toTerm V₂.toTerm) := by simpa using heq
  rcases EvalCtx.plug_app_val_unique h' with ⟨_, hbad, _⟩
  cases hbad

/-- Eager normal forms cannot take a CBV step. -/
theorem Step.not_isEnf [DecidableEq Var] [Infinite Var] {M N : Term Var}
    (hstep : Step M N) : ¬ M.IsEnf := by
  rintro (hval | hstuck)
  · exact hstep.not_isVal hval
  · exact hstep.not_isStuck hstuck

/-- One-step CBV reduction is deterministic. -/
theorem Step.deterministic [DecidableEq Var] [Infinite Var] {M N₁ N₂ : Term Var}
    (h₁ : Step M N₁) (h₂ : Step M N₂) : N₁ = N₂ := by
  rcases h₁.exists_redex with ⟨E₁, x₁, body₁, V₁, rfl, rfl⟩
  rcases h₂.exists_redex with ⟨E₂, x₂, body₂, V₂, heq, rfl⟩
  rcases EvalCtx.plug_redex_unique heq with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- An eager normal form reduces in zero or more steps only to itself. -/
theorem Steps.eq_of_isEnf [DecidableEq Var] [Infinite Var] {M N : Term Var}
    (h : Steps M N) (hM : M.IsEnf) : N = M := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ => exact absurd hM hstep.not_isEnf

/-- If `M` reduces to `M'` and converges to `N`, then `M'` also converges to `N`. -/
theorem ConvergesTo.of_steps_left [DecidableEq Var] [Infinite Var] {M M' N : Term Var}
    (hstep : Steps M M') (hconv : ConvergesTo M N) : ConvergesTo M' N := by
  induction hstep using Relation.ReflTransGen.head_induction_on with
  | refl => exact hconv
  | @head A B hAB _ ih =>
    apply ih
    rcases hconv with ⟨hAN, hN⟩
    cases hAN using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hN hAB.not_isEnf
    | head hAB' hB'N _ =>
      rw [Step.deterministic hAB hAB']
      exact ⟨hB'N, hN⟩

/-- Prepending multi-step reductions preserves convergence. -/
theorem ConvergesTo.prepend [DecidableEq Var] [Infinite Var] {M M' N : Term Var}
    (hstep : Steps M M') (hconv : ConvergesTo M' N) : ConvergesTo M N :=
  ⟨hstep.trans hconv.1, hconv.2⟩

/-- Convergence to an eager normal form is deterministic. -/
theorem ConvergesTo.deterministic [DecidableEq Var] [Infinite Var] {M N₁ N₂ : Term Var}
    (h₁ : ConvergesTo M N₁) (h₂ : ConvergesTo M N₂) : N₁ = N₂ := by
  have h := ConvergesTo.of_steps_left h₁.1 h₂
  exact (Steps.eq_of_isEnf h.1 h₁.2).symm

/-- A term diverges iff it does not converge to any eager normal form. -/
theorem diverges_iff_not_exists_convergesTo [DecidableEq Var] [Infinite Var] (M : Term Var) :
    Diverges M ↔ ¬ ∃ M', ConvergesTo M M' := by
  constructor
  · rintro hdiv ⟨M', hsteps, henf⟩
    rcases hdiv M' hsteps with ⟨M'', hstep⟩
    exact hstep.not_isEnf henf
  · intro hnot M' hsteps
    rcases Term.decomp_cases M' with hval | ⟨E, x, V, rfl⟩ | ⟨E, x, body, V, rfl⟩
    · exact absurd ⟨M', hsteps, hval.isEnf⟩ hnot
    · exact absurd ⟨_, hsteps, Term.IsStuck.isEnf ⟨E, x, V, rfl⟩⟩ hnot
    · exact ⟨E.plug (body.subst x V.toTerm), Step.ctx E (Step.beta x body V)⟩

/-- Multi-step reduction preserves divergence in both directions. -/
theorem diverges_iff_of_steps [DecidableEq Var] [Infinite Var] {M₁ M₂ : Term Var}
    (h : Steps M₁ M₂) : Diverges M₁ ↔ Diverges M₂ := by
  rw [diverges_iff_not_exists_convergesTo, diverges_iff_not_exists_convergesTo]
  constructor
  · rintro h₁ ⟨N, hconv⟩
    exact h₁ ⟨N, ConvergesTo.prepend h hconv⟩
  · rintro h₂ ⟨N, hconv⟩
    exact h₂ ⟨N, ConvergesTo.of_steps_left h hconv⟩

/-! ### $\alpha$-Invariance and Permutation Equivariance of Semantics -/

/-- One-step CBV reduction is simulated up to $\alpha$-equivalence. -/
theorem Step.alpha_step [DecidableEq Var] [Infinite Var] {M₁ M₂ N₁ : Term Var}
    (hα : M₁.EquivAlpha M₂) (hstep : Step M₁ N₁) :
    ∃ N₂, Step M₂ N₂ ∧ N₁.EquivAlpha N₂ := by
  rcases hstep.exists_redex with ⟨E₁, x₁, body₁, V₁, rfl, rfl⟩
  rcases EvalCtx.equivAlpha_plug_inv hα with ⟨E₂, R₂, rfl, hEα, hRα⟩
  cases hRα with
  | app hlam hV =>
    have hV₂ := hV.isVal_iff.mp (Term.isVal_toTerm V₁)
    rcases (Term.isVal_def _).mp hV₂ with ⟨V₂, rfl⟩
    cases hlam with
    | @lam _ x₂ _ body₂ L hbody =>
      refine ⟨E₂.plug (body₂.subst x₂ V₂.toTerm), Step.ctx E₂ (Step.beta x₂ body₂ V₂), ?_⟩
      exact hEα.plug (Term.EquivAlpha.subst_lam (.lam L hbody) hV)

/-- Multi-step CBV reduction is simulated up to $\alpha$-equivalence. -/
theorem Steps.alpha_steps [DecidableEq Var] [Infinite Var] {M₁ M₂ N₁ : Term Var}
    (hα : M₁.EquivAlpha M₂) (hsteps : Steps M₁ N₁) :
    ∃ N₂, Steps M₂ N₂ ∧ N₁.EquivAlpha N₂ := by
  induction hsteps generalizing M₂ with
  | refl => exact ⟨M₂, Steps.refl M₂, hα⟩
  | tail _ hstep ih =>
    rcases ih hα with ⟨B₂, hM₂B₂, hBα⟩
    rcases Step.alpha_step hBα hstep with ⟨C₂, hB₂C₂, hCα⟩
    exact ⟨C₂, Relation.ReflTransGen.tail hM₂B₂ hB₂C₂, hCα⟩

/-- $\alpha$-equivalence preserves stuckness. -/
theorem Term.EquivAlpha.isStuck_iff [DecidableEq Var] {M₁ M₂ : Term Var}
    (hα : M₁.EquivAlpha M₂) : M₁.IsStuck ↔ M₂.IsStuck := by
  constructor
  · rintro ⟨E₁, x, V₁, rfl⟩
    rcases EvalCtx.equivAlpha_plug_inv hα with ⟨E₂, R₂, rfl, _, hRα⟩
    cases hRα with
    | app hvar hV =>
      rw [Term.equivAlpha_var_left_iff] at hvar
      subst hvar
      rcases (Term.isVal_def _).mp (hV.isVal_iff.mp (Term.isVal_toTerm V₁)) with ⟨V₂, rfl⟩
      exact ⟨E₂, x, V₂, rfl⟩
  · rintro ⟨E₂, x, V₂, rfl⟩
    rcases EvalCtx.equivAlpha_plug_inv hα.symm with ⟨E₁, R₁, rfl, _, hRα⟩
    cases hRα with
    | app hvar hV =>
      rw [Term.equivAlpha_var_left_iff] at hvar
      subst hvar
      rcases (Term.isVal_def _).mp (hV.isVal_iff.mp (Term.isVal_toTerm V₂)) with ⟨V₁, rfl⟩
      exact ⟨E₁, x, V₁, rfl⟩

/-- $\alpha$-equivalence preserves eager normal forms. -/
theorem Term.EquivAlpha.isEnf_iff [DecidableEq Var] {M₁ M₂ : Term Var}
    (hα : M₁.EquivAlpha M₂) : M₁.IsEnf ↔ M₂.IsEnf := by
  rw [Term.isEnf_def, Term.isEnf_def, hα.isVal_iff, hα.isStuck_iff]

/-- Convergence is preserved up to $\alpha$-equivalence. -/
theorem ConvergesTo.alpha [DecidableEq Var] [Infinite Var] {M₁ M₂ N₁ : Term Var}
    (hα : M₁.EquivAlpha M₂) (hconv : ConvergesTo M₁ N₁) :
    ∃ N₂, ConvergesTo M₂ N₂ ∧ N₁.EquivAlpha N₂ := by
  rcases Steps.alpha_steps hα hconv.1 with ⟨N₂, hsteps₂, hNα⟩
  exact ⟨N₂, ⟨hsteps₂, hNα.isEnf_iff.mp hconv.2⟩, hNα⟩

/-- Divergence is invariant under $\alpha$-equivalence. -/
theorem Diverges.alpha [DecidableEq Var] [Infinite Var] {M₁ M₂ : Term Var}
    (hα : M₁.EquivAlpha M₂) (hdiv : Diverges M₁) : Diverges M₂ := by
  rw [diverges_iff_not_exists_convergesTo] at hdiv ⊢
  rintro ⟨N₂, hconv₂⟩
  rcases ConvergesTo.alpha hα.symm hconv₂ with ⟨N₁, hconv₁, _⟩
  exact hdiv ⟨N₁, hconv₁⟩

/-- One-step CBV reduction is equivariant under variable permutations up to $\alpha$-equivalence. -/
theorem Step.perm [DecidableEq Var] [Infinite Var] (π : Equiv.Perm Var) {M N : Term Var}
    (hstep : Step M N) : ∃ N', Step (M.perm π) N' ∧ (N.perm π).EquivAlpha N' := by
  rcases hstep.exists_redex with ⟨E, x, body, V, rfl, rfl⟩
  rw [← EvalCtx.plug_perm, Term.perm_app, Term.perm_lam, ← Val.toTerm_perm]
  refine ⟨(E.perm π).plug ((body.perm π).subst (π x) (V.perm π).toTerm),
    Step.ctx (E.perm π) (Step.beta (π x) (body.perm π) (V.perm π)), ?_⟩
  rw [← EvalCtx.plug_perm]
  refine (EvalCtx.EquivAlpha.refl (E.perm π)).plug ?_
  simpa [Val.toTerm_perm] using Term.subst_perm_alpha body V.toTerm x π

/-- Multi-step CBV reduction is equivariant under variable permutations up to
$\alpha$-equivalence. -/
theorem Steps.perm [DecidableEq Var] [Infinite Var] (π : Equiv.Perm Var) {M N : Term Var}
    (hsteps : Steps M N) : ∃ N', Steps (M.perm π) N' ∧ (N.perm π).EquivAlpha N' := by
  induction hsteps with
  | refl => exact ⟨M.perm π, Steps.refl _, .refl _⟩
  | tail _ hstep ih =>
    rcases ih with ⟨B', hMB', hBα⟩
    rcases Step.perm π hstep with ⟨C₁, hstep₁, hC₁α⟩
    rcases Step.alpha_step hBα hstep₁ with ⟨C₂, hstep₂, hC₂α⟩
    exact ⟨C₂, Relation.ReflTransGen.tail hMB' hstep₂, hC₁α.trans hC₂α⟩

/-- Variable permutations preserve `IsVal`. -/
theorem Term.IsVal.perm (π : Equiv.Perm Var) {M : Term Var} (h : M.IsVal) :
    (M.perm π).IsVal := by
  rcases (Term.isVal_def _).mp h with ⟨V, rfl⟩
  exact (Term.isVal_def _).mpr ⟨V.perm π, (Val.toTerm_perm π V).symm⟩

/-- Variable permutations preserve `IsStuck`. -/
theorem Term.IsStuck.perm (π : Equiv.Perm Var) {M : Term Var} (h : M.IsStuck) :
    (M.perm π).IsStuck := by
  rcases h with ⟨E, x, V, rfl⟩
  refine ⟨E.perm π, π x, V.perm π, ?_⟩
  rw [← EvalCtx.plug_perm, Term.perm_app, Term.perm_var, Val.toTerm_perm]

/-- Variable permutations preserve `IsEnf`. -/
theorem Term.IsEnf.perm (π : Equiv.Perm Var) {M : Term Var} (h : M.IsEnf) :
    (M.perm π).IsEnf := by
  rcases h with hval | hstuck
  · exact (hval.perm π).isEnf
  · exact (hstuck.perm π).isEnf

/-- Convergence is equivariant under variable permutations up to $\alpha$-equivalence. -/
theorem ConvergesTo.perm [DecidableEq Var] [Infinite Var] (π : Equiv.Perm Var) {M N : Term Var}
    (hconv : ConvergesTo M N) : ∃ N', ConvergesTo (M.perm π) N' ∧ (N.perm π).EquivAlpha N' := by
  rcases Steps.perm π hconv.1 with ⟨N', hsteps', hα⟩
  exact ⟨N', ⟨hsteps', hα.isEnf_iff.mp (hconv.2.perm π)⟩, hα⟩

/-- Divergence is equivariant under variable permutations. -/
theorem Diverges.perm [DecidableEq Var] [Infinite Var] (π : Equiv.Perm Var) {M : Term Var}
    (hdiv : Diverges M) : Diverges (M.perm π) := by
  rw [diverges_iff_not_exists_convergesTo] at hdiv ⊢
  rintro ⟨N', hconv'⟩
  rcases ConvergesTo.perm π.symm hconv' with ⟨N, hconv, _⟩
  rw [Term.perm_symm_perm] at hconv
  exact hdiv ⟨N, hconv⟩

/-! ### Canonical Examples: Identity Application and $\Omega$ -/

/-- The identity abstraction $\lambda x.\,x$. -/
def idTerm (x : Var) : Term Var := .lam x (.var x)

/-- Unfolding equation for `idTerm`. -/
theorem idTerm_def (x : Var) : idTerm x = .lam x (.var x) := by rfl

/-- Applying the identity abstraction $(\lambda x.\,x)\,y$ converges to $y$. -/
theorem convergesTo_id_app [DecidableEq Var] [Infinite Var] (x y : Var) :
    ConvergesTo (.app (idTerm x) (.var y)) (.var y) := by
  refine ⟨Steps.single ?_, (Term.isVal_var y).isEnf⟩
  have hstep : Step (.app (.lam x (.var x)) (Val.var y).toTerm)
      ((Term.var x).subst x (Val.var y).toTerm) := Step.beta x (.var x) (.var y)
  simpa [idTerm_def] using hstep

/-- The self-application combinator $\omega_x := \lambda x.\,x\,x$. -/
def selfApp (x : Var) : Val Var := .lam x (.app (.var x) (.var x))

/-- Unfolding equation for `selfApp`. -/
theorem selfApp_def (x : Var) : selfApp x = .lam x (.app (.var x) (.var x)) := by rfl

/-- The canonical divergent term $\Omega_x := (\lambda x.\,x\,x)\,(\lambda x.\,x\,x)$. -/
def omega (x : Var) : Term Var := .app (selfApp x).toTerm (selfApp x).toTerm

/-- Unfolding equation for `omega`. -/
theorem omega_def (x : Var) :
    omega x = .app (.lam x (.app (.var x) (.var x))) (.lam x (.app (.var x) (.var x))) := by
  change Term.app (selfApp x).toTerm (selfApp x).toTerm = _
  rw [selfApp_def, Val.toTerm_lam]

/-- $\Omega_x$ reduces to itself in one CBV step. -/
theorem omega_step [DecidableEq Var] [Infinite Var] (x : Var) : Step (omega x) (omega x) := by
  have hstep := Step.beta x (.app (.var x) (.var x)) (selfApp x)
  simpa [omega_def, selfApp_def] using hstep

/-- $\Omega_x$ diverges under CBV evaluation. -/
theorem omega_diverges [DecidableEq Var] [Infinite Var] (x : Var) : Diverges (omega x) := by
  intro M' hsteps
  have heq : M' = omega x := by
    induction hsteps with
    | refl => rfl
    | tail _ hstep ih => subst ih; exact Step.deterministic hstep (omega_step x)
  subst heq
  exact ⟨omega x, omega_step x⟩

end LambdaCalculus.CBV

end
