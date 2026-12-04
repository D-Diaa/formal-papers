module

public import PaperLib.Computability.LambdaCalculus.SillyMultiTypes
public import PaperLib.Computability.LambdaCalculus.SillyStrategy
public import PaperLib.Computability.LambdaCalculus.WeakSillyCalculus

/-!
# Tight Multi Types, Tight Subject Reduction, and Tight Correctness for Call-by-Silly

This module develops tight derivations for the quantitative silly multi type system
(`MultiTypes.SillyMultiDerivation`) and the call-by-silly evaluation strategy
(`LinearSubstitutionCalculus.StepCbS`), using standard Lean axioms:

1. **Tight typing of answers**: `MultiTypes.SillyMultiDerivation.tight_of_isAnswer` shows that any
   derivation of `Γ ⊢^(m, e) a : norm` for an answer `a` satisfies `Γ = 0`, `m = 0`, and `e = 0`.
2. **Linear substitution in call-by-name and silly contexts**:
   `MultiTypes.SillyMultiDerivation.nameCtx_linear_subst` and
   `MultiTypes.SillyMultiDerivation.sillyCtx_linear_subst` refine linear substitution to
   extract a single linear occurrence `{L'}` and exact exponential decrement `e + e₂ - 1`.
3. **Exact quantitative subject reduction**:
   `MultiTypes.SillyMultiDerivation.name_subject_reduction_mult`,
   `MultiTypes.SillyMultiDerivation.name_subject_reduction_exp`,
   `MultiTypes.SillyMultiDerivation.silly_subject_reduction_mult`,
   `MultiTypes.SillyMultiDerivation.silly_subject_reduction_eaa`,
   `MultiTypes.SillyMultiDerivation.silly_subject_reduction_eyn`, and
   `MultiTypes.SillyMultiDerivation.silly_subject_reduction_exp` prove that every non-erasing
   call-by-name or call-by-silly step decreases the corresponding resource index by `1`.
4. **Tight correctness for call-by-silly**:
   `MultiTypes.SillyMultiDerivation.tight_correctness_non_gcv` and
   `MultiTypes.SillyMultiDerivation.tight_correctness` show that every closed term admitting a
   tight derivation `0 ⊢^(m, e) t : norm` evaluates via `CbSSeq` to an answer (and via trailing
   call-by-silly garbage-collection-by-value steps to a weak-normal strict answer) using
   precisely `m` multiplicative steps and `e` exponential steps.
5. **Non-vacuity witnesses**: positive witness on `V = ℕ` for `(λ0. 0) (λ1. 1)` with indices
   `(1, 1)` and negative sharpness witness ruling out indices `(1, 0)` for the answer `λ0. 0`.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section
noncomputable section
namespace MultiTypes
open LinearSubstitutionCalculus
universe u

section TightTheory
variable {V : Type u} [DecidableEq V] [Infinite V]

omit [DecidableEq V] [Infinite V] in
private theorem erase_single_ne {x y : V} (h : x ≠ y) (M : MultiType) :
    (Finsupp.single x M).erase y = Finsupp.single x M := by
  classical
  ext z; by_cases hzy : z = y
  · subst hzy; simp [Finsupp.single_eq_of_ne h.symm]
  · simp [Finsupp.erase_ne hzy]

omit [DecidableEq V] [Infinite V] in
private theorem erase_single_self (x : V) (M : MultiType) :
    (Finsupp.single x M).erase x = 0 := by
  classical
  ext y; by_cases hy : y = x <;> simp [hy]

omit [DecidableEq V] [Infinite V] in
private theorem erase_add_of_notMem (Γ : TypeCtx V) {Δ : TypeCtx V} {y : V}
    (hy : y ∉ Δ.support) : (Γ + Δ).erase y = Γ.erase y + Δ := by
  classical
  rw [Finsupp.erase_add, TypeCtx.erase_eq_self_of_notMem_support hy]

omit [DecidableEq V] [Infinite V] in
private theorem add_apply_eq_left_of_notMem {Γ Δ : TypeCtx V} {y : V}
    (hy : y ∉ Δ.support) : (Γ + Δ) y = Γ y := by
  classical
  simp [Finsupp.notMem_support_iff.mp hy]

namespace SillyMultiDerivation

/-! ### 1. Tight Typing of Answers -/

/-- Any derivation of `Γ ⊢^(m, e) a : norm` for an answer `a` has empty context and zero
multiplicative and exponential indices. -/
theorem tight_of_isAnswer {m e : ℕ} {Γ : TypeCtx V} {a : Term V}
    (ha : IsAnswer a) (d : SillyMultiDerivation m e Γ a (.linear .norm)) :
    Γ = 0 ∧ m = 0 ∧ e = 0 := by
  induction ha generalizing m e Γ with
  | val hv =>
    rcases (Term.isValue_iff _).mp hv with ⟨x, b, rfl⟩
    rcases lam_inv d with ⟨rfl, rfl, rfl, _, _⟩ | ⟨_, _, _, _, ha, _⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact False.elim (LinearType.arrow_ne_norm _ _ ha.symm)
  | @esub a₁ a₂ x _ _ ih₁ ih₂ =>
    rcases esub_inv d with ⟨m₁, e₁, m₂, e₂, Γ₁, Δ, da₁, da₂, rfl, rfl, rfl, _⟩
    rcases ih₁ da₁ with ⟨rfl, rfl, rfl⟩
    have hM : (0 : TypeCtx V) x + {.norm} = {.norm} := by simp
    rcases ih₂ (extractSingleton (da₂.cast rfl rfl rfl rfl (congrArg GenericType.multi hM))) with
      ⟨rfl, rfl, rfl⟩
    simp

/-! ### 2. Linear Substitution for Call-by-Name and Silly Contexts -/

/-- Linear substitution lemma for call-by-name contexts `N` not capturing `x`: the hole consumes a
single linear type `{L'}` and decreases the exponential index by `1`. -/
theorem nameCtx_linear_subst {N : NameCtx V} {x : V} {m e : ℕ} {Γ : TypeCtx V}
    {L : LinearType} (hxN : x ∉ N.capturedVars)
    (d : SillyMultiDerivation m e Γ (N.plug (.var x)) (.linear L)) :
    1 ≤ e ∧ ∃ (L' : LinearType) (Γ' : TypeCtx V), Γ = Γ' + Finsupp.single x {L'} ∧
      ∀ {u : Term V} {m₂ e₂ : ℕ} {Δ : TypeCtx V}, Disjoint N.capturedVars u.fv →
        SillyMultiDerivation m₂ e₂ Δ u (.linear L') →
        HasSillyMultiType (m + m₂) (e + e₂ - 1) (Γ' + Δ) (N.plug u) (.linear L) := by
  induction N generalizing m e Γ L with
  | hole =>
    simp only [NameCtx.plug_hole] at d ⊢
    rcases ax_inv d with ⟨rfl, rfl, rfl, _⟩
    refine ⟨le_rfl, L, 0, (zero_add _).symm, fun _ du => ?_⟩
    rw [hasSillyMultiType_iff]
    exact ⟨du.cast (Nat.zero_add _).symm (by omega) (zero_add _).symm rfl rfl⟩
  | appL N₁ v ih =>
    simp only [NameCtx.capturedVars_appL] at hxN
    simp only [NameCtx.plug_appL] at d ⊢
    rcases app_inv d with ⟨m₁, e₁, m₂, e₂, Γ₁, Δ₁, M, dt, dv, rfl, rfl, rfl, _⟩
    rcases ih hxN dt with ⟨he₁, L', Γ₁', rfl, hsub⟩
    refine ⟨by omega, L', Γ₁' + Δ₁, by ac_rfl, fun hdisj du => ?_⟩
    obtain ⟨dt'⟩ := hasSillyMultiType_iff.mp (hsub (by simpa using hdisj) du)
    exact hasSillyMultiType_iff.mpr
      ⟨(app dt' dv).cast (by omega) (by omega) (by ac_rfl) rfl rfl⟩
  | esubL N₁ y v ih =>
    simp only [NameCtx.capturedVars_esubL, Finset.mem_insert, not_or] at hxN
    simp only [NameCtx.plug_esubL] at d ⊢
    rcases esub_inv d with ⟨m₁, e₁, m₂, e₂, Γ₁, Δ₁, dt, dv, rfl, rfl, rfl, _⟩
    rcases ih hxN.2 dt with ⟨he₁, L', Γ₁', rfl, hsub⟩
    refine ⟨by omega, L', Γ₁'.erase y + Δ₁,
      by rw [Finsupp.erase_add, erase_single_ne hxN.1]; ac_rfl,
      fun {u m_u e_u Δ} hdisj du => ?_⟩
    rw [NameCtx.capturedVars_esubL, Finset.disjoint_insert_left] at hdisj
    have hyΔ : y ∉ Δ.support := fun hm => hdisj.1 (support_subset_fv du hm)
    have hctx_y : (Γ₁' + Δ) y = (Γ₁' + Finsupp.single x ({L'} : MultiType)) y := by
      simp only [Finsupp.add_apply]
      rw [Finsupp.notMem_support_iff.mp hyΔ, Finsupp.single_eq_of_ne (Ne.symm hxN.1), add_zero]
    obtain ⟨dt'⟩ := hasSillyMultiType_iff.mp (hsub hdisj.2 du)
    exact hasSillyMultiType_iff.mpr
      ⟨(esub y dt' (dv.cast rfl rfl rfl rfl (by rw [hctx_y]))).cast (by omega) (by omega)
        (by rw [erase_add_of_notMem _ hyΔ]; ac_rfl) rfl rfl⟩

/-- Tight linear substitution lemma for silly evaluation contexts `Y` not capturing `x`. -/
theorem sillyCtx_linear_subst {Y : SillyCtx V} {x : V} {m e : ℕ} {Γ : TypeCtx V}
    (hxY : x ∉ Y.capturedVars)
    (d : SillyMultiDerivation m e Γ (Y.plug (.var x)) (.linear .norm)) :
    1 ≤ e ∧ ∃ (L' : LinearType) (Γ' : TypeCtx V), Γ = Γ' + Finsupp.single x {L'} ∧
      ∀ {u : Term V} {m₂ e₂ : ℕ} {Δ : TypeCtx V}, Disjoint Y.capturedVars u.fv →
        SillyMultiDerivation m₂ e₂ Δ u (.linear L') →
        HasSillyMultiType (m + m₂) (e + e₂ - 1) (Γ' + Δ) (Y.plug u) (.linear .norm) := by
  rcases Y with ⟨A, N⟩
  simp only [SillyCtx.capturedVars_eq, Finset.mem_union, not_or] at hxY ⊢
  simp only [SillyCtx.plug_mk] at d ⊢
  induction A generalizing m e Γ with
  | hole =>
    simp only [AuxCtx.capturedVars_hole, Finset.notMem_empty, not_false_eq_true,
      true_and] at hxY
    simp only [AuxCtx.plug_hole, AuxCtx.capturedVars_hole, Finset.empty_union] at d ⊢
    exact nameCtx_linear_subst hxY d
  | esubL A₁ y v ih =>
    simp only [AuxCtx.capturedVars_esubL, Finset.mem_insert, not_or] at hxY
    simp only [AuxCtx.plug_esubL] at d ⊢
    rcases esub_inv d with ⟨m₁, e₁, m₂, e₂, Γ₁, Δ₁, dt, dv, rfl, rfl, rfl, _⟩
    rcases ih ⟨hxY.1.2, hxY.2⟩ dt with ⟨he₁, L', Γ₁', rfl, hsub⟩
    refine ⟨by omega, L', Γ₁'.erase y + Δ₁,
      by rw [Finsupp.erase_add, erase_single_ne hxY.1.1]; ac_rfl,
      fun {u m_u e_u Δ} hdisj du => ?_⟩
    simp only [AuxCtx.capturedVars_esubL, Finset.insert_union,
      Finset.disjoint_insert_left] at hdisj
    have hyΔ : y ∉ Δ.support := fun hm => hdisj.1 (support_subset_fv du hm)
    have hctx_y : (Γ₁' + Δ) y = (Γ₁' + Finsupp.single x ({L'} : MultiType)) y := by
      simp only [Finsupp.add_apply]
      rw [Finsupp.notMem_support_iff.mp hyΔ, Finsupp.single_eq_of_ne (Ne.symm hxY.1.1), add_zero]
    obtain ⟨dt'⟩ := hasSillyMultiType_iff.mp (hsub hdisj.2 du)
    exact hasSillyMultiType_iff.mpr
      ⟨(esub y dt' (dv.cast rfl rfl rfl rfl (by rw [hctx_y]))).cast (by omega) (by omega)
        (by rw [erase_add_of_notMem _ hyΔ]; ac_rfl) rfl rfl⟩
  | ansEsub a ha y A₁ ih =>
    simp only [AuxCtx.capturedVars_ansEsub] at hxY ⊢
    simp only [AuxCtx.plug_ansEsub] at d ⊢
    rcases esub_inv d with ⟨ma, ea, m₁, e₁, Γa, Δ₁, da, dw, rfl, rfl, rfl, _⟩
    rcases tight_of_isAnswer ha da with ⟨rfl, rfl, rfl⟩
    have hM : (0 : TypeCtx V) y + {.norm} = {.norm} := by simp
    have dw' := extractSingleton (dw.cast rfl rfl rfl rfl (congrArg GenericType.multi hM))
    rcases ih hxY dw' with ⟨he₁, L', Δ₁', rfl, hsub⟩
    refine ⟨by omega, L', Δ₁', by simp, fun {u m₂ e₂ Δ} hdisj du => ?_⟩
    obtain ⟨dw''⟩ := hasSillyMultiType_iff.mp (hsub hdisj du)
    have hΓ0 : (0 : TypeCtx V).erase y + (Δ₁' + Δ) = Δ₁' + Δ := by simp
    exact hasSillyMultiType_iff.mpr
      ⟨(esub y da ((mkSingleton dw'').cast rfl rfl rfl rfl (by simp))).cast
        (by omega) (by omega) hΓ0 rfl rfl⟩

/-! ### 3. Exact Quantitative Subject Reduction for Call-by-Name and Call-by-Silly -/

private theorem nameCtx_sr_lift {Rel : ℕ → ℕ → ℕ → ℕ → Prop}
    (hadd : ∀ m' e' m e a b, Rel m' e' m e →
      Rel (m' + a) (e' + b) (m + a) (e + b))
    {R : Term V → Term V → Prop}
    (hroot : ∀ {r r' : Term V} {m e : ℕ} {Γ : TypeCtx V} {L : LinearType},
      R r r' → SillyMultiDerivation m e Γ r (.linear L) →
      ∃ m' e', Rel m' e' m e ∧ HasSillyMultiType m' e' Γ r' (.linear L))
    (N : NameCtx V) {r r' : Term V} (hr : R r r')
    {m e : ℕ} {Γ : TypeCtx V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ (N.plug r) (.linear L)) :
    ∃ m' e', Rel m' e' m e ∧ HasSillyMultiType m' e' Γ (N.plug r') (.linear L) := by
  induction N generalizing m e Γ L with
  | hole =>
    simp only [NameCtx.plug_hole] at d ⊢
    exact hroot hr d
  | appL N₁ v ih =>
    simp only [NameCtx.plug_appL] at d ⊢
    rcases app_inv d with ⟨m₁, e₁, m₂, e₂, Γ₁, Δ, M, dt, dv, rfl, rfl, rfl, _⟩
    rcases ih dt with ⟨m₁', e₁', hrel, hdt'⟩
    obtain ⟨dt'⟩ := hasSillyMultiType_iff.mp hdt'
    exact ⟨m₁' + m₂ + 1, e₁' + e₂,
      by simpa [add_assoc] using hadd m₁' e₁' m₁ e₁ (m₂ + 1) e₂ hrel,
      hasSillyMultiType_iff.mpr ⟨app dt' dv⟩⟩
  | esubL N₁ y v ih =>
    simp only [NameCtx.plug_esubL] at d ⊢
    rcases esub_inv d with ⟨m₁, e₁, m₂, e₂, Γ₁, Δ, dt, dv, rfl, rfl, rfl, _⟩
    rcases ih dt with ⟨m₁', e₁', hrel, hdt'⟩
    obtain ⟨dt'⟩ := hasSillyMultiType_iff.mp hdt'
    exact ⟨m₁' + m₂, e₁' + e₂, hadd m₁' e₁' m₁ e₁ m₂ e₂ hrel,
      hasSillyMultiType_iff.mpr ⟨esub y dt' dv⟩⟩

private theorem auxCtx_tight_sr_lift {Rel : ℕ → ℕ → ℕ → ℕ → Prop}
    (hadd : ∀ m' e' m e a b, Rel m' e' m e →
      Rel (m' + a) (e' + b) (m + a) (e + b))
    {R : Term V → Term V → Prop}
    (hroot : ∀ {r r' : Term V} {m e : ℕ} {Γ : TypeCtx V},
      R r r' → SillyMultiDerivation m e Γ r (.linear .norm) →
      ∃ m' e', Rel m' e' m e ∧ HasSillyMultiType m' e' Γ r' (.linear .norm))
    (A : AuxCtx V) {r r' : Term V} (hr : R r r')
    {m e : ℕ} {Γ : TypeCtx V}
    (d : SillyMultiDerivation m e Γ (A.plug r) (.linear .norm)) :
    ∃ m' e', Rel m' e' m e ∧ HasSillyMultiType m' e' Γ (A.plug r') (.linear .norm) := by
  induction A generalizing m e Γ with
  | hole =>
    simp only [AuxCtx.plug_hole] at d ⊢
    exact hroot hr d
  | esubL A₁ y v ih =>
    simp only [AuxCtx.plug_esubL] at d ⊢
    rcases esub_inv d with ⟨m₁, e₁, m₂, e₂, Γ₁, Δ, dt, dv, rfl, rfl, rfl, _⟩
    rcases ih dt with ⟨m₁', e₁', hrel, hdt'⟩
    obtain ⟨dt'⟩ := hasSillyMultiType_iff.mp hdt'
    exact ⟨m₁' + m₂, e₁' + e₂, hadd m₁' e₁' m₁ e₁ m₂ e₂ hrel,
      hasSillyMultiType_iff.mpr ⟨esub y dt' dv⟩⟩
  | ansEsub a ha y A₁ ih =>
    simp only [AuxCtx.plug_ansEsub] at d ⊢
    rcases esub_inv d with ⟨ma, ea, m₁, e₁, Γa, Δ, da, dw, rfl, rfl, rfl, _⟩
    rcases tight_of_isAnswer ha da with ⟨rfl, rfl, rfl⟩
    have hM : (0 : TypeCtx V) y + {.norm} = {.norm} := by simp
    have dw' := extractSingleton (dw.cast rfl rfl rfl rfl (congrArg GenericType.multi hM))
    rcases ih dw' with ⟨m₁', e₁', hrel, hdw''⟩
    obtain ⟨dw''⟩ := hasSillyMultiType_iff.mp hdw''
    exact ⟨m₁', e₁', by simpa using hrel,
      hasSillyMultiType_iff.mpr
        ⟨(esub y da ((mkSingleton dw'').cast rfl rfl rfl rfl (by simp))).cast
          (Nat.zero_add _) (Nat.zero_add _) rfl rfl rfl⟩⟩

private theorem sillyCtx_tight_sr_lift {Rel : ℕ → ℕ → ℕ → ℕ → Prop}
    (hadd : ∀ m' e' m e a b, Rel m' e' m e →
      Rel (m' + a) (e' + b) (m + a) (e + b))
    {R : Term V → Term V → Prop}
    (hroot : ∀ {r r' : Term V} {m e : ℕ} {Γ : TypeCtx V} {L : LinearType},
      R r r' → SillyMultiDerivation m e Γ r (.linear L) →
      ∃ m' e', Rel m' e' m e ∧ HasSillyMultiType m' e' Γ r' (.linear L))
    {t t' : Term V} (h : SillyClosure R t t') {m e : ℕ} {Γ : TypeCtx V}
    (d : SillyMultiDerivation m e Γ t (.linear .norm)) :
    ∃ m' e', Rel m' e' m e ∧ HasSillyMultiType m' e' Γ t' (.linear .norm) := by
  rw [sillyClosure_iff] at h
  rcases h with ⟨⟨A, N⟩, r, r', hr, rfl, rfl⟩
  simp only [SillyCtx.plug_mk] at d ⊢
  exact auxCtx_tight_sr_lift hadd (R := fun s s' => s = N.plug r ∧ s' = N.plug r')
    (fun {s s' m₀ e₀ Γ₀} ⟨hs, hs'⟩ ds => hs' ▸ nameCtx_sr_lift hadd hroot N hr (hs ▸ ds))
    A ⟨rfl, rfl⟩ d

private theorem rootExp_name_sr {r r' : Term V} (hr : RootExp IsNameWeakCtx r r')
    {m e : ℕ} {Γ : TypeCtx V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ r (.linear L)) :
    1 ≤ e ∧ HasSillyMultiType m (e - 1) Γ r' (.linear L) := by
  rw [rootExp_iff] at hr
  rcases hr with ⟨W, x, u, hW, hxW, hdisj, rfl, rfl⟩
  rcases isNameWeakCtx_iff.mp hW with ⟨N, rfl⟩
  simp only [NameCtx.plug_toWeakCtx, NameCtx.capturedVars_toWeakCtx] at hxW hdisj d ⊢
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
    (insert x ((N.plug (.var x)).fv ∪ u.fv ∪ N.capturedVars))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
  have hzx : z ≠ x := hz.1
  have hzn : z ∉ (N.plug (.var x)).fv := hz.2.1.1
  have hzu : z ∉ u.fv := hz.2.1.2
  have hzN : z ∉ N.capturedVars := hz.2.2
  have hterm₁ : Term.esub (N.plug (.var x)) x u =
      Term.esub ((N.swapVar x z).plug (.var z)) z u := by
    rw [Term.esub_eq_esub_swap (Or.inr hzn), ← NameCtx.plug_swapVar, Term.swapVar_var,
      Equiv.swap_apply_left]
  have hterm₂ : Term.esub (N.plug u) x u =
      Term.esub ((N.swapVar x z).plug u) z u := by
    have hzu' : u.swapVar x z = u :=
      Term.swapVar_eq_self_of_notMem_fv
        (Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x _)) hzu
    have hzNu : z ∉ (N.plug u).fv := by
      intro hm
      rcases Finset.mem_union.mp (N.fv_plug_subset u hm) with hm' | hm'
      · exact hzu hm'
      · apply hzn
        rw [← NameCtx.plug_toWeakCtx]
        exact N.toWeakCtx.fv_subset_plug (.var x) (by simpa [NameCtx.fv_toWeakCtx] using hm')
    rw [Term.esub_eq_esub_swap (Or.inr hzNu), ← NameCtx.plug_swapVar, hzu']
  rw [hterm₁] at d
  rw [hterm₂]
  have hzN' : z ∉ (N.swapVar x z).capturedVars := by
    rw [NameCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_right]; exact hxW
  have hdisj' : Disjoint (N.swapVar x z).capturedVars u.fv := by
    rw [NameCtx.capturedVars_swapVar, Finset.disjoint_left]
    intro w hw hwu
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    by_cases hyx : y = x
    · subst hyx; exact hxW hy
    · by_cases hyz : y = z
      · subst hyz; exact hzN hy
      · rw [Equiv.swap_apply_of_ne_of_ne hyx hyz] at hwu
        exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hy) hwu
  rcases esub_inv d with ⟨m₁, e₁, m₂, e₂, Γ₁, Δ, dt, du, rfl, rfl, rfl, _⟩
  rcases nameCtx_linear_subst hzN' dt with ⟨he₁, L', Γ₁', rfl, hsub⟩
  have hM : (Γ₁' + Finsupp.single z ({L'} : MultiType)) z + {.norm} =
      (Γ₁' z + {.norm}) + {L'} := by
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    ac_rfl
  rcases split_multi (du.cast rfl rfl rfl rfl (congrArg GenericType.multi hM)) with
    ⟨m_r, e_r, Δ₁, m_h, e_h, Δ₂, rfl, rfl, rfl, ⟨du_r⟩, ⟨du_h⟩⟩
  have hzΔ₂ : z ∉ Δ₂.support := fun hm => hzu (support_subset_fv du_h hm)
  obtain ⟨dt'⟩ := hasSillyMultiType_iff.mp (hsub hdisj' (extractSingleton du_h))
  have hΓeq : (Γ₁' + Δ₂).erase z + Δ₁ =
      (Γ₁' + Finsupp.single z {L'}).erase z + (Δ₁ + Δ₂) := by
    rw [erase_add_of_notMem _ hzΔ₂, Finsupp.erase_add, erase_single_self, add_zero]
    ac_rfl
  exact ⟨by omega, hasSillyMultiType_iff.mpr ⟨(esub z dt' (du_r.cast rfl rfl rfl rfl
    (by rw [add_apply_eq_left_of_notMem hzΔ₂]))).cast (by omega) (by omega) hΓeq rfl rfl⟩⟩

private theorem rootExp_silly_sr {r r' : Term V} (hr : RootExp IsSillyWeakCtx r r')
    {m e : ℕ} {Γ : TypeCtx V}
    (d : SillyMultiDerivation m e Γ r (.linear .norm)) :
    1 ≤ e ∧ HasSillyMultiType m (e - 1) Γ r' (.linear .norm) := by
  rw [rootExp_iff] at hr
  rcases hr with ⟨W, x, u, hW, hxW, hdisj, rfl, rfl⟩
  rcases isSillyWeakCtx_iff.mp hW with ⟨Y, rfl⟩
  simp only [SillyCtx.plug_toWeakCtx, ← SillyCtx.capturedVars_def] at hxW hdisj d ⊢
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
    (insert x ((Y.plug (.var x)).fv ∪ u.fv ∪ Y.capturedVars))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
  have hzx : z ≠ x := hz.1
  have hzy : z ∉ (Y.plug (.var x)).fv := hz.2.1.1
  have hzu : z ∉ u.fv := hz.2.1.2
  have hzY : z ∉ Y.capturedVars := hz.2.2
  have hterm₁ : Term.esub (Y.plug (.var x)) x u =
      Term.esub ((Y.swapVar x z).plug (.var z)) z u := by
    rw [Term.esub_eq_esub_swap (Or.inr hzy), ← SillyCtx.plug_swapVar, Term.swapVar_var,
      Equiv.swap_apply_left]
  have hterm₂ : Term.esub (Y.plug u) x u =
      Term.esub ((Y.swapVar x z).plug u) z u := by
    have hzu' : u.swapVar x z = u :=
      Term.swapVar_eq_self_of_notMem_fv
        (Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x _)) hzu
    have hzYu : z ∉ (Y.plug u).fv := by
      intro hm
      rw [← SillyCtx.plug_toWeakCtx] at hm
      rcases Finset.mem_union.mp (Y.toWeakCtx.fv_plug_subset u hm) with hm' | hm'
      · exact hzu hm'
      · exact hzy (by
          rw [← SillyCtx.plug_toWeakCtx]
          exact Y.toWeakCtx.fv_subset_plug (.var x) hm')
    rw [Term.esub_eq_esub_swap (Or.inr hzYu), ← SillyCtx.plug_swapVar, hzu']
  rw [hterm₁] at d
  rw [hterm₂]
  have hzY' : z ∉ (Y.swapVar x z).capturedVars := by
    rw [SillyCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_right]; exact hxW
  have hdisj' : Disjoint (Y.swapVar x z).capturedVars u.fv := by
    rw [SillyCtx.swapVar_apply, SillyCtx.capturedVars_perm, Finset.disjoint_left]
    intro w hw hwu
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    by_cases hyx : y = x
    · subst hyx; exact hxW hy
    · by_cases hyz : y = z
      · subst hyz; exact hzY hy
      · rw [Equiv.swap_apply_of_ne_of_ne hyx hyz] at hwu
        exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hy) hwu
  rcases esub_inv d with ⟨m₁, e₁, m₂, e₂, Γ₁, Δ, dt, du, rfl, rfl, rfl, _⟩
  rcases sillyCtx_linear_subst hzY' dt with ⟨he₁, L', Γ₁', rfl, hsub⟩
  have hM : (Γ₁' + Finsupp.single z ({L'} : MultiType)) z + {.norm} =
      (Γ₁' z + {.norm}) + {L'} := by
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    ac_rfl
  rcases split_multi (du.cast rfl rfl rfl rfl (congrArg GenericType.multi hM)) with
    ⟨m_r, e_r, Δ₁, m_h, e_h, Δ₂, rfl, rfl, rfl, ⟨du_r⟩, ⟨du_h⟩⟩
  have hzΔ₂ : z ∉ Δ₂.support := fun hm => hzu (support_subset_fv du_h hm)
  obtain ⟨dt'⟩ := hasSillyMultiType_iff.mp (hsub hdisj' (extractSingleton du_h))
  have hΓeq : (Γ₁' + Δ₂).erase z + Δ₁ =
      (Γ₁' + Finsupp.single z {L'}).erase z + (Δ₁ + Δ₂) := by
    rw [erase_add_of_notMem _ hzΔ₂, Finsupp.erase_add, erase_single_self, add_zero]
    ac_rfl
  exact ⟨by omega, hasSillyMultiType_iff.mpr ⟨(esub z dt' (du_r.cast rfl rfl rfl rfl
    (by rw [add_apply_eq_left_of_notMem hzΔ₂]))).cast (by omega) (by omega) hΓeq rfl rfl⟩⟩

/-- Auxiliary subject reduction for non-erasing call-by-name multiplicative steps: `m` decreases
by `1`. -/
theorem name_subject_reduction_mult {m e : ℕ} {Γ : TypeCtx V} {t t' : Term V}
    {L : LinearType} (d : SillyMultiDerivation m e Γ t (.linear L))
    (hstep : StepNameMult t t') :
    1 ≤ m ∧ HasSillyMultiType (m - 1) e Γ t' (.linear L) := by
  rw [stepNameMult_iff, nameClosure_iff] at hstep
  rcases hstep with ⟨N, r, r', hr, rfl, rfl⟩
  rcases nameCtx_sr_lift (Rel := fun m' e' m e => m' + 1 = m ∧ e' = e)
    (fun _ _ _ _ _ _ ⟨hm, he⟩ => ⟨by omega, by omega⟩)
    (fun hr₀ d₀ => by
      rcases rootMult_subject_reduction_exact hr₀ d₀ with ⟨hm, ⟨d'⟩⟩
      exact ⟨_, _, ⟨by omega, rfl⟩, hasSillyMultiType_iff.mpr ⟨d'⟩⟩)
    N hr d with ⟨m', e', ⟨hm, rfl⟩, hd'⟩
  have hsub : m - 1 = m' := by omega
  exact ⟨by omega, hsub ▸ hd'⟩

/-- Auxiliary subject reduction for non-erasing call-by-name exponential steps: `e` decreases by
`1`. -/
theorem name_subject_reduction_exp {m e : ℕ} {Γ : TypeCtx V} {t t' : Term V}
    {L : LinearType} (d : SillyMultiDerivation m e Γ t (.linear L))
    (hstep : StepNameExp t t') :
    1 ≤ e ∧ HasSillyMultiType m (e - 1) Γ t' (.linear L) := by
  rw [stepNameExp_iff, nameClosure_iff] at hstep
  rcases hstep with ⟨N, r, r', hr, rfl, rfl⟩
  rcases nameCtx_sr_lift (Rel := fun m' e' m e => m' = m ∧ e' + 1 = e)
    (fun _ _ _ _ _ _ ⟨hm, he⟩ => ⟨by omega, by omega⟩)
    (fun hr₀ d₀ => by
      rcases rootExp_name_sr hr₀ d₀ with ⟨he, hd'⟩
      exact ⟨_, _, ⟨rfl, by omega⟩, hd'⟩)
    N hr d with ⟨m', e', ⟨rfl, he⟩, hd'⟩
  have hsub : e - 1 = e' := by omega
  exact ⟨by omega, hsub ▸ hd'⟩

/-- Tight subject reduction for call-by-silly multiplicative steps: `m` decreases by `1`. -/
theorem silly_subject_reduction_mult {m e : ℕ} {Γ : TypeCtx V} {t t' : Term V}
    (d : SillyMultiDerivation m e Γ t (.linear .norm)) (hstep : StepCbSMult t t') :
    1 ≤ m ∧ HasSillyMultiType (m - 1) e Γ t' (.linear .norm) := by
  rw [stepCbSMult_iff] at hstep
  rcases sillyCtx_tight_sr_lift (Rel := fun m' e' m e => m' + 1 = m ∧ e' = e)
    (fun _ _ _ _ _ _ ⟨hm, he⟩ => ⟨by omega, by omega⟩)
    (fun hr₀ d₀ => by
      rcases rootMult_subject_reduction_exact hr₀ d₀ with ⟨hm, ⟨d'⟩⟩
      exact ⟨_, _, ⟨by omega, rfl⟩, hasSillyMultiType_iff.mpr ⟨d'⟩⟩)
    hstep d with ⟨m', e', ⟨hm, rfl⟩, hd'⟩
  have hsub : m - 1 = m' := by omega
  exact ⟨by omega, hsub ▸ hd'⟩

/-- Tight subject reduction for call-by-silly auxiliary exponential steps: `e` decreases by
`1`. -/
theorem silly_subject_reduction_eaa {m e : ℕ} {Γ : TypeCtx V} {t t' : Term V}
    (d : SillyMultiDerivation m e Γ t (.linear .norm)) (hstep : StepCbSEaa t t') :
    1 ≤ e ∧ HasSillyMultiType m (e - 1) Γ t' (.linear .norm) := by
  rw [stepCbSEaa_iff, auxClosure_iff] at hstep
  rcases hstep with ⟨A, r, r', hr, rfl, rfl⟩
  rcases auxCtx_tight_sr_lift (Rel := fun m' e' m e => m' = m ∧ e' + 1 = e)
    (fun _ _ _ _ _ _ ⟨hm, he⟩ => ⟨by omega, by omega⟩)
    (fun hr₀ d₀ => by
      rcases rootExp_silly_sr hr₀ d₀ with ⟨he, hd'⟩
      exact ⟨_, _, ⟨rfl, by omega⟩, hd'⟩)
    A hr d with ⟨m', e', ⟨rfl, he⟩, hd'⟩
  have hsub : e - 1 = e' := by omega
  exact ⟨by omega, hsub ▸ hd'⟩

/-- Tight subject reduction for call-by-silly name exponential steps: `e` decreases by `1`. -/
theorem silly_subject_reduction_eyn {m e : ℕ} {Γ : TypeCtx V} {t t' : Term V}
    (d : SillyMultiDerivation m e Γ t (.linear .norm)) (hstep : StepCbSEyn t t') :
    1 ≤ e ∧ HasSillyMultiType m (e - 1) Γ t' (.linear .norm) := by
  rw [stepCbSEyn_iff] at hstep
  rcases sillyCtx_tight_sr_lift (Rel := fun m' e' m e => m' = m ∧ e' + 1 = e)
    (fun _ _ _ _ _ _ ⟨hm, he⟩ => ⟨by omega, by omega⟩)
    (fun hr₀ d₀ => by
      rcases rootExp_name_sr hr₀ d₀ with ⟨he, hd'⟩
      exact ⟨_, _, ⟨rfl, by omega⟩, hd'⟩)
    hstep d with ⟨m', e', ⟨rfl, he⟩, hd'⟩
  have hsub : e - 1 = e' := by omega
  exact ⟨by omega, hsub ▸ hd'⟩

/-- Combined tight subject reduction for non-erasing call-by-silly exponential steps (`eaa` or
`eyn`): `e` decreases by `1`. -/
theorem silly_subject_reduction_exp {m e : ℕ} {Γ : TypeCtx V} {t t' : Term V}
    (d : SillyMultiDerivation m e Γ t (.linear .norm))
    (hstep : StepCbSEaa t t' ∨ StepCbSEyn t t') :
    1 ≤ e ∧ HasSillyMultiType m (e - 1) Γ t' (.linear .norm) :=
  hstep.elim (silly_subject_reduction_eaa d) (silly_subject_reduction_eyn d)

/-! ### 4. Tight Correctness for Call-by-Silly -/

/-- Tight correctness for non-erasing call-by-silly evaluation: every closed term admitting a tight
derivation `0 ⊢^(m, e) t : norm` evaluates via non-erasing call-by-silly steps to an answer using
precisely `m` multiplicative steps, `e` exponential steps, and `0` garbage-collection steps. -/
theorem tight_correctness_non_gcv {m e : ℕ} {t : Term V} (ht : t.IsClosed)
    (d : SillyMultiDerivation m e 0 t (.linear .norm)) :
    ∃ (a : Term V) (seq : CbSSeq t a),
      IsAnswer a ∧
      seq.countLabel (· = .mult) = m ∧
      seq.countLabel (fun l => l = .eaa ∨ l = .eyn) = e ∧
      seq.countLabel (· = .gcv) = 0 := by
  suffices h : ∀ k (m e : ℕ) (t : Term V), m + e = k → t.IsClosed →
      SillyMultiDerivation m e 0 t (.linear .norm) →
      ∃ (a : Term V) (seq : CbSSeq t a),
        IsAnswer a ∧
        seq.countLabel (· = .mult) = m ∧
        seq.countLabel (fun l => l = .eaa ∨ l = .eyn) = e ∧
        seq.countLabel (· = .gcv) = 0 from
    h (m + e) m e t rfl ht d
  intro k
  induction k with
  | zero =>
    intro m e t hme ht d
    have hm0 : m = 0 := by omega
    have he0 : e = 0 := by omega
    subst hm0; subst he0
    have hofv : t.ofv = ∅ :=
      Finset.subset_empty.mp (t.ofv_subset_fv.trans (by rw [(Term.isClosed_iff _).mp ht]))
    classical
    by_cases hnf : Relation.IsNormalForm StepCbSNonGC t
    · exact ⟨t, .nil t, (isNormalForm_stepCbSNonGC_iff_isAnswer hofv).mp hnf,
        by simp, by simp, by simp⟩
    · rw [Relation.isNormalForm_iff] at hnf
      push Not at hnf
      rcases hnf with ⟨t', hstep⟩
      rcases stepCbSNonGC_iff.mp hstep with hm | heaa | heyn
      · exact absurd (silly_subject_reduction_mult d hm).1 (by omega)
      · exact absurd (silly_subject_reduction_eaa d heaa).1 (by omega)
      · exact absurd (silly_subject_reduction_eyn d heyn).1 (by omega)
  | succ k ih =>
    intro m e t hme ht d
    have hofv : t.ofv = ∅ :=
      Finset.subset_empty.mp (t.ofv_subset_fv.trans (by rw [(Term.isClosed_iff _).mp ht]))
    classical
    by_cases hnf : Relation.IsNormalForm StepCbSNonGC t
    · have ha : IsAnswer t := (isNormalForm_stepCbSNonGC_iff_isAnswer hofv).mp hnf
      rcases tight_of_isAnswer ha d with ⟨_, hm0, he0⟩
      omega
    · rw [Relation.isNormalForm_iff] at hnf
      push Not at hnf
      rcases hnf with ⟨t', hstep⟩
      have ht' : t'.IsClosed := hstep.isClosed ht
      rcases stepCbSNonGC_iff.mp hstep with hm_step | heaa_step | heyn_step
      · rcases silly_subject_reduction_mult d hm_step with ⟨hm1, hd'⟩
        obtain ⟨d'⟩ := hasSillyMultiType_iff.mp hd'
        rcases ih (m - 1) e t' (by omega) ht' d' with ⟨a, seq, ha, hcm, hce, hcg⟩
        refine ⟨a, .cons (l := .mult) ((stepCbSLabeled_mult _ _).mpr hm_step) seq, ha, ?_, ?_, ?_⟩
        · simp [hcm]; omega
        · simp [hce]
        · simp [hcg]
      · rcases silly_subject_reduction_eaa d heaa_step with ⟨he1, hd'⟩
        obtain ⟨d'⟩ := hasSillyMultiType_iff.mp hd'
        rcases ih m (e - 1) t' (by omega) ht' d' with ⟨a, seq, ha, hcm, hce, hcg⟩
        refine ⟨a, .cons (l := .eaa) ((stepCbSLabeled_eaa _ _).mpr heaa_step) seq, ha, ?_, ?_, ?_⟩
        · simp [hcm]
        · simp [hce]; omega
        · simp [hcg]
      · rcases silly_subject_reduction_eyn d heyn_step with ⟨he1, hd'⟩
        obtain ⟨d'⟩ := hasSillyMultiType_iff.mp hd'
        rcases ih m (e - 1) t' (by omega) ht' d' with ⟨a, seq, ha, hcm, hce, hcg⟩
        refine ⟨a, .cons (l := .eyn) ((stepCbSLabeled_eyn _ _).mpr heyn_step) seq, ha, ?_, ?_, ?_⟩
        · simp [hcm]
        · simp [hce]; omega
        · simp [hcg]

private theorem isAnswer_plug_of_plug_lam {L : SubCtx V} {y : V} {b a : Term V}
    (hL : IsAnswer (L.plug (.lam y b))) (ha : IsAnswer a) : IsAnswer (L.plug a) := by
  induction L with
  | hole => simpa using ha
  | esub L' z u ih =>
    rcases IsAnswer.esub_inv (by simpa using hL) with ⟨hL', hu⟩
    simpa using IsAnswer.esub z (ih hL') hu

private theorem isAnswer_isStrictAnswer_or_stepCbSGCVal {a : Term V} (ha : IsAnswer a) :
    IsStrictAnswer a ∨ ∃ a', StepCbSGCVal a a' ∧ IsAnswer a' := by
  induction ha with
  | val hv => exact Or.inl (.val hv)
  | @esub a₁ a₂ x ha₁ ha₂ ih₁ ih₂ =>
    rcases ih₁ with hsa₁ | ⟨a₁', hstep, ha₁'⟩
    · rcases ih₂ with hsa₂ | ⟨a₂', hstep, ha₂'⟩
      · by_cases hx : x ∈ a₁.fv
        · exact Or.inl (.esub x hsa₁ hsa₂ hx)
        · obtain ⟨L, y, b, hdisj, rfl⟩ := ha₂.exists_subCtx_lam_disjoint a₁.fv
          refine Or.inr ⟨L.plug a₁, StepCbSGCVal.of_root (rootGCVal_iff.mpr ⟨L, a₁, .lam y b, x,
            (Term.isValue_iff _).mpr ⟨y, b, rfl⟩, hx, hdisj, rfl, rfl⟩),
            isAnswer_plug_of_plug_lam ha₂ ha₁⟩
      · exact Or.inr ⟨.esub a₁ x a₂',
          by simpa [AuxCtx.plug_ansEsub] using hstep.aux_plug (.ansEsub a₁ ha₁ x .hole),
          .esub x ha₁ ha₂'⟩
    · exact Or.inr ⟨.esub a₁' x a₂,
        by simpa [AuxCtx.plug_esubL] using hstep.aux_plug (.esubL .hole x a₂),
        .esub x ha₁' ha₂⟩

private theorem isAnswer_exists_cbSSeq_gcv_to_isStrictAnswer {a : Term V} (ha : IsAnswer a) :
    ∃ (sa : Term V) (seq : CbSSeq a sa),
      IsStrictAnswer sa ∧
      seq.countLabel (· = .mult) = 0 ∧
      seq.countLabel (fun l => l = .eaa ∨ l = .eyn) = 0 := by
  suffices h : ∀ n (a : Term V), a.size ≤ n → IsAnswer a →
      ∃ (sa : Term V) (seq : CbSSeq a sa),
        IsStrictAnswer sa ∧
        seq.countLabel (· = .mult) = 0 ∧
        seq.countLabel (fun l => l = .eaa ∨ l = .eyn) = 0 from
    h a.size a le_rfl ha
  intro n
  induction n with
  | zero =>
    intro a hle _
    exact absurd (lt_of_lt_of_le a.size_pos hle) (Nat.not_lt_zero _)
  | succ n ih =>
    intro a hle ha
    rcases isAnswer_isStrictAnswer_or_stepCbSGCVal ha with hsa | ⟨a', hstep, ha'⟩
    · exact ⟨a, .nil a, hsa, by simp, by simp⟩
    · have hlt : a'.size < a.size := hstep.stepWeakGCVal.size_lt
      rcases ih a' (by omega) ha' with ⟨sa, seq, hsa, hcm, hce⟩
      refine ⟨sa, .cons (l := .gcv) ((stepCbSLabeled_gcv _ _).mpr hstep) seq, hsa, ?_, ?_⟩
      · simp [hcm]
      · simp [hce]

/-- Full tight correctness for call-by-silly: every closed term admitting a tight derivation
`0 ⊢^(m, e) t : norm` evaluates via `CbSSeq` to a strict answer (hence a normal form for both
`StepCbS` and `StepWeakSSC`) using precisely `m` multiplicative steps and `e` exponential steps. -/
theorem tight_correctness {m e : ℕ} {t : Term V} (ht : t.IsClosed)
    (d : SillyMultiDerivation m e 0 t (.linear .norm)) :
    ∃ (sa : Term V) (seq : CbSSeq t sa),
      IsStrictAnswer sa ∧
      Relation.IsNormalForm StepCbS sa ∧
      Relation.IsNormalForm StepWeakSSC sa ∧
      seq.countLabel (· = .mult) = m ∧
      seq.countLabel (fun l => l = .eaa ∨ l = .eyn) = e := by
  rcases tight_correctness_non_gcv ht d with ⟨a, seq₁, ha, hcm₁, hce₁, _⟩
  rcases isAnswer_exists_cbSSeq_gcv_to_isStrictAnswer ha with ⟨sa, seq₂, hsa, hcm₂, hce₂⟩
  have hnf_weak : Relation.IsNormalForm StepWeakSSC sa := hsa.isNormalForm_stepWeakSSC
  have hnf_cbs : Relation.IsNormalForm StepCbS sa := by
    rw [Relation.isNormalForm_iff] at hnf_weak ⊢
    exact fun t' hstep => hnf_weak t' hstep.stepWeakSSC
  exact ⟨sa, seq₁.append seq₂, hsa, hnf_cbs, hnf_weak,
    by simp [hcm₁, hcm₂], by simp [hce₁, hce₂]⟩

/-! ### 5. Concrete Positive and Negative Witnesses on `V = ℕ` -/

/-- Positive witness on `V = ℕ`: `(λ0. 0) (λ1. 1)` is closed, admits a tight derivation with
indices `(1, 1)`, and evaluates via non-erasing call-by-silly to an answer in exactly `1`
multiplicative step, `1` exponential step, and `0` garbage-collection steps. -/
theorem exists_tight_correctness_witness :
    let t : Term ℕ := .app (.lam 0 (.var 0)) (.lam 1 (.var 1))
    t.IsClosed ∧
    HasSillyMultiType 1 1 (0 : TypeCtx ℕ) t (.linear .norm) ∧
    ∃ (a : Term ℕ) (seq : CbSSeq t a),
      IsAnswer a ∧
      seq.countLabel (· = .mult) = 1 ∧
      seq.countLabel (fun l => l = .eaa ∨ l = .eyn) = 1 ∧
      seq.countLabel (· = .gcv) = 0 := by
  dsimp only
  obtain ⟨d, _, _, _, _, _⟩ := exists_sillyMultiDerivation_witness
  have hcl : (Term.app (.lam (0 : ℕ) (.var 0)) (.lam 1 (.var 1))).IsClosed := by
    rw [Term.isClosed_iff]
    simp
  exact ⟨hcl, hasSillyMultiType_iff.mpr ⟨d⟩, tight_correctness_non_gcv hcl d⟩

/-- Negative sharpness witness on `V = ℕ`: the answer `λ0. 0` cannot admit a tight derivation with
nonzero multiplicative index `(1, 0)`. -/
theorem not_hasSillyMultiType_lam_one_zero :
    ¬ HasSillyMultiType 1 0 (0 : TypeCtx ℕ) (.lam 0 (.var 0)) (.linear .norm) := by
  intro h
  obtain ⟨d⟩ := hasSillyMultiType_iff.mp h
  have h0 := tight_of_isAnswer (.val ((Term.isValue_iff _).mpr ⟨0, .var 0, rfl⟩)) d
  omega

end SillyMultiDerivation
end TightTheory
end MultiTypes
