module

public import PaperLib.Computability.LambdaCalculus.ConcurrentGV.Term

/-!
# Concurrent GV Fresh Names, Alpha-Equivalence, and Capture-Avoiding Substitution

This module formalizes canonical fresh-name selection over infinite name types, cofinite
alpha-equivalence (`ConcurrentGV.AlphaEq` and `ConcurrentGV.AlphaEqBranches`) with equivalence,
equivariance, free-name invariance, and source-term preservation, together with capture-avoiding
term substitution (`Term.substTerm`) and name substitution (`Term.substName`).

## Main declarations

- `ConcurrentGV.freshName`, `ConcurrentGV.freshName_notMem`, `ConcurrentGV.freshName_congr`:
  canonical fresh-name selection avoiding a finite set of names.
- `ConcurrentGV.AlphaEq`, `ConcurrentGV.AlphaEqBranches`: cofinite alpha-equivalence over runtime
  terms and `case` branch lists, with `refl`, `symm`, `trans`, `equivalence`, `perm`, `fn_eq`,
  `isSourceTerm_iff`, and `exists_alphaEq_nontrivial`.
- `ConcurrentGV.Term.substTerm`, `ConcurrentGV.Term.substName`: capture-avoiding term and name
  substitution, unfolding API, identity substitution `substTerm_id`, `substName_id`, free-name
  inclusions `fn_substTerm_subset`, `fn_substName_subset`, and source-term preservation
  `isSourceTerm_substTerm`, `isSourceTerm_substName`.
-/

public section

universe u v

namespace ConcurrentGV

/-! ### Fresh Name Selection -/

/-- Canonical fresh name avoiding every element of a finite set `s` when `Name` is infinite. -/
noncomputable def freshName {Name : Type u} [Infinite Name] (s : Finset Name) : Name :=
  Classical.choose (Infinite.exists_notMem_finset s)

/-- The chosen fresh name `freshName s` is outside `s`. -/
theorem freshName_notMem {Name : Type u} [Infinite Name] (s : Finset Name) :
    freshName s ∉ s :=
  Classical.choose_spec (Infinite.exists_notMem_finset s)

/-- Equal finite sets yield equal canonical fresh names. -/
theorem freshName_congr {Name : Type u} [Infinite Name] {s₁ s₂ : Finset Name} (h : s₁ = s₂) :
    freshName s₁ = freshName s₂ := by
  subst h; rfl

/-! ### Cofinite Alpha-Equivalence -/

mutual
  /-- Cofinite alpha-equivalence on Concurrent GV terms over an infinite name alphabet. -/
  inductive AlphaEq {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name] :
      Term Name Label → Term Name Label → Prop
    | var (x : Name) : AlphaEq (.var x) (.var x)
    | unit : AlphaEq .unit .unit
    | newChan : AlphaEq .newChan .newChan
    | lam (x x' : Name) (M M' : Term Name Label) (s : Finset Name)
        (h : ∀ z ∉ s, AlphaEq (M.perm (Equiv.swap x z)) (M'.perm (Equiv.swap x' z))) :
        AlphaEq (.lam x M) (.lam x' M')
    | app {M₁ M₂ N₁ N₂ : Term Name Label} (h₁ : AlphaEq M₁ M₂) (h₂ : AlphaEq N₁ N₂) :
        AlphaEq (.app M₁ N₁) (.app M₂ N₂)
    | pair {M₁ M₂ N₁ N₂ : Term Name Label} (h₁ : AlphaEq M₁ M₂) (h₂ : AlphaEq N₁ N₂) :
        AlphaEq (.pair M₁ N₁) (.pair M₂ N₂)
    | letPair (x y x' y' : Name) (M M' N N' : Term Name Label) (s₁ : Finset Name)
        (s₂ : Name → Finset Name) (hM : AlphaEq M M')
        (hN : ∀ z₁ ∉ s₁, ∀ z₂ ∉ s₂ z₁,
          AlphaEq ((N.perm (Equiv.swap x z₁)).perm (Equiv.swap (Equiv.swap x z₁ y) z₂))
            ((N'.perm (Equiv.swap x' z₁)).perm (Equiv.swap (Equiv.swap x' z₁ y') z₂))) :
        AlphaEq (.letPair x y M N) (.letPair x' y' M' N')
    | spawn {M M' : Term Name Label} (h : AlphaEq M M') : AlphaEq (.spawn M) (.spawn M')
    | send {M M' : Term Name Label} (h : AlphaEq M M') : AlphaEq (.send M) (.send M')
    | recv {M M' : Term Name Label} (h : AlphaEq M M') : AlphaEq (.recv M) (.recv M')
    | select (ℓ : Label) {M M' : Term Name Label} (h : AlphaEq M M') :
        AlphaEq (.select ℓ M) (.select ℓ M')
    | case {M M' : Term Name Label} {bs bs' : List (Label × Term Name Label)}
        (hM : AlphaEq M M') (hbs : AlphaEqBranches bs bs') :
        AlphaEq (.case M bs) (.case M' bs')
    | esub (x x' : Name) (M M' N N' : Term Name Label) (s : Finset Name)
        (hN : AlphaEq N N')
        (hM : ∀ z ∉ s, AlphaEq (M.perm (Equiv.swap x z)) (M'.perm (Equiv.swap x' z))) :
        AlphaEq (.esub M N x) (.esub M' N' x')
    | sendp {M₁ M₂ N₁ N₂ : Term Name Label} (h₁ : AlphaEq M₁ M₂) (h₂ : AlphaEq N₁ N₂) :
        AlphaEq (.sendp M₁ N₁) (.sendp M₂ N₂)

  /-- Pointwise alpha-equivalence over `case` branch lists. -/
  inductive AlphaEqBranches {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name] :
      List (Label × Term Name Label) → List (Label × Term Name Label) → Prop
    | nil : AlphaEqBranches [] []
    | cons (ℓ : Label) {M M' : Term Name Label} {bs bs' : List (Label × Term Name Label)}
        (hM : AlphaEq M M') (hbs : AlphaEqBranches bs bs') :
        AlphaEqBranches ((ℓ, M) :: bs) ((ℓ, M') :: bs')
end

/-- Characterization of `AlphaEqBranches` as `List.Forall₂` on labels and `AlphaEq` bodies. -/
theorem alphaEqBranches_iff_forall₂ {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (bs bs' : List (Label × Term Name Label)) :
    AlphaEqBranches bs bs' ↔
      List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ AlphaEq p.2 q.2) bs bs' := by
  constructor
  · intro h
    induction bs generalizing bs' with
    | nil => cases h; exact .nil
    | cons p bs ih =>
      cases h with
      | cons ℓ hM hbs => exact .cons ⟨rfl, hM⟩ (ih _ hbs)
  · intro h
    induction bs generalizing bs' with
    | nil => cases h; exact .nil
    | cons p bs ih =>
      rcases p with ⟨ℓ₁, M₁⟩
      cases h with
      | cons hp hrest =>
        rename_i q _
        rcases q with ⟨ℓ₂, M₂⟩
        rcases hp with ⟨hℓ, hM⟩
        cases hℓ
        exact .cons ℓ₁ hM (ih _ hrest)

private theorem alphaEqBranches_refl {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (bs : List (Label × Term Name Label))
    (h : ∀ p ∈ bs, AlphaEq p.2 p.2) : AlphaEqBranches bs bs := by
  induction bs with
  | nil => exact .nil
  | cons p bs ih =>
    rcases p with ⟨ℓ, N⟩
    exact .cons ℓ (h (ℓ, N) (by simp)) (ih fun q hq ↦ h q (by simp [hq]))

/-- Alpha-equivalence is reflexive. -/
theorem AlphaEq.refl {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) : AlphaEq M M := by
  induction M using Term.size_rec with
  | h M ih =>
    cases M with
    | var x => exact .var x
    | unit => exact .unit
    | newChan => exact .newChan
    | lam x M' => exact .lam x x M' M' ∅ fun z _ ↦ ih _ (by simp)
    | app M₁ M₂ => exact .app (ih M₁ (by simp; omega)) (ih M₂ (by simp; omega))
    | pair M₁ M₂ => exact .pair (ih M₁ (by simp; omega)) (ih M₂ (by simp; omega))
    | letPair x y M' N' =>
      exact .letPair x y x y M' M' N' N' ∅ (fun _ ↦ ∅) (ih M' (by simp; omega))
        fun z₁ _ z₂ _ ↦ ih _ (by simp; omega)
    | spawn M' => exact .spawn (ih M' (by simp))
    | send M' => exact .send (ih M' (by simp))
    | recv M' => exact .recv (ih M' (by simp))
    | select ℓ M' => exact .select ℓ (ih M' (by simp))
    | case M' bs =>
      exact .case (ih M' (by simp; omega))
        (alphaEqBranches_refl bs fun p hp ↦ ih p.2 (Term.size_lt_case_of_mem hp))
    | esub M₁ M₂ x =>
      exact .esub x x M₁ M₁ M₂ M₂ ∅ (ih M₂ (by simp; omega)) fun z _ ↦ ih _ (by simp; omega)
    | sendp M₁ M₂ => exact .sendp (ih M₁ (by simp; omega)) (ih M₂ (by simp; omega))

private theorem alphaEqBranches_symm {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {bs bs' : List (Label × Term Name Label)} (h : AlphaEqBranches bs bs')
    (ih : ∀ p ∈ bs, ∀ q : Label × Term Name Label, AlphaEq p.2 q.2 → AlphaEq q.2 p.2) :
    AlphaEqBranches bs' bs := by
  induction bs generalizing bs' with
  | nil => cases h; exact .nil
  | cons p bs ihbs =>
    cases h with
    | cons ℓ hM hbs =>
      exact .cons ℓ (ih (ℓ, _) (by simp) (ℓ, _) hM)
        (ihbs hbs fun q hq r hr ↦ ih q (by simp [hq]) r hr)

private theorem alphaEq_symm_aux {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (n : ℕ) :
    ∀ M M' : Term Name Label, M.size ≤ n → AlphaEq M M' → AlphaEq M' M := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M M' hsz h
    cases h with
    | var x => exact .var x
    | unit => exact .unit
    | newChan => exact .newChan
    | lam x x' M₁ M₁' s hbody =>
      simp only [Term.size_lam] at hsz
      exact .lam x' x M₁' M₁ s fun z hz ↦
        ih (M₁.perm (Equiv.swap x z)).size (by simp; omega) _ _ le_rfl (hbody z hz)
    | app h₁ h₂ =>
      simp only [Term.size_app] at hsz
      exact .app (ih _ (by omega) _ _ le_rfl h₁) (ih _ (by omega) _ _ le_rfl h₂)
    | pair h₁ h₂ =>
      simp only [Term.size_pair] at hsz
      exact .pair (ih _ (by omega) _ _ le_rfl h₁) (ih _ (by omega) _ _ le_rfl h₂)
    | letPair x y x' y' M₁ M₁' N₁ N₁' s₁ s₂ hM hN =>
      simp only [Term.size_letPair] at hsz
      refine .letPair x' y' x y M₁' M₁ N₁' N₁ s₁ s₂ (ih M₁.size (by omega) M₁ M₁' le_rfl hM) ?_
      intro z₁ hz₁ z₂ hz₂
      exact ih _ (by simp; omega) _ _ le_rfl (hN z₁ hz₁ z₂ hz₂)
    | spawn h₁ =>
      simp only [Term.size_spawn] at hsz
      exact .spawn (ih _ (by omega) _ _ le_rfl h₁)
    | send h₁ =>
      simp only [Term.size_send] at hsz
      exact .send (ih _ (by omega) _ _ le_rfl h₁)
    | recv h₁ =>
      simp only [Term.size_recv] at hsz
      exact .recv (ih _ (by omega) _ _ le_rfl h₁)
    | select ℓ h₁ =>
      simp only [Term.size_select] at hsz
      exact .select ℓ (ih _ (by omega) _ _ le_rfl h₁)
    | case hM hbs =>
      refine .case (ih _ (lt_of_lt_of_le (by simp; omega) hsz) _ _ le_rfl hM) ?_
      exact alphaEqBranches_symm hbs fun p hp q hq ↦
        ih p.2.size (lt_of_lt_of_le (Term.size_lt_case_of_mem hp) hsz) p.2 q.2 le_rfl hq
    | esub x x' M₁ M₁' N₁ N₁' s hN hM =>
      simp only [Term.size_esub] at hsz
      refine .esub x' x M₁' M₁ N₁' N₁ s (ih _ (by omega) _ _ le_rfl hN) ?_
      intro z hz
      exact ih _ (by simp; omega) _ _ le_rfl (hM z hz)
    | sendp h₁ h₂ =>
      simp only [Term.size_sendp] at hsz
      exact .sendp (ih _ (by omega) _ _ le_rfl h₁) (ih _ (by omega) _ _ le_rfl h₂)

/-- Alpha-equivalence is symmetric. -/
theorem AlphaEq.symm {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    {M M' : Term Name Label} (h : AlphaEq M M') : AlphaEq M' M :=
  alphaEq_symm_aux M.size M M' le_rfl h

private theorem alphaEqBranches_trans {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {bs₁ bs₂ bs₃ : List (Label × Term Name Label)}
    (h₁ : AlphaEqBranches bs₁ bs₂) (h₂ : AlphaEqBranches bs₂ bs₃)
    (ih : ∀ p ∈ bs₁, ∀ q r : Label × Term Name Label,
      AlphaEq p.2 q.2 → AlphaEq q.2 r.2 → AlphaEq p.2 r.2) :
    AlphaEqBranches bs₁ bs₃ := by
  induction bs₁ generalizing bs₂ bs₃ with
  | nil =>
    cases h₁
    cases h₂
    exact .nil
  | cons p bs₁' ihbs =>
    cases h₁ with
    | cons ℓ hM₁ hbs₁ =>
      cases h₂ with
      | cons _ hM₂ hbs₂ =>
        exact .cons ℓ (ih (ℓ, _) (by simp) (ℓ, _) (ℓ, _) hM₁ hM₂)
          (ihbs hbs₁ hbs₂ fun q hq r s hr₁ hr₂ ↦ ih q (by simp [hq]) r s hr₁ hr₂)

private theorem alphaEq_trans_aux {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (n : ℕ) :
    ∀ M₁ M₂ M₃ : Term Name Label, M₁.size ≤ n → AlphaEq M₁ M₂ → AlphaEq M₂ M₃ → AlphaEq M₁ M₃ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M₁ M₂ M₃ hsz h₁₂ h₂₃
    cases h₁₂ with
    | var x =>
      cases h₂₃
      exact .var x
    | unit =>
      cases h₂₃
      exact .unit
    | newChan =>
      cases h₂₃
      exact .newChan
    | lam x₁ x₂ M₁' M₂' s₁ hbody₁ =>
      cases h₂₃ with
      | lam _ x₃ _ M₃' s₂ hbody₂ =>
        simp only [Term.size_lam] at hsz
        refine .lam x₁ x₃ M₁' M₃' (s₁ ∪ s₂) fun z hz ↦ ?_
        simp only [Finset.mem_union, not_or] at hz
        exact ih (M₁'.perm (Equiv.swap x₁ z)).size (by simp; omega) _ _ _ le_rfl
          (hbody₁ z hz.1) (hbody₂ z hz.2)
    | app h₁ h₂ =>
      cases h₂₃ with
      | app h₁' h₂' =>
        simp only [Term.size_app] at hsz
        exact .app (ih _ (by omega) _ _ _ le_rfl h₁ h₁') (ih _ (by omega) _ _ _ le_rfl h₂ h₂')
    | pair h₁ h₂ =>
      cases h₂₃ with
      | pair h₁' h₂' =>
        simp only [Term.size_pair] at hsz
        exact .pair (ih _ (by omega) _ _ _ le_rfl h₁ h₁') (ih _ (by omega) _ _ _ le_rfl h₂ h₂')
    | letPair x₁ y₁ x₂ y₂ M₁' M₂' N₁' N₂' s₁ s₂ hM₁ hN₁ =>
      cases h₂₃ with
      | letPair _ _ x₃ y₃ _ M₃' _ N₃' s₁' s₂' hM₂ hN₂ =>
        simp only [Term.size_letPair] at hsz
        refine .letPair x₁ y₁ x₃ y₃ M₁' M₃' N₁' N₃' (s₁ ∪ s₁') (fun z ↦ s₂ z ∪ s₂' z)
          (ih M₁'.size (by omega) M₁' M₂' M₃' le_rfl hM₁ hM₂) ?_
        intro z₁ hz₁ z₂ hz₂
        simp only [Finset.mem_union, not_or] at hz₁ hz₂
        exact ih _ (by simp; omega) _ _ _ le_rfl
          (hN₁ z₁ hz₁.1 z₂ hz₂.1) (hN₂ z₁ hz₁.2 z₂ hz₂.2)
    | spawn h₁ =>
      cases h₂₃ with
      | spawn h₂ =>
        simp only [Term.size_spawn] at hsz
        exact .spawn (ih _ (by omega) _ _ _ le_rfl h₁ h₂)
    | send h₁ =>
      cases h₂₃ with
      | send h₂ =>
        simp only [Term.size_send] at hsz
        exact .send (ih _ (by omega) _ _ _ le_rfl h₁ h₂)
    | recv h₁ =>
      cases h₂₃ with
      | recv h₂ =>
        simp only [Term.size_recv] at hsz
        exact .recv (ih _ (by omega) _ _ _ le_rfl h₁ h₂)
    | select ℓ h₁ =>
      cases h₂₃ with
      | select _ h₂ =>
        simp only [Term.size_select] at hsz
        exact .select ℓ (ih _ (by omega) _ _ _ le_rfl h₁ h₂)
    | case hM₁ hbs₁ =>
      cases h₂₃ with
      | case hM₂ hbs₂ =>
        refine .case (ih _ (lt_of_lt_of_le (by simp; omega) hsz) _ _ _ le_rfl hM₁ hM₂) ?_
        exact alphaEqBranches_trans hbs₁ hbs₂ fun p hp q r h₁' h₂' ↦
          ih p.2.size (lt_of_lt_of_le (Term.size_lt_case_of_mem hp) hsz) p.2 q.2 r.2 le_rfl h₁' h₂'
    | esub x₁ x₂ M₁' M₂' N₁' N₂' s₁ hN₁ hM₁ =>
      cases h₂₃ with
      | esub _ x₃ _ M₃' _ N₃' s₂ hN₂ hM₂ =>
        simp only [Term.size_esub] at hsz
        refine .esub x₁ x₃ M₁' M₃' N₁' N₃' (s₁ ∪ s₂)
          (ih _ (by omega) _ _ _ le_rfl hN₁ hN₂) fun z hz ↦ ?_
        simp only [Finset.mem_union, not_or] at hz
        exact ih (M₁'.perm (Equiv.swap x₁ z)).size (by simp; omega) _ _ _ le_rfl
          (hM₁ z hz.1) (hM₂ z hz.2)
    | sendp h₁ h₂ =>
      cases h₂₃ with
      | sendp h₁' h₂' =>
        simp only [Term.size_sendp] at hsz
        exact .sendp (ih _ (by omega) _ _ _ le_rfl h₁ h₁') (ih _ (by omega) _ _ _ le_rfl h₂ h₂')

/-- Alpha-equivalence is transitive. -/
theorem AlphaEq.trans {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    {M₁ M₂ M₃ : Term Name Label} (h₁₂ : AlphaEq M₁ M₂) (h₂₃ : AlphaEq M₂ M₃) : AlphaEq M₁ M₃ :=
  alphaEq_trans_aux M₁.size M₁ M₂ M₃ le_rfl h₁₂ h₂₃

/-- Alpha-equivalence is an equivalence relation on `Term`. -/
theorem AlphaEq.equivalence {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name] :
    Equivalence (AlphaEq (Name := Name) (Label := Label)) :=
  ⟨AlphaEq.refl, AlphaEq.symm, AlphaEq.trans⟩

private theorem alphaEqBranches_perm {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (π : Equiv.Perm Name) {bs bs' : List (Label × Term Name Label)}
    (h : AlphaEqBranches bs bs')
    (ih : ∀ p ∈ bs, ∀ q : Label × Term Name Label,
      AlphaEq p.2 q.2 → AlphaEq (p.2.perm π) (q.2.perm π)) :
    AlphaEqBranches (bs.map (Prod.map id (Term.perm π)))
      (bs'.map (Prod.map id (Term.perm π))) := by
  induction bs generalizing bs' with
  | nil => cases h; exact .nil
  | cons p bs₁ ihbs =>
    cases h with
    | cons ℓ hM hbs =>
      simp only [List.map_cons, Prod.map_apply, id_eq]
      exact .cons ℓ (ih (ℓ, _) (by simp) (ℓ, _) hM)
        (ihbs hbs fun q hq r hr ↦ ih q (by simp [hq]) r hr)

private theorem swap_perm_apply {Name : Type u} [DecidableEq Name] (π : Equiv.Perm Name)
    (a b c : Name) : Equiv.swap (π a) b (π c) = π (Equiv.swap a (π⁻¹ b) c) := by
  by_cases h1 : c = a
  · subst h1; simp [Equiv.Perm.inv_def]
  · by_cases h2 : π c = b
    · have hc : c = π⁻¹ b := by rw [← h2]; simp [Equiv.Perm.inv_def]
      rw [h2, Equiv.swap_apply_right, hc, Equiv.swap_apply_right]
    · have hc : c ≠ π⁻¹ b := fun h ↦ h2 (by rw [h]; simp [Equiv.Perm.inv_def])
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (π.injective h)) h2,
        Equiv.swap_apply_of_ne_of_ne h1 hc]

private theorem alphaEq_perm_aux {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (π : Equiv.Perm Name) (n : ℕ) :
    ∀ M M' : Term Name Label, M.size ≤ n → AlphaEq M M' → AlphaEq (M.perm π) (M'.perm π) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M M' hsz h
    cases h with
    | var x => simp only [Term.perm_var]; exact .var (π x)
    | unit => simp only [Term.perm_unit]; exact .unit
    | newChan => simp only [Term.perm_newChan]; exact .newChan
    | lam x x' M₁ M₁' s hbody =>
      simp only [Term.size_lam] at hsz
      simp only [Term.perm_lam]
      refine .lam (π x) (π x') (M₁.perm π) (M₁'.perm π) (s.image π) fun z hz ↦ ?_
      have hpre : π⁻¹ z ∉ s := fun hmem ↦ hz (Finset.mem_image.mpr ⟨π⁻¹ z, hmem, by simp⟩)
      have hstep := ih (M₁.perm (Equiv.swap x (π⁻¹ z))).size (by simp; omega) _ _ le_rfl
        (hbody (π⁻¹ z) hpre)
      simpa only [Term.perm_swap_conj, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hstep
    | app h₁ h₂ =>
      simp only [Term.size_app] at hsz
      simp only [Term.perm_app]
      exact .app (ih _ (by omega) _ _ le_rfl h₁) (ih _ (by omega) _ _ le_rfl h₂)
    | pair h₁ h₂ =>
      simp only [Term.size_pair] at hsz
      simp only [Term.perm_pair]
      exact .pair (ih _ (by omega) _ _ le_rfl h₁) (ih _ (by omega) _ _ le_rfl h₂)
    | letPair x y x' y' M₁ M₁' N₁ N₁' s₁ s₂ hM hN =>
      simp only [Term.size_letPair] at hsz
      simp only [Term.perm_letPair]
      refine .letPair (π x) (π y) (π x') (π y') (M₁.perm π) (M₁'.perm π) (N₁.perm π) (N₁'.perm π)
        (s₁.image π) (fun z ↦ (s₂ (π⁻¹ z)).image π) (ih M₁.size (by omega) M₁ M₁' le_rfl hM) ?_
      intro z₁ hz₁ z₂ hz₂
      have hpre₁ : π⁻¹ z₁ ∉ s₁ := fun hmem ↦ hz₁ (Finset.mem_image.mpr ⟨π⁻¹ z₁, hmem, by simp⟩)
      have hpre₂ : π⁻¹ z₂ ∉ s₂ (π⁻¹ z₁) :=
        fun hmem ↦ hz₂ (Finset.mem_image.mpr ⟨π⁻¹ z₂, hmem, by simp⟩)
      have hstep := ih _ (by simp; omega) _ _ le_rfl (hN (π⁻¹ z₁) hpre₁ (π⁻¹ z₂) hpre₂)
      rw [Term.perm_swap_conj π, Term.perm_swap_conj π, Term.perm_swap_conj π,
        Term.perm_swap_conj π, ← swap_perm_apply π, ← swap_perm_apply π] at hstep
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hstep
      exact hstep
    | spawn h₁ =>
      simp only [Term.size_spawn] at hsz
      simp only [Term.perm_spawn]
      exact .spawn (ih _ (by omega) _ _ le_rfl h₁)
    | send h₁ =>
      simp only [Term.size_send] at hsz
      simp only [Term.perm_send]
      exact .send (ih _ (by omega) _ _ le_rfl h₁)
    | recv h₁ =>
      simp only [Term.size_recv] at hsz
      simp only [Term.perm_recv]
      exact .recv (ih _ (by omega) _ _ le_rfl h₁)
    | select ℓ h₁ =>
      simp only [Term.size_select] at hsz
      simp only [Term.perm_select]
      exact .select ℓ (ih _ (by omega) _ _ le_rfl h₁)
    | case hM hbs =>
      simp only [Term.perm_case]
      refine .case (ih _ (lt_of_lt_of_le (by simp; omega) hsz) _ _ le_rfl hM) ?_
      exact alphaEqBranches_perm π hbs fun p hp q hq ↦
        ih p.2.size (lt_of_lt_of_le (Term.size_lt_case_of_mem hp) hsz) p.2 q.2 le_rfl hq
    | esub x x' M₁ M₁' N₁ N₁' s hN hM =>
      simp only [Term.size_esub] at hsz
      simp only [Term.perm_esub]
      refine .esub (π x) (π x') (M₁.perm π) (M₁'.perm π) (N₁.perm π) (N₁'.perm π)
        (s.image π) (ih _ (by omega) _ _ le_rfl hN) fun z hz ↦ ?_
      have hpre : π⁻¹ z ∉ s := fun hmem ↦ hz (Finset.mem_image.mpr ⟨π⁻¹ z, hmem, by simp⟩)
      have hstep := ih (M₁.perm (Equiv.swap x (π⁻¹ z))).size (by simp; omega) _ _ le_rfl
        (hM (π⁻¹ z) hpre)
      simpa only [Term.perm_swap_conj, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hstep
    | sendp h₁ h₂ =>
      simp only [Term.size_sendp] at hsz
      simp only [Term.perm_sendp]
      exact .sendp (ih _ (by omega) _ _ le_rfl h₁) (ih _ (by omega) _ _ le_rfl h₂)

/-- Name permutations preserve alpha-equivalence. -/
theorem AlphaEq.perm {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (π : Equiv.Perm Name) {M M' : Term Name Label} (h : AlphaEq M M') :
    AlphaEq (M.perm π) (M'.perm π) :=
  alphaEq_perm_aux π M.size M M' le_rfl h

private theorem swap_eq_self_of_ne {Name : Type u} [DecidableEq Name] {a b u : Name}
    (ha : u ≠ a) (hb : u ≠ b) : Equiv.swap a b u = u :=
  Equiv.swap_apply_of_ne_of_ne ha hb

private theorem alphaEqBranches_mem_left {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {bs bs' : List (Label × Term Name Label)} (h : AlphaEqBranches bs bs')
    {p : Label × Term Name Label} (hp : p ∈ bs) :
    ∃ q ∈ bs', p.1 = q.1 ∧ AlphaEq p.2 q.2 := by
  induction bs generalizing bs' with
  | nil => cases hp
  | cons a bs ih =>
    cases h with
    | cons ℓ hM hbs =>
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨(ℓ, _), List.mem_cons_self, rfl, hM⟩
      · rcases ih hbs hp with ⟨q, hq, hℓ, hα⟩
        exact ⟨q, List.mem_cons_of_mem _ hq, hℓ, hα⟩

private theorem alphaEqBranches_mem_right {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {bs bs' : List (Label × Term Name Label)} (h : AlphaEqBranches bs bs')
    {q : Label × Term Name Label} (hq : q ∈ bs') :
    ∃ p ∈ bs, p.1 = q.1 ∧ AlphaEq p.2 q.2 := by
  induction bs generalizing bs' with
  | nil => cases h; cases hq
  | cons a bs ih =>
    cases h with
    | cons ℓ hM hbs =>
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨(ℓ, _), List.mem_cons_self, rfl, hM⟩
      · rcases ih hbs hq with ⟨p, hp, hℓ, hα⟩
        exact ⟨p, List.mem_cons_of_mem _ hp, hℓ, hα⟩

private theorem alphaEq_fn_subset_aux {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (n : ℕ) :
    ∀ M M' : Term Name Label, M.size ≤ n → AlphaEq M M' → M.fn ⊆ M'.fn := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M M' hsz h u hu
    cases h with
    | var x => exact hu
    | unit => exact hu
    | newChan => exact hu
    | lam x x' M₁ M₁' s hbody =>
      simp only [Term.size_lam] at hsz
      simp only [Term.fn_lam, Finset.mem_erase] at hu ⊢
      rcases hu with ⟨hux, huM⟩
      set z := freshName (s ∪ {x, x', u} ∪ M₁.fn ∪ M₁'.fn)
      have hz := freshName_notMem (s ∪ {x, x', u} ∪ M₁.fn ∪ M₁'.fn)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases hz with ⟨⟨⟨hzs, hzx, hzx', hzu⟩, _⟩, hzM'⟩
      have heq : (M₁.perm (Equiv.swap x z)).fn ⊆ (M₁'.perm (Equiv.swap x' z)).fn :=
        ih _ (by simp; omega) _ _ le_rfl (hbody z hzs)
      have hu1 : u ∈ (M₁.perm (Equiv.swap x z)).fn := by
        rw [Term.mem_fn_perm, Equiv.swap_inv, swap_eq_self_of_ne hux (Ne.symm hzu)]
        exact huM
      have hu2 := heq hu1
      rw [Term.mem_fn_perm, Equiv.swap_inv] at hu2
      have hux' : u ≠ x' := by
        intro hux'
        subst hux'
        rw [Equiv.swap_apply_left] at hu2
        exact hzM' hu2
      rw [swap_eq_self_of_ne hux' (Ne.symm hzu)] at hu2
      exact ⟨hux', hu2⟩
    | app h₁ h₂ =>
      simp only [Term.size_app] at hsz
      simp only [Term.fn_app, Finset.mem_union] at hu ⊢
      exact hu.elim (fun h ↦ Or.inl (ih _ (by omega) _ _ le_rfl h₁ h))
        (fun h ↦ Or.inr (ih _ (by omega) _ _ le_rfl h₂ h))
    | pair h₁ h₂ =>
      simp only [Term.size_pair] at hsz
      simp only [Term.fn_pair, Finset.mem_union] at hu ⊢
      exact hu.elim (fun h ↦ Or.inl (ih _ (by omega) _ _ le_rfl h₁ h))
        (fun h ↦ Or.inr (ih _ (by omega) _ _ le_rfl h₂ h))
    | letPair x y x' y' M₁ M₁' N₁ N₁' s₁ s₂ hM hN =>
      simp only [Term.size_letPair] at hsz
      simp only [Term.fn_letPair, Finset.mem_union, Finset.mem_erase] at hu ⊢
      rcases hu with huM | ⟨huy, hux, huN⟩
      · exact Or.inl (ih _ (by omega) _ _ le_rfl hM huM)
      · right
        set z₁ := freshName (s₁ ∪ {x, y, x', y', u} ∪ N₁.fn ∪ N₁'.fn)
        have hz₁ := freshName_notMem (s₁ ∪ {x, y, x', y', u} ∪ N₁.fn ∪ N₁'.fn)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz₁
        rcases hz₁ with ⟨⟨⟨hz₁s, hz₁x, hz₁y, hz₁x', hz₁y', hz₁u⟩, _⟩, hz₁N'⟩
        set y₁ := Equiv.swap x z₁ y
        set y₁' := Equiv.swap x' z₁ y'
        set z₂ := freshName (s₂ z₁ ∪ {x, y, x', y', z₁, y₁, y₁', u} ∪ N₁.fn ∪ N₁'.fn)
        have hz₂ := freshName_notMem (s₂ z₁ ∪ {x, y, x', y', z₁, y₁, y₁', u} ∪ N₁.fn ∪ N₁'.fn)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz₂
        rcases hz₂ with ⟨⟨⟨hz₂s, hz₂x, hz₂y, hz₂x', hz₂y', hz₂z₁, hz₂y₁, hz₂y₁', hz₂u⟩, _⟩, hz₂N'⟩
        have hy₁u : u ≠ y₁ := by
          dsimp [y₁]
          rw [Equiv.swap_apply_def]
          split_ifs
          · exact Ne.symm hz₁u
          · exact hux
          · exact huy
        have heq := ih _ (by simp; omega) _ _ le_rfl (hN z₁ hz₁s z₂ hz₂s)
        have hu1 : u ∈ ((N₁.perm (Equiv.swap x z₁)).perm (Equiv.swap y₁ z₂)).fn := by
          rw [Term.mem_fn_perm, Term.mem_fn_perm, Equiv.swap_inv, Equiv.swap_inv,
            swap_eq_self_of_ne hy₁u (Ne.symm hz₂u), swap_eq_self_of_ne hux (Ne.symm hz₁u)]
          exact huN
        have hu2 := heq hu1
        rw [Term.mem_fn_perm, Term.mem_fn_perm, Equiv.swap_inv, Equiv.swap_inv] at hu2
        have huy' : u ≠ y' := by
          intro h
          by_cases hxy' : x' = y'
          · have hy1eq : Equiv.swap x' z₁ y' = z₁ := by simp [hxy']
            have h2 : Equiv.swap z₁ z₂ u = x' := by
              rw [h, ← hxy']
              exact Equiv.swap_apply_of_ne_of_ne (by rw [hxy']; exact Ne.symm hz₁y')
                (by rw [hxy']; exact Ne.symm hz₂y')
            rw [hy1eq, h2, Equiv.swap_apply_left] at hu2
            exact hz₁N' hu2
          · have hy1eq : Equiv.swap x' z₁ y' = y' :=
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy') (Ne.symm hz₁y')
            rw [hy1eq, h, Equiv.swap_apply_left,
              swap_eq_self_of_ne hz₂x' hz₂z₁] at hu2
            exact hz₂N' hu2
        have hux' : u ≠ x' := by
          intro h
          have hy1eq : Equiv.swap x' z₁ y' = y' :=
            Equiv.swap_apply_of_ne_of_ne (fun eq ↦ huy' (h.trans eq.symm)) (Ne.symm hz₁y')
          have h2 : Equiv.swap y' z₂ u = x' := by
            rw [h]
            exact Equiv.swap_apply_of_ne_of_ne (fun eq ↦ huy' (h.trans eq)) (Ne.symm hz₂x')
          rw [hy1eq, h2, Equiv.swap_apply_left] at hu2
          exact hz₁N' hu2
        have hy₁'u : u ≠ y₁' := by
          dsimp [y₁']
          rw [Equiv.swap_apply_def]
          split_ifs
          · exact Ne.symm hz₁u
          · exact hux'
          · exact huy'
        rw [swap_eq_self_of_ne hy₁'u (Ne.symm hz₂u), swap_eq_self_of_ne hux' (Ne.symm hz₁u)] at hu2
        exact ⟨huy', hux', hu2⟩
    | spawn h₁ =>
      simp only [Term.size_spawn] at hsz
      simp only [Term.fn_spawn] at hu ⊢
      exact ih _ (by omega) _ _ le_rfl h₁ hu
    | send h₁ =>
      simp only [Term.size_send] at hsz
      simp only [Term.fn_send] at hu ⊢
      exact ih _ (by omega) _ _ le_rfl h₁ hu
    | recv h₁ =>
      simp only [Term.size_recv] at hsz
      simp only [Term.fn_recv] at hu ⊢
      exact ih _ (by omega) _ _ le_rfl h₁ hu
    | select ℓ h₁ =>
      simp only [Term.size_select] at hsz
      simp only [Term.fn_select] at hu ⊢
      exact ih _ (by omega) _ _ le_rfl h₁ hu
    | case hM hbs =>
      simp only [Term.fn_case, Finset.mem_union, Term.mem_foldr_fn_iff] at hu ⊢
      rcases hu with huM | ⟨p, hp, hup⟩
      · exact Or.inl (ih _ (lt_of_lt_of_le (by simp; omega) hsz) _ _ le_rfl hM huM)
      · right
        obtain ⟨q, hqmem, _, hα⟩ := alphaEqBranches_mem_left hbs hp
        exact ⟨q, hqmem, ih p.2.size (lt_of_lt_of_le (Term.size_lt_case_of_mem hp) hsz)
          p.2 q.2 le_rfl hα hup⟩
    | esub x x' M₁ M₁' N₁ N₁' s hN hM =>
      simp only [Term.size_esub] at hsz
      simp only [Term.fn_esub, Finset.mem_union, Finset.mem_erase] at hu ⊢
      rcases hu with ⟨hux, huM⟩ | huN
      · left
        set z := freshName (s ∪ {x, x', u} ∪ M₁.fn ∪ M₁'.fn)
        have hz := freshName_notMem (s ∪ {x, x', u} ∪ M₁.fn ∪ M₁'.fn)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rcases hz with ⟨⟨⟨hzs, hzx, hzx', hzu⟩, _⟩, hzM'⟩
        have heq : (M₁.perm (Equiv.swap x z)).fn ⊆ (M₁'.perm (Equiv.swap x' z)).fn :=
          ih _ (by simp; omega) _ _ le_rfl (hM z hzs)
        have hu1 : u ∈ (M₁.perm (Equiv.swap x z)).fn := by
          rw [Term.mem_fn_perm, Equiv.swap_inv, swap_eq_self_of_ne hux (Ne.symm hzu)]
          exact huM
        have hu2 := heq hu1
        rw [Term.mem_fn_perm, Equiv.swap_inv] at hu2
        have hux' : u ≠ x' := by
          intro hux'
          subst hux'
          rw [Equiv.swap_apply_left] at hu2
          exact hzM' hu2
        rw [swap_eq_self_of_ne hux' (Ne.symm hzu)] at hu2
        exact ⟨hux', hu2⟩
      · exact Or.inr (ih _ (by omega) _ _ le_rfl hN huN)
    | sendp h₁ h₂ =>
      simp only [Term.size_sendp] at hsz
      simp only [Term.fn_sendp, Finset.mem_union] at hu ⊢
      exact hu.elim (fun h ↦ Or.inl (ih _ (by omega) _ _ le_rfl h₁ h))
        (fun h ↦ Or.inr (ih _ (by omega) _ _ le_rfl h₂ h))

/-- Alpha-equivalent terms have identical free-name finsets. -/
theorem AlphaEq.fn_eq {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    {M M' : Term Name Label} (h : AlphaEq M M') : M.fn = M'.fn :=
  Finset.Subset.antisymm (alphaEq_fn_subset_aux M.size M M' le_rfl h)
    (alphaEq_fn_subset_aux M'.size M' M le_rfl h.symm)

private theorem isSourceTerm_perm_iff {Name : Type u} {Label : Type v} (π : Equiv.Perm Name)
    (M : Term Name Label) : (M.perm π).IsSourceTerm ↔ M.IsSourceTerm := by
  induction M using Term.size_rec with
  | h M ih =>
    cases M with
    | var | unit | newChan => simp
    | lam _ M' | spawn M' | send M' | recv M' | select _ M' =>
      simp [ih M' (by simp)]
    | app M₁ M₂ | pair M₁ M₂ | letPair _ _ M₁ M₂ =>
      simp [ih M₁ (by simp; omega), ih M₂ (by simp; omega)]
    | case M' bs =>
      simp only [Term.perm_case, Term.isSourceTerm_case, List.mem_map]
      constructor
      · rintro ⟨hM, hbs⟩
        refine ⟨(ih M' (by simp; omega)).mp hM, fun p hp ↦ ?_⟩
        exact (ih p.2 (Term.size_lt_case_of_mem hp)).mp (hbs _ ⟨p, hp, rfl⟩)
      · rintro ⟨hM, hbs⟩
        refine ⟨(ih M' (by simp; omega)).mpr hM, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        exact (ih p.2 (Term.size_lt_case_of_mem hp)).mpr (hbs p hp)
    | esub | sendp => simp

private theorem alphaEq_isSource_aux {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (n : ℕ) :
    ∀ M M' : Term Name Label, M.size ≤ n → AlphaEq M M' →
      (M.IsSourceTerm ↔ M'.IsSourceTerm) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M M' hsz h
    cases h with
    | var | unit | newChan => simp
    | lam x x' M₁ M₁' s hbody =>
      simp only [Term.size_lam] at hsz
      set z := freshName s
      have hz := ih _ (by simp; omega) _ _ le_rfl (hbody z (freshName_notMem s))
      simpa [isSourceTerm_perm_iff] using hz
    | app h₁ h₂ =>
      simp only [Term.size_app] at hsz
      simp [ih _ (by omega) _ _ le_rfl h₁, ih _ (by omega) _ _ le_rfl h₂]
    | pair h₁ h₂ =>
      simp only [Term.size_pair] at hsz
      simp [ih _ (by omega) _ _ le_rfl h₁, ih _ (by omega) _ _ le_rfl h₂]
    | letPair x y x' y' M₁ M₁' N₁ N₁' s₁ s₂ hM hN =>
      simp only [Term.size_letPair] at hsz
      set z₁ := freshName s₁
      set z₂ := freshName (s₂ z₁)
      have hM' := ih _ (by omega) _ _ le_rfl hM
      have hN' := ih _ (by simp; omega) _ _ le_rfl
        (hN z₁ (freshName_notMem s₁) z₂ (freshName_notMem (s₂ z₁)))
      simp only [isSourceTerm_perm_iff] at hN'
      simp [hM', hN']
    | spawn h₁ =>
      simp only [Term.size_spawn] at hsz
      simpa using ih _ (by omega) _ _ le_rfl h₁
    | send h₁ =>
      simp only [Term.size_send] at hsz
      simpa using ih _ (by omega) _ _ le_rfl h₁
    | recv h₁ =>
      simp only [Term.size_recv] at hsz
      simpa using ih _ (by omega) _ _ le_rfl h₁
    | select ℓ h₁ =>
      simp only [Term.size_select] at hsz
      simpa using ih _ (by omega) _ _ le_rfl h₁
    | case hM hbs =>
      simp only [Term.isSourceTerm_case]
      have hM' := ih _ (lt_of_lt_of_le (by simp; omega) hsz) _ _ le_rfl hM
      constructor
      · rintro ⟨hMs, hbs'⟩
        refine ⟨hM'.mp hMs, fun q hq ↦ ?_⟩
        obtain ⟨p, hp, _, hα⟩ := alphaEqBranches_mem_right hbs hq
        exact (ih p.2.size (lt_of_lt_of_le (Term.size_lt_case_of_mem hp) hsz)
          p.2 q.2 le_rfl hα).mp (hbs' p hp)
      · rintro ⟨hMs, hbs'⟩
        refine ⟨hM'.mpr hMs, fun p hp ↦ ?_⟩
        obtain ⟨q, hq, _, hα⟩ := alphaEqBranches_mem_left hbs hp
        exact (ih p.2.size (lt_of_lt_of_le (Term.size_lt_case_of_mem hp) hsz)
          p.2 q.2 le_rfl hα).mpr (hbs' q hq)
    | esub | sendp => simp

/-- Alpha-equivalence preserves the source-term predicate `IsSourceTerm`. -/
theorem AlphaEq.isSourceTerm_iff {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    {M M' : Term Name Label} (h : AlphaEq M M') :
    M.IsSourceTerm ↔ M'.IsSourceTerm :=
  alphaEq_isSource_aux M.size M M' le_rfl h

/-- Non-vacuity witness showing nontrivial alpha-equivalent and non-alpha-equivalent terms. -/
theorem exists_alphaEq_nontrivial {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] :
    ∃ (x y : Name), x ≠ y ∧
      AlphaEq (.lam x (.var x) : Term Name Label) (.lam y (.var y)) ∧
      ¬ AlphaEq (.lam x (.var x) : Term Name Label) (.lam x .unit) := by
  set x : Name := freshName ∅
  set y : Name := freshName {x}
  have hxy : x ≠ y := fun h ↦ freshName_notMem {x} (Finset.mem_singleton.mpr h.symm)
  refine ⟨x, y, hxy,
    .lam x y (.var x) (.var y) ∅ fun z _ ↦ by
      simp only [Term.perm_var, Equiv.swap_apply_left]
      exact .var z,
    ?_⟩
  rintro ⟨⟩
  rename_i s hbody
  have hz := hbody (freshName s) (freshName_notMem s)
  simp only [Term.perm_var, Term.perm_unit] at hz
  cases hz

/-! ### Capture-Avoiding Term and Name Substitution -/

namespace Term

/-- Capture-avoiding substitution `M.substTerm x N` replacing free occurrences of `x` in `M`
by `N`. -/
noncomputable def substTerm {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) (x : Name) (N : Term Name Label) : Term Name Label :=
  match M with
  | .var y => if y = x then N else .var y
  | .unit => .unit
  | .newChan => .newChan
  | .lam y M' =>
    if y = x then .lam y M'
    else if y ∈ N.fn then
      let w := freshName ({x} ∪ N.fn ∪ M'.fn)
      .lam w ((M'.perm (Equiv.swap y w)).substTerm x N)
    else .lam y (M'.substTerm x N)
  | .app M₁ M₂ => .app (M₁.substTerm x N) (M₂.substTerm x N)
  | .pair M₁ M₂ => .pair (M₁.substTerm x N) (M₂.substTerm x N)
  | .letPair y₁ y₂ M' P =>
    let M'' := M'.substTerm x N
    if x = y₁ ∨ x = y₂ then .letPair y₁ y₂ M'' P
    else if y₁ ∈ N.fn ∨ y₂ ∈ N.fn then
      let w₁ := freshName ({x, y₁, y₂} ∪ N.fn ∪ P.fn)
      let w₂ := freshName ({x, y₁, y₂, w₁} ∪ N.fn ∪ P.fn)
      let y₁' := Equiv.swap y₁ w₁ y₂
      let P₁ := (P.perm (Equiv.swap y₁ w₁)).perm (Equiv.swap y₁' w₂)
      .letPair w₁ w₂ M'' (P₁.substTerm x N)
    else .letPair y₁ y₂ M'' (P.substTerm x N)
  | .spawn M' => .spawn (M'.substTerm x N)
  | .send M' => .send (M'.substTerm x N)
  | .recv M' => .recv (M'.substTerm x N)
  | .select ℓ M' => .select ℓ (M'.substTerm x N)
  | .case M' bs =>
    .case (M'.substTerm x N) (bs.attach.map fun p ↦ (p.1.1, p.1.2.substTerm x N))
  | .esub M' P y =>
    let P' := P.substTerm x N
    if y = x then .esub M' P' y
    else if y ∈ N.fn then
      let w := freshName ({x} ∪ N.fn ∪ M'.fn)
      .esub ((M'.perm (Equiv.swap y w)).substTerm x N) P' w
    else .esub (M'.substTerm x N) P' y
  | .sendp M₁ M₂ => .sendp (M₁.substTerm x N) (M₂.substTerm x N)
termination_by M.size
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | (have := Term.size_lt_case_of_mem (M := M') p.2; simp at this ⊢; omega)

private lemma attach_map_snd_substTerm {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (x : Name) (N : Term Name Label) (bs : List (Label × Term Name Label)) :
    (bs.attach.map fun p ↦ (p.1.1, p.1.2.substTerm x N)) =
      bs.map (Prod.map id fun P ↦ P.substTerm x N) := by
  induction bs with
  | nil => rfl
  | cons p bs ih => rcases p with ⟨_, _⟩; simp [List.attach_cons, Function.comp_def, ih]

@[simp] theorem substTerm_var_self {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (x : Name) (N : Term Name Label) :
    (Term.var x).substTerm x N = N := by rw [substTerm]; simp

@[simp] theorem substTerm_var_ne {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {x y : Name} (h : y ≠ x) (N : Term Name Label) :
    (Term.var y).substTerm x N = .var y := by rw [substTerm]; simp [h]

@[simp] theorem substTerm_unit {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x : Name) (N : Term Name Label) : (Term.unit : Term Name Label).substTerm x N = .unit := by
  rw [substTerm]

@[simp] theorem substTerm_newChan {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (x : Name) (N : Term Name Label) :
    (Term.newChan : Term Name Label).substTerm x N = .newChan := by rw [substTerm]

@[simp] theorem substTerm_lam_self {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (x : Name) (M N : Term Name Label) :
    (Term.lam x M).substTerm x N = .lam x M := by rw [substTerm]; simp

@[simp] theorem substTerm_lam_of_ne_notMem {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {x y : Name} (hyx : y ≠ x) {M N : Term Name Label} (hmem : y ∉ N.fn) :
    (Term.lam y M).substTerm x N = .lam y (M.substTerm x N) := by
  rw [substTerm]; simp [hyx, hmem]

theorem substTerm_lam_of_ne_mem {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    {x y : Name} (hyx : y ≠ x) {M N : Term Name Label} (hmem : y ∈ N.fn) :
    (Term.lam y M).substTerm x N =
      let w := freshName ({x} ∪ N.fn ∪ M.fn)
      .lam w ((M.perm (Equiv.swap y w)).substTerm x N) := by
  rw [substTerm]; simp [hyx, hmem]

@[simp] theorem substTerm_app {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x : Name) (M₁ M₂ N : Term Name Label) :
    (Term.app M₁ M₂).substTerm x N = .app (M₁.substTerm x N) (M₂.substTerm x N) := by
  rw [substTerm]

@[simp] theorem substTerm_pair {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x : Name) (M₁ M₂ N : Term Name Label) :
    (Term.pair M₁ M₂).substTerm x N = .pair (M₁.substTerm x N) (M₂.substTerm x N) := by
  rw [substTerm]

@[simp] theorem substTerm_letPair_of_mem {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {x y₁ y₂ : Name} (hmem : x = y₁ ∨ x = y₂) (M P N : Term Name Label) :
    (Term.letPair y₁ y₂ M P).substTerm x N = .letPair y₁ y₂ (M.substTerm x N) P := by
  rw [substTerm]; simp [hmem]

@[simp] theorem substTerm_letPair_of_notMem {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {x y₁ y₂ : Name} (hx₁ : x ≠ y₁) (hx₂ : x ≠ y₂) {M P N : Term Name Label}
    (hy₁ : y₁ ∉ N.fn) (hy₂ : y₂ ∉ N.fn) :
    (Term.letPair y₁ y₂ M P).substTerm x N =
      .letPair y₁ y₂ (M.substTerm x N) (P.substTerm x N) := by
  rw [substTerm]; simp [hx₁, hx₂, hy₁, hy₂]

theorem substTerm_letPair_of_fresh {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {x y₁ y₂ : Name} (hx₁ : x ≠ y₁) (hx₂ : x ≠ y₂) {M P N : Term Name Label}
    (hmem : y₁ ∈ N.fn ∨ y₂ ∈ N.fn) :
    (Term.letPair y₁ y₂ M P).substTerm x N =
      let w₁ := freshName ({x, y₁, y₂} ∪ N.fn ∪ P.fn)
      let w₂ := freshName ({x, y₁, y₂, w₁} ∪ N.fn ∪ P.fn)
      let y₁' := Equiv.swap y₁ w₁ y₂
      let P₁ := (P.perm (Equiv.swap y₁ w₁)).perm (Equiv.swap y₁' w₂)
      .letPair w₁ w₂ (M.substTerm x N) (P₁.substTerm x N) := by
  rw [substTerm]; simp [hx₁, hx₂, hmem]

@[simp] theorem substTerm_spawn {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x : Name) (M N : Term Name Label) :
    (Term.spawn M).substTerm x N = .spawn (M.substTerm x N) := by rw [substTerm]

@[simp] theorem substTerm_send {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x : Name) (M N : Term Name Label) :
    (Term.send M).substTerm x N = .send (M.substTerm x N) := by rw [substTerm]

@[simp] theorem substTerm_recv {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x : Name) (M N : Term Name Label) :
    (Term.recv M).substTerm x N = .recv (M.substTerm x N) := by rw [substTerm]

@[simp] theorem substTerm_select {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (x : Name) (ℓ : Label) (M N : Term Name Label) :
    (Term.select ℓ M).substTerm x N = .select ℓ (M.substTerm x N) := by rw [substTerm]

@[simp] theorem substTerm_case {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x : Name) (M : Term Name Label) (bs : List (Label × Term Name Label)) (N : Term Name Label) :
    (Term.case M bs).substTerm x N =
      .case (M.substTerm x N) (bs.map (Prod.map id fun P ↦ P.substTerm x N)) := by
  rw [substTerm, attach_map_snd_substTerm]

@[simp] theorem substTerm_esub_self {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (x : Name) (M P N : Term Name Label) :
    (Term.esub M P x).substTerm x N = .esub M (P.substTerm x N) x := by rw [substTerm]; simp

@[simp] theorem substTerm_esub_of_ne_notMem {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {x y : Name} (hyx : y ≠ x) {M P N : Term Name Label} (hmem : y ∉ N.fn) :
    (Term.esub M P y).substTerm x N = .esub (M.substTerm x N) (P.substTerm x N) y := by
  rw [substTerm]; simp [hyx, hmem]

theorem substTerm_esub_of_ne_mem {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {x y : Name} (hyx : y ≠ x) {M P N : Term Name Label} (hmem : y ∈ N.fn) :
    (Term.esub M P y).substTerm x N =
      let w := freshName ({x} ∪ N.fn ∪ M.fn)
      .esub ((M.perm (Equiv.swap y w)).substTerm x N) (P.substTerm x N) w := by
  rw [substTerm]; simp [hyx, hmem]

@[simp] theorem substTerm_sendp {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x : Name) (M₁ M₂ N : Term Name Label) :
    (Term.sendp M₁ M₂).substTerm x N = .sendp (M₁.substTerm x N) (M₂.substTerm x N) := by
  rw [substTerm]

/-- Definitional unfolding of `Term.substTerm`. -/
theorem substTerm_def {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) (x : Name) (N : Term Name Label) :
    M.substTerm x N = match M with
      | .var y => if y = x then N else .var y
      | .unit => .unit
      | .newChan => .newChan
      | .lam y M' =>
        if y = x then .lam y M'
        else if y ∈ N.fn then
          let w := freshName ({x} ∪ N.fn ∪ M'.fn)
          .lam w ((M'.perm (Equiv.swap y w)).substTerm x N)
        else .lam y (M'.substTerm x N)
      | .app M₁ M₂ => .app (M₁.substTerm x N) (M₂.substTerm x N)
      | .pair M₁ M₂ => .pair (M₁.substTerm x N) (M₂.substTerm x N)
      | .letPair y₁ y₂ M' P =>
        let M'' := M'.substTerm x N
        if x = y₁ ∨ x = y₂ then .letPair y₁ y₂ M'' P
        else if y₁ ∈ N.fn ∨ y₂ ∈ N.fn then
          let w₁ := freshName ({x, y₁, y₂} ∪ N.fn ∪ P.fn)
          let w₂ := freshName ({x, y₁, y₂, w₁} ∪ N.fn ∪ P.fn)
          let y₁' := Equiv.swap y₁ w₁ y₂
          let P₁ := (P.perm (Equiv.swap y₁ w₁)).perm (Equiv.swap y₁' w₂)
          .letPair w₁ w₂ M'' (P₁.substTerm x N)
        else .letPair y₁ y₂ M'' (P.substTerm x N)
      | .spawn M' => .spawn (M'.substTerm x N)
      | .send M' => .send (M'.substTerm x N)
      | .recv M' => .recv (M'.substTerm x N)
      | .select ℓ M' => .select ℓ (M'.substTerm x N)
      | .case M' bs =>
        .case (M'.substTerm x N) (bs.map (Prod.map id fun P ↦ P.substTerm x N))
      | .esub M' P y =>
        let P' := P.substTerm x N
        if y = x then .esub M' P' y
        else if y ∈ N.fn then
          let w := freshName ({x} ∪ N.fn ∪ M'.fn)
          .esub ((M'.perm (Equiv.swap y w)).substTerm x N) P' w
        else .esub (M'.substTerm x N) P' y
      | .sendp M₁ M₂ => .sendp (M₁.substTerm x N) (M₂.substTerm x N) := by
  cases M with
  | var y => by_cases h : y = x <;> simp [h]
  | lam y M' =>
    by_cases h1 : y = x
    · simp [h1]
    · by_cases h2 : y ∈ N.fn
      · simp [h1, h2, substTerm_lam_of_ne_mem]
      · simp [h1, h2]
  | letPair y₁ y₂ M' P =>
    by_cases h1 : x = y₁ ∨ x = y₂
    · simp [h1]
    · rcases not_or.mp h1 with ⟨hx₁, hx₂⟩
      by_cases h2 : y₁ ∈ N.fn ∨ y₂ ∈ N.fn
      · simp [h1, h2, substTerm_letPair_of_fresh hx₁ hx₂ h2]
      · rcases not_or.mp h2 with ⟨hy₁, hy₂⟩
        simp [hx₁, hx₂, hy₁, hy₂]
  | esub M' P y =>
    by_cases h1 : y = x
    · simp [h1]
    · by_cases h2 : y ∈ N.fn
      · simp [h1, h2, substTerm_esub_of_ne_mem]
      · simp [h1, h2]
  | _ => simp

/-- Capture-avoiding name substitution `M.substName x y` replacing free `x` by `y`. -/
noncomputable def substName {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) (x y : Name) : Term Name Label :=
  M.substTerm x (.var y)

/-- Expansion of `Term.substName` in terms of `Term.substTerm`. -/
theorem substName_eq_substTerm {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) (x y : Name) : M.substName x y = M.substTerm x (.var y) := by
  rw [substName]

@[simp] theorem substName_var_self {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (x y : Name) : (Term.var x : Term Name Label).substName x y = .var y := by
  simp [substName_eq_substTerm]

@[simp] theorem substName_var_ne {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] {x z : Name} (h : z ≠ x) (y : Name) :
    (Term.var z : Term Name Label).substName x y = .var z := by
  simp [substName_eq_substTerm, h]

@[simp] theorem substName_unit {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x y : Name) : (Term.unit : Term Name Label).substName x y = .unit := by
  simp [substName_eq_substTerm]

@[simp] theorem substName_newChan {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (x y : Name) :
    (Term.newChan : Term Name Label).substName x y = .newChan := by
  simp [substName_eq_substTerm]

@[simp] theorem substName_app {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x y : Name) (M₁ M₂ : Term Name Label) :
    (Term.app M₁ M₂).substName x y = .app (M₁.substName x y) (M₂.substName x y) := by
  simp [substName_eq_substTerm]

@[simp] theorem substName_pair {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x y : Name) (M₁ M₂ : Term Name Label) :
    (Term.pair M₁ M₂).substName x y = .pair (M₁.substName x y) (M₂.substName x y) := by
  simp [substName_eq_substTerm]

@[simp] theorem substName_spawn {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x y : Name) (M : Term Name Label) :
    (Term.spawn M).substName x y = .spawn (M.substName x y) := by
  simp [substName_eq_substTerm]

@[simp] theorem substName_send {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x y : Name) (M : Term Name Label) :
    (Term.send M).substName x y = .send (M.substName x y) := by
  simp [substName_eq_substTerm]

@[simp] theorem substName_recv {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x y : Name) (M : Term Name Label) :
    (Term.recv M).substName x y = .recv (M.substName x y) := by
  simp [substName_eq_substTerm]

@[simp] theorem substName_select {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (x y : Name) (ℓ : Label) (M : Term Name Label) :
    (Term.select ℓ M).substName x y = .select ℓ (M.substName x y) := by
  simp [substName_eq_substTerm]

@[simp] theorem substName_case {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x y : Name) (M : Term Name Label) (bs : List (Label × Term Name Label)) :
    (Term.case M bs).substName x y =
      .case (M.substName x y) (bs.map (Prod.map id fun P ↦ P.substName x y)) := by
  simp [substName_eq_substTerm]

@[simp] theorem substName_sendp {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (x y : Name) (M₁ M₂ : Term Name Label) :
    (Term.sendp M₁ M₂).substName x y = .sendp (M₁.substName x y) (M₂.substName x y) := by
  simp [substName_eq_substTerm]

/-- Substituting a variable for itself leaves every term identically unchanged. -/
@[simp] theorem substTerm_id {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) (x : Name) : M.substTerm x (.var x) = M := by
  induction M using size_rec with
  | h M ih =>
    cases M with
    | var y => by_cases h : y = x <;> simp [h]
    | unit | newChan => simp
    | lam y M' =>
      by_cases h : y = x
      · subst h; simp
      · have hnot : y ∉ (Term.var x : Term Name Label).fn := by simpa using h
        rw [substTerm_lam_of_ne_notMem h hnot, ih M' (by simp)]
    | app M₁ M₂ => simp [ih M₁ (by simp; omega), ih M₂ (by simp; omega)]
    | pair M₁ M₂ => simp [ih M₁ (by simp; omega), ih M₂ (by simp; omega)]
    | letPair y₁ y₂ M' P =>
      by_cases h : x = y₁ ∨ x = y₂
      · rw [substTerm_letPair_of_mem h, ih M' (by simp; omega)]
      · rcases not_or.mp h with ⟨hx₁, hx₂⟩
        rw [substTerm_letPair_of_notMem hx₁ hx₂ (by simpa using Ne.symm hx₁)
          (by simpa using Ne.symm hx₂), ih M' (by simp; omega), ih P (by simp; omega)]
    | spawn M' | send M' | recv M' | select _ M' => simp [ih M' (by simp)]
    | case M' bs =>
      simp only [substTerm_case, ih M' (by simp; omega), Term.case.injEq, true_and]
      calc
        bs.map (Prod.map id fun P ↦ P.substTerm x (.var x))
          = bs.map id :=
            List.map_congr_left fun p hp ↦ Prod.ext rfl (ih p.2 (size_lt_case_of_mem hp))
        _ = bs := List.map_id _
    | esub M' P y =>
      by_cases h : y = x
      · subst h; rw [substTerm_esub_self, ih P (by simp; omega)]
      · have hnot : y ∉ (Term.var x : Term Name Label).fn := by simpa using h
        rw [substTerm_esub_of_ne_notMem h hnot, ih M' (by simp; omega), ih P (by simp; omega)]
    | sendp M₁ M₂ => simp [ih M₁ (by simp; omega), ih M₂ (by simp; omega)]

/-- Renaming a variable to itself leaves every term identically unchanged. -/
@[simp] theorem substName_id {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) (x : Name) : M.substName x x = M := by
  rw [substName_eq_substTerm, substTerm_id]

private theorem fn_substTerm_subset_aux {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (n : ℕ) :
    ∀ M : Term Name Label, M.size ≤ n → ∀ (x : Name) (N : Term Name Label),
      (M.substTerm x N).fn ⊆ M.fn.erase x ∪ N.fn := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hsz x N u hu
    cases M with
    | var y =>
      by_cases hyx : y = x
      · subst hyx
        simp only [substTerm_var_self] at hu
        exact Finset.mem_union.mpr (Or.inr hu)
      · simp only [substTerm_var_ne hyx, fn_var, Finset.mem_singleton] at hu
        subst hu
        simp [hyx]
    | unit | newChan => simp at hu
    | lam y M' =>
      simp only [size_lam] at hsz
      by_cases hyx : y = x
      · rw [hyx, substTerm_lam_self] at hu
        simp only [hyx, fn_lam, Finset.mem_union, Finset.mem_erase] at hu ⊢
        exact Or.inl ⟨hu.1, hu.1, hu.2⟩
      · by_cases hmem : y ∈ N.fn
        · rw [substTerm_lam_of_ne_mem hyx hmem] at hu
          dsimp only at hu
          set w := freshName ({x} ∪ N.fn ∪ M'.fn)
          have hw := freshName_notMem ({x} ∪ N.fn ∪ M'.fn)
          simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hw
          rcases hw with ⟨⟨hwx, hwN⟩, hwM'⟩
          simp only [fn_lam, Finset.mem_erase] at hu
          rcases hu with ⟨huw, huSub⟩
          have hsub := ih _ (by simp; omega) _ le_rfl x N huSub
          simp only [fn_lam, Finset.mem_union, Finset.mem_erase] at hsub ⊢
          rcases hsub with ⟨hux, huPerm⟩ | huN
          · left
            rw [mem_fn_perm, Equiv.swap_inv] at huPerm
            have huy : u ≠ y := by
              intro huy
              subst huy
              rw [Equiv.swap_apply_left] at huPerm
              exact hwM' huPerm
            rw [swap_eq_self_of_ne huy huw] at huPerm
            exact ⟨hux, huy, huPerm⟩
          · exact Or.inr huN
        · rw [substTerm_lam_of_ne_notMem hyx hmem] at hu
          simp only [fn_lam, Finset.mem_erase] at hu
          have hsub := ih M'.size (by omega) M' le_rfl x N hu.2
          simp only [fn_lam, Finset.mem_union, Finset.mem_erase] at hsub ⊢
          rcases hsub with ⟨hux, huM'⟩ | huN
          · exact Or.inl ⟨hux, hu.1, huM'⟩
          · exact Or.inr huN
    | app M₁ M₂ =>
      simp only [size_app] at hsz
      simp only [substTerm_app, fn_app, Finset.mem_union] at hu ⊢
      rcases hu with h₁ | h₂
      · rcases Finset.mem_union.mp (ih M₁.size (by omega) M₁ le_rfl x N h₁) with h | h
        · exact Or.inl (by simp_all)
        · exact Or.inr h
      · rcases Finset.mem_union.mp (ih M₂.size (by omega) M₂ le_rfl x N h₂) with h | h
        · exact Or.inl (by simp_all)
        · exact Or.inr h
    | pair M₁ M₂ =>
      simp only [size_pair] at hsz
      simp only [substTerm_pair, fn_pair, Finset.mem_union] at hu ⊢
      rcases hu with h₁ | h₂
      · rcases Finset.mem_union.mp (ih M₁.size (by omega) M₁ le_rfl x N h₁) with h | h
        · exact Or.inl (by simp_all)
        · exact Or.inr h
      · rcases Finset.mem_union.mp (ih M₂.size (by omega) M₂ le_rfl x N h₂) with h | h
        · exact Or.inl (by simp_all)
        · exact Or.inr h
    | letPair y₁ y₂ M' P =>
      simp only [size_letPair] at hsz
      by_cases hxy : x = y₁ ∨ x = y₂
      · rw [substTerm_letPair_of_mem hxy] at hu
        simp only [fn_letPair, Finset.mem_union, Finset.mem_erase] at hu ⊢
        rcases hu with huM | ⟨huy₂, huy₁, huP⟩
        · rcases Finset.mem_union.mp (ih M'.size (by omega) M' le_rfl x N huM) with h | h
          · simp only [Finset.mem_erase] at h
            exact Or.inl ⟨h.1, Or.inl h.2⟩
          · exact Or.inr h
        · left
          refine ⟨?_, Or.inr ⟨huy₂, huy₁, huP⟩⟩
          intro hux
          subst hux
          rcases hxy with rfl | rfl <;> contradiction
      · rcases not_or.mp hxy with ⟨hx₁, hx₂⟩
        by_cases hyN : y₁ ∈ N.fn ∨ y₂ ∈ N.fn
        · rw [substTerm_letPair_of_fresh hx₁ hx₂ hyN] at hu
          dsimp only at hu
          set w₁ := freshName ({x, y₁, y₂} ∪ N.fn ∪ P.fn)
          set w₂ := freshName ({x, y₁, y₂, w₁} ∪ N.fn ∪ P.fn)
          set y₁' := Equiv.swap y₁ w₁ y₂
          have hw₁ := freshName_notMem ({x, y₁, y₂} ∪ N.fn ∪ P.fn)
          have hw₂ := freshName_notMem ({x, y₁, y₂, w₁} ∪ N.fn ∪ P.fn)
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁ hw₂
          rcases hw₁ with ⟨⟨⟨hw₁x, hw₁y₁, hw₁y₂⟩, hw₁N⟩, hw₁P⟩
          rcases hw₂ with ⟨⟨⟨hw₂x, hw₂y₁, hw₂y₂, hw₂w₁⟩, hw₂N⟩, hw₂P⟩
          simp only [fn_letPair, Finset.mem_union, Finset.mem_erase] at hu ⊢
          rcases hu with huM | ⟨huw₂, huw₁, huSub⟩
          · rcases Finset.mem_union.mp (ih M'.size (by omega) M' le_rfl x N huM) with h | h
            · simp only [Finset.mem_erase] at h
              exact Or.inl ⟨h.1, Or.inl h.2⟩
            · exact Or.inr h
          · have hsub := ih _ (by simp; omega) _ le_rfl x N huSub
            simp only [Finset.mem_union, Finset.mem_erase] at hsub
            rcases hsub with ⟨hux, huPerm⟩ | huN
            · left
              rw [mem_fn_perm, mem_fn_perm, Equiv.swap_inv, Equiv.swap_inv] at huPerm
              have huy₂ : u ≠ y₂ := by
                intro h
                by_cases hy₁₂ : y₁ = y₂
                · have hy1eq : Equiv.swap y₁ w₁ y₂ = w₁ := by simp [hy₁₂]
                  have h2 : Equiv.swap w₁ w₂ u = y₁ := by
                    rw [h, ← hy₁₂]
                    exact Equiv.swap_apply_of_ne_of_ne (by rw [hy₁₂]; exact Ne.symm hw₁y₂)
                      (by rw [hy₁₂]; exact Ne.symm hw₂y₂)
                  rw [show y₁' = Equiv.swap y₁ w₁ y₂ from rfl, hy1eq, h2,
                    Equiv.swap_apply_left] at huPerm
                  exact hw₁P huPerm
                · have hy1eq : Equiv.swap y₁ w₁ y₂ = y₂ :=
                    Equiv.swap_apply_of_ne_of_ne (Ne.symm hy₁₂) (Ne.symm hw₁y₂)
                  rw [show y₁' = Equiv.swap y₁ w₁ y₂ from rfl, hy1eq, h, Equiv.swap_apply_left,
                    swap_eq_self_of_ne hw₂y₁ hw₂w₁] at huPerm
                  exact hw₂P huPerm
              have huy₁ : u ≠ y₁ := by
                intro h
                have hy1eq : Equiv.swap y₁ w₁ y₂ = y₂ :=
                  Equiv.swap_apply_of_ne_of_ne (fun eq ↦ huy₂ (h.trans eq.symm)) (Ne.symm hw₁y₂)
                have h2 : Equiv.swap y₂ w₂ u = y₁ := by
                  rw [h]
                  exact Equiv.swap_apply_of_ne_of_ne (fun eq ↦ huy₂ (h.trans eq)) (Ne.symm hw₂y₁)
                rw [show y₁' = Equiv.swap y₁ w₁ y₂ from rfl, hy1eq, h2,
                  Equiv.swap_apply_left] at huPerm
                exact hw₁P huPerm
              have huy₁' : u ≠ y₁' := by
                dsimp [y₁']
                rw [Equiv.swap_apply_def]
                split_ifs
                · exact huw₁
                · exact huy₁
                · exact huy₂
              rw [swap_eq_self_of_ne huy₁' huw₂, swap_eq_self_of_ne huy₁ huw₁] at huPerm
              exact ⟨hux, Or.inr ⟨huy₂, huy₁, huPerm⟩⟩
            · exact Or.inr huN
        · rcases not_or.mp hyN with ⟨hy₁, hy₂⟩
          rw [substTerm_letPair_of_notMem hx₁ hx₂ hy₁ hy₂] at hu
          simp only [fn_letPair, Finset.mem_union, Finset.mem_erase] at hu ⊢
          rcases hu with huM | ⟨huy₂, huy₁, huP⟩
          · rcases Finset.mem_union.mp (ih M'.size (by omega) M' le_rfl x N huM) with h | h
            · simp only [Finset.mem_erase] at h
              exact Or.inl (by simp [h.1, h.2])
            · exact Or.inr h
          · rcases Finset.mem_union.mp (ih P.size (by omega) P le_rfl x N huP) with h | h
            · simp only [Finset.mem_erase] at h
              exact Or.inl (by simp [h.1, huy₂, huy₁, h.2])
            · exact Or.inr h
    | spawn M' =>
      simp only [size_spawn] at hsz
      simp only [substTerm_spawn, fn_spawn] at hu ⊢
      exact ih M'.size (by omega) M' le_rfl x N hu
    | send M' =>
      simp only [size_send] at hsz
      simp only [substTerm_send, fn_send] at hu ⊢
      exact ih M'.size (by omega) M' le_rfl x N hu
    | recv M' =>
      simp only [size_recv] at hsz
      simp only [substTerm_recv, fn_recv] at hu ⊢
      exact ih M'.size (by omega) M' le_rfl x N hu
    | select _ M' =>
      simp only [size_select] at hsz
      simp only [substTerm_select, fn_select] at hu ⊢
      exact ih M'.size (by omega) M' le_rfl x N hu
    | case M' bs =>
      simp only [substTerm_case, fn_case, Finset.mem_union, mem_foldr_fn_iff, List.mem_map] at hu
      simp only [fn_case, Finset.mem_union, Finset.mem_erase, mem_foldr_fn_iff]
      rcases hu with huM | ⟨q, ⟨p, hp, rfl⟩, huq⟩
      · rcases Finset.mem_union.mp
            (ih M'.size (lt_of_lt_of_le (by simp; omega) hsz) M' le_rfl x N huM) with h | h
        · simp only [Finset.mem_erase] at h
          exact Or.inl ⟨h.1, Or.inl h.2⟩
        · exact Or.inr h
      · rcases Finset.mem_union.mp
            (ih p.2.size (lt_of_lt_of_le (size_lt_case_of_mem hp) hsz) p.2 le_rfl x N huq) with
            h | h
        · simp only [Finset.mem_erase] at h
          exact Or.inl ⟨h.1, Or.inr ⟨p, hp, h.2⟩⟩
        · exact Or.inr h
    | esub M' P y =>
      simp only [size_esub] at hsz
      by_cases hyx : y = x
      · rw [hyx, substTerm_esub_self] at hu
        simp only [hyx, fn_esub, Finset.mem_union, Finset.mem_erase] at hu ⊢
        rcases hu with ⟨hux, huM'⟩ | huP
        · exact Or.inl ⟨hux, Or.inl ⟨hux, huM'⟩⟩
        · rcases Finset.mem_union.mp (ih P.size (by omega) P le_rfl x N huP) with h | h
          · simp only [Finset.mem_erase] at h
            exact Or.inl ⟨h.1, Or.inr h.2⟩
          · exact Or.inr h
      · by_cases hmem : y ∈ N.fn
        · rw [substTerm_esub_of_ne_mem hyx hmem] at hu
          dsimp only at hu
          set w := freshName ({x} ∪ N.fn ∪ M'.fn)
          have hw := freshName_notMem ({x} ∪ N.fn ∪ M'.fn)
          simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hw
          rcases hw with ⟨⟨hwx, hwN⟩, hwM'⟩
          simp only [fn_esub, Finset.mem_union, Finset.mem_erase] at hu ⊢
          rcases hu with ⟨huw, huSub⟩ | huP
          · rcases Finset.mem_union.mp (ih _ (by simp; omega) _ le_rfl x N huSub) with h | h
            · left
              simp only [Finset.mem_erase] at h
              rcases h with ⟨hux, huPerm⟩
              rw [mem_fn_perm, Equiv.swap_inv] at huPerm
              have huy : u ≠ y := by
                intro huy
                subst huy
                rw [Equiv.swap_apply_left] at huPerm
                exact hwM' huPerm
              rw [swap_eq_self_of_ne huy huw] at huPerm
              exact ⟨hux, Or.inl ⟨huy, huPerm⟩⟩
            · exact Or.inr h
          · rcases Finset.mem_union.mp (ih P.size (by omega) P le_rfl x N huP) with h | h
            · simp only [Finset.mem_erase] at h
              exact Or.inl ⟨h.1, Or.inr h.2⟩
            · exact Or.inr h
        · rw [substTerm_esub_of_ne_notMem hyx hmem] at hu
          simp only [fn_esub, Finset.mem_union, Finset.mem_erase] at hu ⊢
          rcases hu with ⟨huy, huSub⟩ | huP
          · rcases Finset.mem_union.mp (ih M'.size (by omega) M' le_rfl x N huSub) with h | h
            · simp only [Finset.mem_erase] at h
              exact Or.inl ⟨h.1, Or.inl ⟨huy, h.2⟩⟩
            · exact Or.inr h
          · rcases Finset.mem_union.mp (ih P.size (by omega) P le_rfl x N huP) with h | h
            · simp only [Finset.mem_erase] at h
              exact Or.inl ⟨h.1, Or.inr h.2⟩
            · exact Or.inr h
    | sendp M₁ M₂ =>
      simp only [size_sendp] at hsz
      simp only [substTerm_sendp, fn_sendp, Finset.mem_union] at hu ⊢
      rcases hu with h₁ | h₂
      · rcases Finset.mem_union.mp (ih M₁.size (by omega) M₁ le_rfl x N h₁) with h | h
        · exact Or.inl (by simp_all)
        · exact Or.inr h
      · rcases Finset.mem_union.mp (ih M₂.size (by omega) M₂ le_rfl x N h₂) with h | h
        · exact Or.inl (by simp_all)
        · exact Or.inr h

/-- Free names of `M.substTerm x N` lie in `(M.fn.erase x) ∪ N.fn`. -/
theorem fn_substTerm_subset {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) (x : Name) (N : Term Name Label) :
    (M.substTerm x N).fn ⊆ M.fn.erase x ∪ N.fn :=
  fn_substTerm_subset_aux M.size M le_rfl x N

/-- Free names of `M.substName x y` lie in `(M.fn.erase x) ∪ {y}`. -/
theorem fn_substName_subset {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    (M : Term Name Label) (x y : Name) :
    (M.substName x y).fn ⊆ M.fn.erase x ∪ {y} := by
  simpa [substName_eq_substTerm] using fn_substTerm_subset M x (.var y)

private theorem isSourceTerm_substTerm_aux {Name : Type u} {Label : Type v} [DecidableEq Name]
    [Infinite Name] (n : ℕ) :
    ∀ M : Term Name Label, M.size ≤ n → ∀ (x : Name) (N : Term Name Label),
      M.IsSourceTerm → N.IsSourceTerm → (M.substTerm x N).IsSourceTerm := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hsz x N hM hN
    cases M with
    | var y => by_cases h : y = x <;> simp [h, hN]
    | unit | newChan => simp
    | lam y M' =>
      simp only [size_lam] at hsz
      simp only [isSourceTerm_lam] at hM
      by_cases h1 : y = x
      · rw [h1, substTerm_lam_self, isSourceTerm_lam]
        exact hM
      · by_cases h2 : y ∈ N.fn
        · rw [substTerm_lam_of_ne_mem h1 h2]
          dsimp only
          rw [isSourceTerm_lam]
          exact ih _ (by simp; omega) _ le_rfl x N ((isSourceTerm_perm_iff _ M').mpr hM) hN
        · rw [substTerm_lam_of_ne_notMem h1 h2, isSourceTerm_lam]
          exact ih M'.size (by omega) M' le_rfl x N hM hN
    | app M₁ M₂ =>
      simp only [size_app] at hsz
      simp only [isSourceTerm_app] at hM
      rw [substTerm_app, isSourceTerm_app]
      exact ⟨ih M₁.size (by omega) M₁ le_rfl x N hM.1 hN,
        ih M₂.size (by omega) M₂ le_rfl x N hM.2 hN⟩
    | pair M₁ M₂ =>
      simp only [size_pair] at hsz
      simp only [isSourceTerm_pair] at hM
      rw [substTerm_pair, isSourceTerm_pair]
      exact ⟨ih M₁.size (by omega) M₁ le_rfl x N hM.1 hN,
        ih M₂.size (by omega) M₂ le_rfl x N hM.2 hN⟩
    | letPair y₁ y₂ M' P =>
      simp only [size_letPair] at hsz
      simp only [isSourceTerm_letPair] at hM
      by_cases h1 : x = y₁ ∨ x = y₂
      · rw [substTerm_letPair_of_mem h1, isSourceTerm_letPair]
        exact ⟨ih M'.size (by omega) M' le_rfl x N hM.1 hN, hM.2⟩
      · rcases not_or.mp h1 with ⟨hx₁, hx₂⟩
        by_cases h2 : y₁ ∈ N.fn ∨ y₂ ∈ N.fn
        · rw [substTerm_letPair_of_fresh hx₁ hx₂ h2]
          dsimp only
          rw [isSourceTerm_letPair]
          refine ⟨ih M'.size (by omega) M' le_rfl x N hM.1 hN,
            ih _ (by simp; omega) _ le_rfl x N ?_ hN⟩
          simpa [isSourceTerm_perm_iff] using hM.2
        · rcases not_or.mp h2 with ⟨hy₁, hy₂⟩
          rw [substTerm_letPair_of_notMem hx₁ hx₂ hy₁ hy₂, isSourceTerm_letPair]
          exact ⟨ih M'.size (by omega) M' le_rfl x N hM.1 hN,
            ih P.size (by omega) P le_rfl x N hM.2 hN⟩
    | spawn M' =>
      simp only [size_spawn] at hsz
      simp only [isSourceTerm_spawn] at hM
      rw [substTerm_spawn, isSourceTerm_spawn]
      exact ih M'.size (by omega) M' le_rfl x N hM hN
    | send M' =>
      simp only [size_send] at hsz
      simp only [isSourceTerm_send] at hM
      rw [substTerm_send, isSourceTerm_send]
      exact ih M'.size (by omega) M' le_rfl x N hM hN
    | recv M' =>
      simp only [size_recv] at hsz
      simp only [isSourceTerm_recv] at hM
      rw [substTerm_recv, isSourceTerm_recv]
      exact ih M'.size (by omega) M' le_rfl x N hM hN
    | select ℓ M' =>
      simp only [size_select] at hsz
      simp only [isSourceTerm_select] at hM
      rw [substTerm_select, isSourceTerm_select]
      exact ih M'.size (by omega) M' le_rfl x N hM hN
    | case M' bs =>
      simp only [substTerm_case, isSourceTerm_case, List.mem_map] at hM ⊢
      refine ⟨ih M'.size (lt_of_lt_of_le (by simp; omega) hsz) M' le_rfl x N hM.1 hN, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ih p.2.size (lt_of_lt_of_le (size_lt_case_of_mem hp) hsz)
        p.2 le_rfl x N (hM.2 p hp) hN
    | esub | sendp => simp at hM

/-- Term substitution preserves source terms. -/
theorem isSourceTerm_substTerm {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    {M N : Term Name Label} (x : Name) (hM : M.IsSourceTerm) (hN : N.IsSourceTerm) :
    (M.substTerm x N).IsSourceTerm :=
  isSourceTerm_substTerm_aux M.size M le_rfl x N hM hN

/-- Name substitution preserves source terms. -/
theorem isSourceTerm_substName {Name : Type u} {Label : Type v} [DecidableEq Name] [Infinite Name]
    {M : Term Name Label} (x y : Name) (hM : M.IsSourceTerm) :
    (M.substName x y).IsSourceTerm := by
  rw [substName_eq_substTerm]
  exact isSourceTerm_substTerm x hM (by simp)

end Term

end ConcurrentGV
