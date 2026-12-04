module

public import PaperLib.Algebra.Universal.ReesCongruence
public import Mathlib.Order.ModularLattice

/-!
# At-Most-Unary Rees Varieties and the One-Block Property

Universal-algebraic theory of Rees varieties, their characterization as at-most-unary varieties
(Chajda–Eigenthaler–Länger), congruences with a unique non-singleton class, the one-block property
on congruence atoms, and Aglianò–Kearnes congruence upper semimodularity over
`FirstOrder.Language`.

## Main declarations

- `FirstOrder.Language.IsReesVariety`, `FirstOrder.Language.IsAtMostUnaryTermOn`,
  `FirstOrder.Language.IsAtMostUnaryVariety`,
  `FirstOrder.Language.IsAtMostUnaryVariety.isReesVariety`,
  `FirstOrder.Language.isReesVariety_iff_isAtMostUnaryVariety`: Rees varieties and their syntactic
  characterization via at-most-unary terms.
- `FirstOrder.Language.Congruence.HasUniqueNontrivialClass`,
  `FirstOrder.Language.Congruence.hasUniqueNontrivialClass_iff`,
  `FirstOrder.Language.HasOneBlockProperty`: congruences with a unique non-singleton class and the
  one-block property on congruence atoms.
- `FirstOrder.Language.isUpperModularLattice_congruence_of_quotients_oneBlock`,
  `FirstOrder.Language.isUpperModularLattice_congruence_of_oneBlock_variety`: Aglianò–Kearnes
  congruence upper semimodularity.
- `FirstOrder.Language.isReesVariety_univ_empty`,
  `FirstOrder.Language.not_hasOneBlockProperty_boolXor_prod`: concrete examples over
  `Language.empty` and `binLanguage`.
-/

public section

universe u v w

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Rees Varieties and At-Most-Unary Terms -/

section ReesVarieties

/-- Predicate stating that every member of a class `V` of bundled `L`-structures is a Rees
algebra. Note that this does not include `IsEquationalVariety V`; see
`isReesVariety_iff_isAtMostUnaryVariety` for the characterization on equational varieties. -/
def IsReesVariety {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ V, IsReesAlgebra L A

theorem isReesVariety_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    IsReesVariety V = ∀ A ∈ V, IsReesAlgebra L A := by
  rfl

theorem isReesVariety_iff {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)} :
    IsReesVariety V ↔ ∀ A ∈ V, IsReesAlgebra L A := by
  rfl

/-- A term `t : L.Term (Fin n)` is *at most unary* on `V` if there exists a coordinate `i : Fin n`
such that `t` depends only on coordinate `i` across `V`. This is intended for positive arity
`n ≥ 1` (as in `IsAtMostUnaryVariety`), since `Fin 0` is empty. -/
def IsAtMostUnaryTermOn {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure))
    {n : ℕ} (t : L.Term (Fin n)) : Prop :=
  ∃ i : Fin n, ∀ A ∈ V, ∀ x y : Fin n → A, x i = y i → t.realize x = t.realize y

theorem isAtMostUnaryTermOn_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure))
    {n : ℕ} (t : L.Term (Fin n)) :
    IsAtMostUnaryTermOn V t =
      ∃ i : Fin n, ∀ A ∈ V, ∀ x y : Fin n → A, x i = y i → t.realize x = t.realize y := by
  rfl

theorem isAtMostUnaryTermOn_iff {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)}
    {n : ℕ} {t : L.Term (Fin n)} :
    IsAtMostUnaryTermOn V t ↔
      ∃ i : Fin n, ∀ A ∈ V, ∀ x y : Fin n → A, x i = y i → t.realize x = t.realize y := by
  rfl

/-- Predicate stating that every `(n + 1)`-ary term is at most unary on a class `V` of bundled
`L`-structures. Note that this does not include `IsEquationalVariety V`; see
`isReesVariety_iff_isAtMostUnaryVariety` for the characterization on equational varieties. -/
def IsAtMostUnaryVariety {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ {n : ℕ} (t : L.Term (Fin (n + 1))), IsAtMostUnaryTermOn V t

theorem isAtMostUnaryVariety_def {L : Language.{u, v}} (V : Set (Bundled.{w} L.Structure)) :
    IsAtMostUnaryVariety V = ∀ {n : ℕ} (t : L.Term (Fin (n + 1))), IsAtMostUnaryTermOn V t := by
  rfl

theorem isAtMostUnaryVariety_iff {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)} :
    IsAtMostUnaryVariety V ↔ ∀ {n : ℕ} (t : L.Term (Fin (n + 1))), IsAtMostUnaryTermOn V t := by
  rfl

/-- Every at-most-unary class of `L`-structures is a Rees variety. -/
theorem IsAtMostUnaryVariety.isReesVariety {L : Language.{u, v}}
    {V : Set (Bundled.{w} L.Structure)} (hV : IsAtMostUnaryVariety V) : IsReesVariety V := by
  intro A hA
  refine isReesAlgebra_iff_unaryPolyOp.mpr fun a b p hp ↦ ?_
  obtain ⟨r, t, u, htu⟩ := isUnaryPolyOp_iff_exists_term.mp hp
  let e : (Unit ⊕ Fin r) ≃ Fin (r + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := by rintro (_ | i) <;> rfl
      right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  let t' : L.Term (Fin (r + 1)) := t.relabel e
  obtain ⟨i, hi⟩ := hV t'
  have hreal : ∀ z : A, p z = t'.realize (Fin.cases z u) := fun z ↦ by
    rw [htu z, Term.realize_relabel]
    exact congrArg t.realize (funext fun x ↦ by cases x <;> rfl)
  rw [hreal a, hreal b]
  cases i using Fin.cases with
  | zero =>
    have hdiag : ∀ z : A, t'.realize (Fin.cases z u) = t'.realize (fun _ ↦ z) := fun z ↦
      hi A hA (Fin.cases z u) (fun _ ↦ z) Fin.cases_zero
    rw [hdiag a, hdiag b]
    have ha_cl : t'.realize (fun _ ↦ a) ∈ (Substructure.closure L ({a, b} : Set A) : Set A) :=
      IsSubuniverse.realize_term (Substructure.closure L ({a, b} : Set A)).isSubuniverse t'
        fun _ ↦ Substructure.subset_closure (by simp)
    have hb_cl : t'.realize (fun _ ↦ b) ∈ (Substructure.closure L ({a, b} : Set A) : Set A) :=
      IsSubuniverse.realize_term (Substructure.closure L ({a, b} : Set A)).isSubuniverse t'
        fun _ ↦ Substructure.subset_closure (by simp)
    exact reesCongruenceRel_iff.mpr (.inl ⟨ha_cl, hb_cl⟩)
  | succ j =>
    exact reesCongruenceRel_iff.mpr (.inr (hi A hA (Fin.cases a u) (Fin.cases b u)
      ((Fin.cases_succ j : Fin.cases a u j.succ = u j).trans
        (Fin.cases_succ j : Fin.cases b u j.succ = u j).symm)))

private lemma isUnaryPolyOp_update_term {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {m : ℕ} (t : L.Term (Fin m)) (z : Fin m → M) (k : Fin m) :
    IsUnaryPolyOp L (fun q ↦ t.realize (Function.update z k q)) := by
  induction t with
  | var i =>
    by_cases hik : i = k
    · subst hik; simpa only [Term.realize_var, Function.update_self] using IsUnaryPolyOp.id
    · have heq : (fun q ↦ (Term.var i : L.Term (Fin m)).realize (Function.update z k q)) =
          fun _ ↦ z i := funext fun q ↦ by simp [hik]
      rw [heq]; exact .const _
  | func f _ ih => exact .funMap f ih

private lemma rees_replace_single_coord {L : Language.{u, v}}
    {V : Set (Bundled.{max u w} L.Structure)} {X : Type (max u w)} {m : ℕ}
    (hV_mem : Bundled.of (c := L.Structure) (FreeAlgebra V X) ∈ V)
    (hF_rees : IsReesAlgebra L (FreeAlgebra V X))
    (t : L.Term (Fin m)) (σ : Fin m → X) (hσ_inj : Function.Injective σ)
    (k j₀ : Fin m) (hne_idx : j₀ ≠ k) (g₁ w : X) (hg₁_fresh : ∀ j : Fin m, σ j ≠ g₁)
    (hne : t.realize (fun j ↦ FreeAlgebra.iot V X (σ j)) ≠
      t.realize (Function.update (fun j ↦ FreeAlgebra.iot V X (σ j)) k
        (FreeAlgebra.iot V X g₁))) :
    t.realize (fun j ↦ FreeAlgebra.iot V X (Function.update σ j₀ w j)) =
        t.realize (fun j ↦ FreeAlgebra.iot V X (σ j)) ∧
      t.realize (Function.update (fun j ↦ FreeAlgebra.iot V X (Function.update σ j₀ w j)) k
        (FreeAlgebra.iot V X g₁)) =
        t.realize (Function.update (fun j ↦ FreeAlgebra.iot V X (σ j)) k
          (FreeAlgebra.iot V X g₁)) := by
  classical
  let F := FreeAlgebra V X
  let base : Fin m → F := fun j ↦ FreeAlgebra.iot V X (σ j)
  let base' : Fin m → F := fun j ↦ FreeAlgebra.iot V X (Function.update σ j₀ w j)
  have hmem := reesCongruenceRel_iff.mp (isReesAlgebra_iff_unaryPolyOp.mp hF_rees
    (FreeAlgebra.iot V X (σ k)) (FreeAlgebra.iot V X g₁)
    (fun q ↦ t.realize (Function.update base k q)) (isUnaryPolyOp_update_term t base k))
  rcases hmem with ⟨h0_mem, h1_mem⟩ | heq
  case inr =>
    exfalso
    apply hne
    convert heq using 2
    ext j; by_cases hjk : j = k
    · subst hjk; simp [base]
    · simp [Function.update_of_ne hjk, base]
  case inl =>
  let gmap : X → F := fun r ↦ if r = σ j₀ then FreeAlgebra.iot V X w else FreeAlgebra.iot V X r
  let φ : F →[L] F := FreeAlgebra.liftOfMem hV_mem gmap
  let eqSub : L.Substructure F :=
    { carrier := {q : F | φ q = q}
      fun_mem := @fun n f x hx ↦ by
        change φ (Structure.funMap f x) = Structure.funMap f x
        rw [φ.map_fun]; exact congrArg (Structure.funMap f) (funext hx) }
  have hfix_sub : ∀ q ∈ Substructure.closure L
      ({FreeAlgebra.iot V X (σ k), FreeAlgebra.iot V X g₁} : Set F), φ q = q := by
    have hle : Substructure.closure L
        ({FreeAlgebra.iot V X (σ k), FreeAlgebra.iot V X g₁} : Set F) ≤ eqSub := by
      refine Substructure.closure_le.mpr ?_
      rintro q' (rfl | rfl)
      · have hne1 : σ k ≠ σ j₀ := fun h ↦ hne_idx (hσ_inj h).symm
        change φ (FreeAlgebra.iot V X (σ k)) = FreeAlgebra.iot V X (σ k)
        rw [FreeAlgebra.liftOfMem_iot]
        simp [gmap, hne1]
      · have hne2 : g₁ ≠ σ j₀ := (hg₁_fresh j₀).symm
        change φ (FreeAlgebra.iot V X g₁) = FreeAlgebra.iot V X g₁
        rw [FreeAlgebra.liftOfMem_iot]
        simp [gmap, hne2]
    exact fun q hq ↦ hle hq
  have h0_eq : t.realize base =
      t.realize (Function.update base k (FreeAlgebra.iot V X (σ k))) := by
    congr 1; ext j; by_cases hjk : j = k
    · subst hjk; simp [base]
    · simp [Function.update_of_ne hjk, base]
  rw [← h0_eq] at h0_mem
  have hcomp0 : (φ ∘ base) = base' := by
    ext j
    change φ (FreeAlgebra.iot V X (σ j)) = FreeAlgebra.iot V X (Function.update σ j₀ w j)
    rw [FreeAlgebra.liftOfMem_iot]
    by_cases hij : j = j₀
    · subst hij; simp [gmap, Function.update_self]
    · have hne_sig : σ j ≠ σ j₀ := fun h ↦ hij (hσ_inj h)
      simp [gmap, hne_sig, Function.update_of_ne hij]
  have hcomp1 : (φ ∘ Function.update base k (FreeAlgebra.iot V X g₁)) =
      Function.update base' k (FreeAlgebra.iot V X g₁) := by
    ext j
    by_cases hjk : j = k
    · subst hjk
      have hself1 : Function.update base j (FreeAlgebra.iot V X g₁) j = FreeAlgebra.iot V X g₁ :=
        Function.update_self j (FreeAlgebra.iot V X g₁) base
      have hself2 : Function.update base' j (FreeAlgebra.iot V X g₁) j = FreeAlgebra.iot V X g₁ :=
        Function.update_self j (FreeAlgebra.iot V X g₁) base'
      have hne_g : g₁ ≠ σ j₀ := (hg₁_fresh j₀).symm
      change φ (Function.update base j (FreeAlgebra.iot V X g₁) j) =
        Function.update base' j (FreeAlgebra.iot V X g₁) j
      rw [hself1, hself2, FreeAlgebra.liftOfMem_iot]
      simp [gmap, hne_g]
    · simp only [Function.comp_apply, Function.update_of_ne hjk]
      exact congrFun hcomp0 j
  have hp0 : t.realize base' = t.realize base := by
    have h1 := hfix_sub _ h0_mem
    rw [← HomClass.realize_term φ] at h1
    change t.realize (φ ∘ base) = t.realize base at h1
    rwa [hcomp0] at h1
  have hp1 : t.realize (Function.update base' k (FreeAlgebra.iot V X g₁)) =
      t.realize (Function.update base k (FreeAlgebra.iot V X g₁)) := by
    have h1 := hfix_sub _ h1_mem
    rw [← HomClass.realize_term φ] at h1
    change t.realize (φ ∘ Function.update base k (FreeAlgebra.iot V X g₁)) = _ at h1
    rwa [hcomp1] at h1
  exact ⟨hp0, hp1⟩

private lemma rees_isolate_coord {L : Language.{u, v}}
    {V : Set (Bundled.{max u w} L.Structure)} {X : Type (max u w)} {m : ℕ}
    (hV_mem : Bundled.of (c := L.Structure) (FreeAlgebra V X) ∈ V)
    (hF_rees : IsReesAlgebra L (FreeAlgebra V X))
    (t : L.Term (Fin m)) (σ τ : Fin m → X)
    (hσ_inj : Function.Injective σ) (hτ_inj : Function.Injective τ)
    (hdisj : ∀ j₁ j₂ : Fin m, σ j₁ ≠ τ j₂) (k : Fin m)
    (hne : t.realize (fun j ↦ FreeAlgebra.iot V X (σ j)) ≠
      t.realize (Function.update (fun j ↦ FreeAlgebra.iot V X (σ j)) k
        (FreeAlgebra.iot V X (τ k)))) :
    t.realize (fun j ↦ FreeAlgebra.iot V X (σ j)) =
      t.realize (fun j ↦ FreeAlgebra.iot V X (if j = k then σ k else τ j)) := by
  classical
  let σr : ℕ → Fin m → X := fun r j ↦ if j.1 < r ∧ j ≠ k then τ j else σ j
  have hstep_rel : ∀ r : ℕ, Function.Injective (σr r) ∧
      t.realize (fun j ↦ FreeAlgebra.iot V X (σr r j)) =
        t.realize (fun j ↦ FreeAlgebra.iot V X (σ j)) ∧
      t.realize (Function.update (fun j ↦ FreeAlgebra.iot V X (σr r j)) k
        (FreeAlgebra.iot V X (τ k))) =
        t.realize (Function.update (fun j ↦ FreeAlgebra.iot V X (σ j)) k
          (FreeAlgebra.iot V X (τ k))) := by
    intro r
    induction r with
    | zero => refine ⟨hσ_inj, rfl, rfl⟩
    | succ r ih =>
      rcases ih with ⟨hinj_r, heq0_r, heq1_r⟩
      by_cases hrm : r < m
      · let j₀ : Fin m := ⟨r, hrm⟩
        by_cases hj₀k : j₀ = k
        · have hσ_eq : σr (r + 1) = σr r := by
            ext j; simp only [σr]
            by_cases hjk : j = k
            · simp [hjk]
            · have hk_val : k.1 = r := (congrArg Fin.val hj₀k).symm
              have hjne : j.1 ≠ r := hk_val ▸ fun h ↦ hjk (Fin.ext h)
              have hlt_iff : j.1 < r + 1 ↔ j.1 < r := by omega
              simp [hjk, hlt_iff]
          rw [hσ_eq]; exact ⟨hinj_r, heq0_r, heq1_r⟩
        · have hσ_eq : σr (r + 1) = Function.update (σr r) j₀ (τ j₀) := by
            ext j
            by_cases hjj₀ : j = j₀
            · subst hjj₀; simp [σr, j₀, hj₀k]
            · simp only [Function.update_of_ne hjj₀, σr]
              have hjne : j.1 ≠ r := fun h ↦ hjj₀ (Fin.ext h)
              have hlt_iff : j.1 < r + 1 ↔ j.1 < r := by omega
              by_cases hjk : j = k
              · simp [hjk]
              · simp [hjk, hlt_iff]
          rw [hσ_eq]
          have hinj_next : Function.Injective (Function.update (σr r) j₀ (τ j₀)) := by
            intro a b hab
            rcases eq_or_ne a j₀ with rfl | hak <;> rcases eq_or_ne b j₀ with rfl | hbk
            · rfl
            · rw [Function.update_self, Function.update_of_ne hbk] at hab
              exfalso; simp only [σr] at hab
              split_ifs at hab
              · exact hbk (hτ_inj hab.symm)
              · exact hdisj b j₀ hab.symm
            · rw [Function.update_self, Function.update_of_ne hak] at hab
              exfalso; simp only [σr] at hab
              split_ifs at hab
              · exact hak (hτ_inj hab)
              · exact hdisj a j₀ hab
            · rw [Function.update_of_ne hak, Function.update_of_ne hbk] at hab
              exact hinj_r hab
          have hg₁_fresh : ∀ j : Fin m, σr r j ≠ τ k := by
            intro j; simp only [σr]
            split_ifs with hcond
            · intro h; exact hcond.2 (hτ_inj h)
            · exact hdisj j k
          have hne_r : t.realize (fun j ↦ FreeAlgebra.iot V X (σr r j)) ≠
              t.realize (Function.update (fun j ↦ FreeAlgebra.iot V X (σr r j)) k
                (FreeAlgebra.iot V X (τ k))) := by
            rw [heq0_r, heq1_r]; exact hne
          obtain ⟨hp0, hp1⟩ := rees_replace_single_coord hV_mem hF_rees t (σr r) hinj_r
            k j₀ hj₀k (τ k) (τ j₀) hg₁_fresh hne_r
          exact ⟨hinj_next, hp0.trans heq0_r, hp1.trans heq1_r⟩
      · have hjr : m ≤ r := Nat.not_lt.mp hrm
        have hσ_eq : σr (r + 1) = σr r := by
          ext j; simp only [σr]
          have h1 : j.1 < r := lt_of_lt_of_le j.isLt hjr
          have h2 : j.1 < r + 1 := Nat.lt_succ_of_lt h1
          simp [h1, h2]
        rw [hσ_eq]; exact ⟨hinj_r, heq0_r, heq1_r⟩
  obtain ⟨_, hm0, _⟩ := hstep_rel m
  refine hm0.symm.trans (congrArg t.realize (funext fun j ↦ ?_))
  by_cases hjk : j = k
  · subst hjk; simp [σr]
  · simp [σr, j.isLt, hjk]

/-- Characterization of Rees varieties: over an algebraic language `L`, an equational variety `V`
is a Rees variety if and only if `V` is at most unary. -/
theorem isReesVariety_iff_isAtMostUnaryVariety {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    IsReesVariety V ↔ IsAtMostUnaryVariety V := by
  classical
  refine ⟨fun hRees n t ↦ ?_, fun hU ↦ hU.isReesVariety⟩
  let m := n + 1
  let X := ULift.{max u w} (Fin 3 × Fin m)
  let F := FreeAlgebra V X
  have hF_mem : Bundled.of (c := L.Structure) F ∈ V :=
    (isEquationalVariety_iff_eq_classHSP.mp hV).ge (freeAlgebra_mem_classHSP V X)
  have hF_rees := hRees (Bundled.of F) hF_mem
  let xGen : Fin m → X := fun j ↦ ULift.up (0, j)
  let yGen : Fin m → X := fun j ↦ ULift.up (1, j)
  let wGen : Fin m → X := fun j ↦ ULift.up (2, j)
  let zGen : ℕ → Fin m → X := fun r j ↦ if j.1 < r then yGen j else xGen j
  let z : ℕ → Fin m → F := fun r j ↦ FreeAlgebra.iot V X (zGen r j)
  by_cases hex : ∃ k : Fin m, t.realize (z k.1) ≠ t.realize (z (k.1 + 1))
  · obtain ⟨k, hkne⟩ := hex
    refine ⟨k, fun A hA x y hxy ↦ ?_⟩
    have hz_inj : ∀ r : ℕ, Function.Injective (zGen r) := by
      intro r a b hab
      have hab' := congrArg ULift.down hab
      dsimp only [zGen, xGen, yGen] at hab'
      by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;>
        simp only [ha, hb, ↓reduceIte] at hab'
      · exact (Prod.mk.inj hab').2
      · exact absurd (Prod.mk.inj hab').1 (by decide)
      · exact absurd (Prod.mk.inj hab').1 (by decide)
      · exact (Prod.mk.inj hab').2
    have hw_inj : Function.Injective wGen := fun a b hab ↦ by
      have hab' := congrArg ULift.down hab
      simp only [wGen, Prod.mk.injEq, true_and] at hab'
      exact hab'
    have hz_disj : ∀ r : ℕ, ∀ j₁ j₂ : Fin m, zGen r j₁ ≠ wGen j₂ := by
      intro r j₁ j₂ hab
      have hab' := congrArg ULift.down hab
      dsimp only [zGen, xGen, yGen, wGen] at hab'
      by_cases h : j₁.1 < r <;> simp only [h, ↓reduceIte] at hab'
      · exact absurd (Prod.mk.inj hab').1 (by decide)
      · exact absurd (Prod.mk.inj hab').1 (by decide)
    have hz_coord : ∀ r : ℕ, ∀ j : Fin m, zGen r j = xGen j ∨ zGen r j = yGen j := by
      intro r j; simp only [zGen]; split_ifs
      · exact .inr rfl
      · exact .inl rfl
    have hzk1 : Function.update (fun j ↦ FreeAlgebra.iot V X (zGen k.1 j)) k
          (FreeAlgebra.iot V X (wGen k)) =
        Function.update (fun j ↦ FreeAlgebra.iot V X (zGen (k.1 + 1) j)) k
          (FreeAlgebra.iot V X (wGen k)) := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp
      · simp only [Function.update_of_ne hjk, zGen]
        have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
        by_cases hlt : j.1 < k.1
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hlt' : ¬ j.1 < k.1 + 1 := by omega
          simp [hlt, hlt']
    have hfinish : ∀ (σ : Fin m → X), Function.Injective σ →
        (∀ j₁ j₂ : Fin m, σ j₁ ≠ wGen j₂) →
        (∀ j : Fin m, σ j = xGen j ∨ σ j = yGen j) →
        t.realize (fun j ↦ FreeAlgebra.iot V X (σ j)) =
          t.realize (fun j ↦ FreeAlgebra.iot V X (if j = k then σ k else wGen j)) →
        t.realize x = t.realize y := by
      intro σ hσ_inj hσ_disj hσ_coord hiso
      let g : X → A := fun idx ↦
        if idx = σ k then x k
        else match idx.down with
          | (0, j) => x j
          | (1, j) => x j
          | (2, j) => y j
      let φ : F →[L] A := FreeAlgebra.liftOfMem hA g
      have hid := congrArg φ hiso
      rw [← HomClass.realize_term φ, ← HomClass.realize_term φ] at hid
      refine Eq.trans (congrArg t.realize (funext fun j ↦ ?_))
        (hid.trans (congrArg t.realize (funext fun j ↦ ?_)))
      · change x j = φ (FreeAlgebra.iot V X (σ j))
        rw [FreeAlgebra.liftOfMem_iot]
        by_cases hjk : j = k
        · subst hjk; simp [g]
        · have hne_g : σ j ≠ σ k := fun h ↦ hjk (hσ_inj h)
          rcases hσ_coord j with hj | hj
          · have hne1 : xGen j ≠ σ k := hj ▸ hne_g
            rw [hj]; simp only [g, hne1, ↓reduceIte]; rfl
          · have hne1 : yGen j ≠ σ k := hj ▸ hne_g
            rw [hj]; simp only [g, hne1, ↓reduceIte]; rfl
      · change φ (FreeAlgebra.iot V X (if j = k then σ k else wGen j)) = y j
        rw [FreeAlgebra.liftOfMem_iot]
        by_cases hjk : j = k
        · subst hjk; simp [g, hxy]
        · have hne_g : wGen j ≠ σ k := (hσ_disj k j).symm
          simp only [g, hjk, ↓reduceIte, hne_g]; rfl
    by_cases heq_kw : t.realize (fun j ↦ FreeAlgebra.iot V X (zGen k.1 j)) =
        t.realize (Function.update (fun j ↦ FreeAlgebra.iot V X (zGen k.1 j)) k
          (FreeAlgebra.iot V X (wGen k)))
    · have hne1 : t.realize (fun j ↦ FreeAlgebra.iot V X (zGen (k.1 + 1) j)) ≠
          t.realize (Function.update (fun j ↦ FreeAlgebra.iot V X (zGen (k.1 + 1) j)) k
            (FreeAlgebra.iot V X (wGen k))) := by
        intro h
        exact hkne (heq_kw.trans (congrArg t.realize hzk1) |>.trans h.symm)
      exact hfinish (zGen (k.1 + 1)) (hz_inj _) (hz_disj _) (hz_coord _)
        (rees_isolate_coord hF_mem hF_rees t (zGen (k.1 + 1)) wGen
          (hz_inj _) hw_inj (hz_disj _) k hne1)
    · exact hfinish (zGen k.1) (hz_inj _) (hz_disj _) (hz_coord _)
        (rees_isolate_coord hF_mem hF_rees t (zGen k.1) wGen
          (hz_inj _) hw_inj (hz_disj _) k heq_kw)
  · push Not at hex
    refine ⟨0, fun A hA x y _ ↦ ?_⟩
    have h0n : t.realize (z 0) = t.realize (z m) :=
      Fin.induction (motive := fun r ↦ t.realize (z 0) = t.realize (z r.1)) rfl
        (fun r ih ↦ ih.trans (hex r)) (Fin.last m)
    let g : X → A := fun idx ↦
      match idx.down with
      | (0, j) => x j
      | (1, j) => y j
      | (2, _) => x 0
    let φ : F →[L] A := FreeAlgebra.liftOfMem hA g
    have hid := congrArg φ h0n
    rw [← HomClass.realize_term φ, ← HomClass.realize_term φ] at hid
    refine Eq.trans (congrArg t.realize (funext fun j ↦ ?_))
      (hid.trans (congrArg t.realize (funext fun j ↦ ?_)))
    · change x j = φ (FreeAlgebra.iot V X (zGen 0 j))
      rw [FreeAlgebra.liftOfMem_iot]
      simp [g, zGen, xGen]
    · change φ (FreeAlgebra.iot V X (zGen m j)) = y j
      rw [FreeAlgebra.liftOfMem_iot]
      simp [g, zGen, yGen, j.isLt]

end ReesVarieties

/-! ### The One-Block Property and Aglianò–Kearnes Congruence Semimodularity -/

section OneBlockSemimodularity

/-- A congruence `θ : L.Congruence M` has a *unique non-singleton class* if exactly one quotient
class in `θ.Quotient` has more than one element. -/
def Congruence.HasUniqueNontrivialClass {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (θ : L.Congruence M) : Prop :=
  ∃! X : θ.Quotient, Nontrivial {x : M | θ.quotMk x = X}

theorem Congruence.hasUniqueNontrivialClass_def {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (θ : L.Congruence M) :
    θ.HasUniqueNontrivialClass =
      ∃! X : θ.Quotient, Nontrivial {x : M | θ.quotMk x = X} := by
  rfl

/-- Pairwise characterization of `θ.HasUniqueNontrivialClass` in terms of distinct `θ`-related
elements. -/
theorem Congruence.hasUniqueNontrivialClass_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {θ : L.Congruence M} :
    θ.HasUniqueNontrivialClass ↔
      θ ≠ ⊥ ∧ ∀ a b c d : M, θ a b → a ≠ b → θ c d → c ≠ d → θ a c := by
  refine ⟨fun ⟨X, hX_nt, hX_uniq⟩ ↦ ⟨?_, fun a b c d hab hab_ne hcd hcd_ne ↦ ?_⟩,
    fun ⟨hθ, huniv⟩ ↦ ?_⟩
  · intro hbot
    subst hbot
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ := hX_nt
    have hx' : (⊥ : L.Congruence M).quotMk x = X := hx
    have hy' : (⊥ : L.Congruence M).quotMk y = X := hy
    have heq : (⊥ : L.Congruence M) x y := Congruence.quotMk_eq_iff.mp (hx'.trans hy'.symm)
    exact hne (Subtype.ext ((Congruence.bot_rel).mp heq))
  · have ha_nt : Nontrivial {x : M | θ.quotMk x = θ.quotMk a} :=
      ⟨⟨⟨a, rfl⟩, ⟨b, Congruence.quotMk_eq_iff.mpr (θ.symm hab)⟩,
        fun h ↦ hab_ne (congrArg Subtype.val h)⟩⟩
    have hc_nt : Nontrivial {x : M | θ.quotMk x = θ.quotMk c} :=
      ⟨⟨⟨c, rfl⟩, ⟨d, Congruence.quotMk_eq_iff.mpr (θ.symm hcd)⟩,
        fun h ↦ hcd_ne (congrArg Subtype.val h)⟩⟩
    exact Congruence.quotMk_eq_iff.mp
      ((hX_uniq (θ.quotMk a) ha_nt).trans (hX_uniq (θ.quotMk c) hc_nt).symm)
  · have hex : ∃ a b : M, θ a b ∧ a ≠ b := by
      by_contra h
      push Not at h
      exact hθ (Congruence.ext fun x y ↦ ⟨h x y, fun hxy ↦ hxy ▸ θ.refl x⟩)
    obtain ⟨a, b, hab, hne⟩ := hex
    refine ⟨θ.quotMk a, ⟨⟨⟨a, rfl⟩, ⟨b, Congruence.quotMk_eq_iff.mpr (θ.symm hab)⟩,
      fun h ↦ hne (congrArg Subtype.val h)⟩⟩, fun Y hY ↦ ?_⟩
    obtain ⟨c, rfl⟩ := θ.quotMk_surjective Y
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv_ne⟩ := hY
    have hcu : θ c u := Congruence.quotMk_eq_iff.mp hu.symm
    have huv : θ u v := Congruence.quotMk_eq_iff.mp (hu.trans hv.symm)
    exact Congruence.quotMk_eq_iff.mpr
      (θ.trans hcu (huniv u v a b huv (fun h ↦ huv_ne (Subtype.ext h)) hab hne))

/-- An `L`-structure `M` has the *one-block property* if every atom of `L.Congruence M` has a
unique non-singleton class. -/
def HasOneBlockProperty (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ θ : L.Congruence M, CovBy (⊥ : L.Congruence M) θ → θ.HasUniqueNontrivialClass

theorem hasOneBlockProperty_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    HasOneBlockProperty L M =
      ∀ θ : L.Congruence M, CovBy (⊥ : L.Congruence M) θ → θ.HasUniqueNontrivialClass := by
  rfl

theorem hasOneBlockProperty_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    HasOneBlockProperty L M ↔
      ∀ θ : L.Congruence M, CovBy (⊥ : L.Congruence M) θ → θ.HasUniqueNontrivialClass := by
  rfl

private lemma map_quotMk_rel_of_le {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (η Φ : L.Congruence M) (hle : η ≤ Φ) (x y : M) :
    (Φ.map η.quotMk) (η.quotMk x) (η.quotMk y) ↔ Φ x y := by
  have hker : Congruence.ker η.quotMk ≤ Φ := by rw [η.ker_quotMk]; exact hle
  rw [Congruence.map_rel_of_surjective_of_ker_le η.quotMk_surjective hker]
  exact ⟨fun ⟨a, b, ha, hb, hab⟩ ↦
    Φ.trans (hle (η.quotMk_eq_iff.mp ha.symm))
      (Φ.trans hab (hle (η.quotMk_eq_iff.mp hb))),
    fun hxy ↦ ⟨x, y, rfl, rfl, hxy⟩⟩

private lemma exists_saturated_block_of_covBy {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {η Φ : L.Congruence M} (hob : HasOneBlockProperty L η.Quotient)
    (hcov : CovBy η Φ) :
    ∃ C : Set M, ∀ x y : M, Φ x y ↔ (x ∈ C ∧ y ∈ C) ∨ η x y := by
  let iso := Congruence.surjectiveOrderIso η.quotMk η.quotMk_surjective
  have hker_η : Congruence.ker η.quotMk ≤ η := le_of_eq η.ker_quotMk
  have hker_Φ : Congruence.ker η.quotMk ≤ Φ := by rw [η.ker_quotMk]; exact hcov.le
  have hbot : (⊥ : L.Congruence η.Quotient) = iso ⟨η, hker_η⟩ := by
    ext X Y
    obtain ⟨x, rfl⟩ := η.quotMk_surjective X
    obtain ⟨y, rfl⟩ := η.quotMk_surjective Y
    change (⊥ : L.Congruence η.Quotient) (η.quotMk x) (η.quotMk y) ↔
      (η.map η.quotMk) (η.quotMk x) (η.quotMk y)
    rw [Congruence.bot_rel, map_quotMk_rel_of_le η η le_rfl x y, Congruence.quotMk_eq_iff]
  have hcov' : CovBy (⊥ : L.Congruence η.Quotient) (Φ.map η.quotMk) := by
    change CovBy (⊥ : L.Congruence η.Quotient) (iso ⟨Φ, hker_Φ⟩)
    rw [hbot]
    refine ⟨(iso.lt_iff_lt).mpr hcov.lt, fun ψ hlt1 hlt2 ↦ ?_⟩
    obtain ⟨⟨Ψ, _⟩, rfl⟩ := iso.surjective ψ
    have hlt1' : η < Ψ := (iso.lt_iff_lt).mp hlt1
    have hlt2' : Ψ < Φ := (iso.lt_iff_lt).mp hlt2
    rcases hcov.eq_or_eq hlt1'.le hlt2'.le with h1 | h2
    · exact hlt1'.ne h1.symm
    · exact hlt2'.ne h2
  obtain ⟨Q₀, _, hQ₀_uniq⟩ := hob _ hcov'
  obtain ⟨X₀, rfl⟩ := (Φ.map η.quotMk).quotMk_surjective Q₀
  refine ⟨{x : M | (Φ.map η.quotMk) (η.quotMk x) X₀}, fun x y ↦ ?_⟩
  rw [← map_quotMk_rel_of_le η Φ hcov.le x y]
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · by_cases heq : η x y
    · exact .inr heq
    · have hne_q : η.quotMk x ≠ η.quotMk y := fun h ↦ heq (η.quotMk_eq_iff.mp h)
      have hnt_x : Nontrivial {Z : η.Quotient |
          (Φ.map η.quotMk).quotMk Z = (Φ.map η.quotMk).quotMk (η.quotMk x)} :=
        ⟨⟨⟨η.quotMk x, rfl⟩, ⟨η.quotMk y, Congruence.quotMk_eq_iff.mpr hxy.symm⟩,
          fun h' ↦ hne_q (congrArg Subtype.val h')⟩⟩
      have hX_eq : (Φ.map η.quotMk) (η.quotMk x) X₀ :=
        Congruence.quotMk_eq_iff.mp (hQ₀_uniq _ hnt_x)
      have hY_eq : (Φ.map η.quotMk) (η.quotMk y) X₀ :=
        (Φ.map η.quotMk).trans ((Φ.map η.quotMk).symm hxy) hX_eq
      exact .inl ⟨hX_eq, hY_eq⟩
  · rintro (⟨hx, hy⟩ | heq)
    · exact (Φ.map η.quotMk).trans hx ((Φ.map η.quotMk).symm hy)
    · rw [η.quotMk_eq_iff.mpr heq]; exact (Φ.map η.quotMk).refl _

/-- If every quotient structure `θ.Quotient` of `M` satisfies the one-block property, then the
congruence lattice `L.Congruence M` is upper semimodular (`IsUpperModularLattice`). -/
theorem isUpperModularLattice_congruence_of_quotients_oneBlock {L : Language.{u, v}}
    (M : Type w) [L.Structure M]
    (hq : ∀ θ : L.Congruence M, HasOneBlockProperty L θ.Quotient) :
    IsUpperModularLattice (L.Congruence M) where
  covBy_sup_of_inf_covBy {θ Φ} hcov := by
    obtain ⟨C, hB⟩ := exists_saturated_block_of_covBy (hq (θ ⊓ Φ)) hcov
    have hθ_rel : ∀ x y : M, θ x y → (x ∈ C ∧ y ∈ C) ∨ Φ x y := fun x y hxy ↦ by
      rcases (hB x y).mp hxy with ⟨hx, hy⟩ | hinf
      · exact .inl ⟨hx, hy⟩
      · exact .inr hinf.2
    let R : M → M → Prop := fun x z ↦ Φ x z ∨ ∃ y₁ ∈ C, ∃ y₂ ∈ C, Φ x y₁ ∧ Φ y₂ z
    have hsup_R : ∀ x z : M, (θ ⊔ Φ) x z → R x z := by
      intro x z hxz
      have hgen := Congruence.sup_rel_iff_reflTransGen.mp hxz
      clear hxz
      induction hgen with
      | refl => exact .inl (Φ.refl x)
      | @tail u v _ huv ih =>
        rcases huv with hθ | hΦ
        · rcases hθ_rel u v hθ with ⟨huC, hvC⟩ | hΦuv
          · rcases ih with hΦxu | ⟨y₁, hy₁C, _, _, hxy₁, _⟩
            · exact .inr ⟨u, huC, v, hvC, hΦxu, Φ.refl v⟩
            · exact .inr ⟨y₁, hy₁C, v, hvC, hxy₁, Φ.refl v⟩
          · rcases ih with hΦxu | ⟨y₁, hy₁C, y₂, hy₂C, hxy₁, hy₂u⟩
            · exact .inl (Φ.trans hΦxu hΦuv)
            · exact .inr ⟨y₁, hy₁C, y₂, hy₂C, hxy₁, Φ.trans hy₂u hΦuv⟩
        · rcases ih with hΦxu | ⟨y₁, hy₁C, y₂, hy₂C, hxy₁, hy₂u⟩
          · exact .inl (Φ.trans hΦxu hΦ)
          · exact .inr ⟨y₁, hy₁C, y₂, hy₂C, hxy₁, Φ.trans hy₂u hΦ⟩
    refine ⟨lt_of_le_of_ne le_sup_right fun hsup_eq ↦ hcov.lt.ne ?_, fun Ψ hΦΨ hΨsup ↦ ?_⟩
    · have hθΦ : θ ≤ Φ := le_sup_left.trans hsup_eq.symm.le
      exact le_antisymm inf_le_left (le_inf le_rfl hθΦ)
    · have hle1 : θ ⊓ Φ ≤ Ψ ⊓ θ := le_inf (inf_le_right.trans hΦΨ.le) inf_le_left
      rcases hcov.eq_or_eq hle1 inf_le_right with hinf_eq | hinf_eq
      · apply hΦΨ.not_ge
        intro x z hxz
        rcases hsup_R x z (hΨsup.le hxz) with hΦxz | ⟨y₁, hy₁C, y₂, hy₂C, hxy₁, hy₂z⟩
        · exact hΦxz
        · have hθ12 : θ y₁ y₂ := (hB y₁ y₂).mpr (.inl ⟨hy₁C, hy₂C⟩)
          have hΨ12 : Ψ y₁ y₂ :=
            Ψ.trans (hΦΨ.le (Φ.symm hxy₁)) (Ψ.trans hxz (hΦΨ.le (Φ.symm hy₂z)))
          have hinf12 : (θ ⊓ Φ) y₁ y₂ := by
            rw [← hinf_eq]
            exact ⟨hΨ12, hθ12⟩
          exact Φ.trans hxy₁ (Φ.trans hinf12.2 hy₂z)
      · have hθΨ : θ ≤ Ψ := hinf_eq.symm.le.trans inf_le_left
        exact hΨsup.not_ge (sup_le hθΨ hΦΨ.le)

/-- Aglianò–Kearnes congruence semimodularity theorem: if an equational variety `V` satisfies the
one-block property on every member, then `L.Congruence A` is upper semimodular for every `A ∈ V`. -/
theorem isUpperModularLattice_congruence_of_oneBlock_variety {L : Language.{u, v}}
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V)
    (hob : ∀ A ∈ V, HasOneBlockProperty L A) {A : Bundled.{max u w} L.Structure} (hA : A ∈ V) :
    IsUpperModularLattice (L.Congruence A) := by
  exact isUpperModularLattice_congruence_of_quotients_oneBlock A fun θ ↦
    hob (Bundled.of θ.Quotient) (hV.quotient_mem hA θ)

/-- Over `Language.empty`, every structure is a Rees algebra, so `Set.univ` satisfies
`IsReesVariety`. -/
theorem isReesVariety_univ_empty :
    IsReesVariety (Set.univ : Set (Bundled.{w} Language.empty.Structure)) := by
  exact fun A _ ↦ isReesAlgebra_empty A

/-- Over `binLanguage`, the product `BoolXor × BoolXor` does not satisfy the one-block property. -/
theorem not_hasOneBlockProperty_boolXor_prod :
    ¬ HasOneBlockProperty binLanguage (BoolXor × BoolXor) := by
  intro hob
  let fstHom : (BoolXor × BoolXor) →[binLanguage] BoolXor :=
    { toFun := Prod.fst
      map_fun' := @fun n f x ↦ by
        rcases n with _ | _ | _ | _
        · exact f.elim
        · exact f.elim
        · rfl
        · exact f.elim
      map_rel' := @fun _ r _ ↦ r.elim }
  let θ := Congruence.ker fstHom
  have hcov : CovBy (⊥ : binLanguage.Congruence (BoolXor × BoolXor)) θ := by
    refine ⟨bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_, fun ψ hbotψ hψlt ↦ ?_⟩
    · have hrel : θ (⟨false⟩, ⟨false⟩) (⟨false⟩, ⟨true⟩) := rfl
      rw [hbot, Congruence.bot_rel] at hrel
      exact Bool.false_ne_true (congrArg (fun p : BoolXor × BoolXor ↦ p.2.toBool) hrel)
    · have hψ_ne : ψ ≠ ⊥ := bot_lt_iff_ne_bot.mp hbotψ
      have hex : ∃ u v : BoolXor × BoolXor, ψ u v ∧ u ≠ v := by
        by_contra hn; push Not at hn
        exact hψ_ne (Congruence.ext fun u v ↦ ⟨hn u v, fun huv ↦ huv ▸ ψ.refl u⟩)
      obtain ⟨⟨⟨u₁⟩, ⟨u₂⟩⟩, ⟨⟨v₁⟩, ⟨v₂⟩⟩, huv, hne⟩ := hex
      have hu₁v₁ : (⟨u₁⟩ : BoolXor) = ⟨v₁⟩ := hψlt.le huv
      cases hu₁v₁
      have hu₂v₂ : u₂ ≠ v₂ := fun h ↦ hne (by subst h; rfl)
      apply hψlt.not_ge
      rintro ⟨⟨a₁⟩, ⟨a₂⟩⟩ ⟨⟨b₁⟩, ⟨b₂⟩⟩ hab
      have ha₁b₁ : a₁ = b₁ := congrArg BoolXor.toBool hab
      subst ha₁b₁
      by_cases hab₂ : a₂ = b₂
      · subst hab₂; exact ψ.refl _
      · have hshift : ψ
            (Structure.funMap (L := binLanguage) binOp
              ![(⟨u₁⟩, ⟨u₂⟩), (⟨u₁ != a₁⟩, ⟨u₂ != a₂⟩)])
            (Structure.funMap (L := binLanguage) binOp
              ![(⟨u₁⟩, ⟨v₂⟩), (⟨u₁ != a₁⟩, ⟨u₂ != a₂⟩)]) :=
          ψ.fun_equiv binOp fun i ↦ by fin_cases i; exacts [huv, ψ.refl _]
        have heq1 : (Structure.funMap (L := binLanguage) binOp
            ![(⟨u₁⟩, ⟨u₂⟩), (⟨u₁ != a₁⟩, ⟨u₂ != a₂⟩)] : BoolXor × BoolXor) =
            (⟨a₁⟩, ⟨a₂⟩) := by
          cases u₁ <;> cases a₁ <;> cases u₂ <;> cases a₂ <;> rfl
        have heq2 : (Structure.funMap (L := binLanguage) binOp
            ![(⟨u₁⟩, ⟨v₂⟩), (⟨u₁ != a₁⟩, ⟨u₂ != a₂⟩)] : BoolXor × BoolXor) =
            (⟨a₁⟩, ⟨b₂⟩) := by
          cases u₁ <;> cases a₁ <;> cases u₂ <;> cases v₂ <;> cases a₂ <;> cases b₂ <;>
            first | exact (hu₂v₂ rfl).elim | exact (hab₂ rfl).elim | rfl
        rwa [heq1, heq2] at hshift
  obtain ⟨_, huniv⟩ := Congruence.hasUniqueNontrivialClass_iff.mp (hob θ hcov)
  have hrel0 : θ (⟨false⟩, ⟨false⟩) (⟨false⟩, ⟨true⟩) := rfl
  have hrel1 : θ (⟨true⟩, ⟨false⟩) (⟨true⟩, ⟨true⟩) := rfl
  have hne0 : ((⟨false⟩, ⟨false⟩) : BoolXor × BoolXor) ≠ (⟨false⟩, ⟨true⟩) := by decide
  have hne1 : ((⟨true⟩, ⟨false⟩) : BoolXor × BoolXor) ≠ (⟨true⟩, ⟨true⟩) := by decide
  have hfalse : θ (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨false⟩) :=
    huniv _ _ _ _ hrel0 hne0 hrel1 hne1
  exact Bool.false_ne_true (congrArg BoolXor.toBool hfalse)

end OneBlockSemimodularity

end FirstOrder.Language
