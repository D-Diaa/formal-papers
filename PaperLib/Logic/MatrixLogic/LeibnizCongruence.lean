module

public import PaperLib.Logic.MatrixLogic.PNMatrix
public import PaperLib.ModelTheory.UniversalAlgebra.Congruence

/-!
# Leibniz Congruence, Reduced Matrices, and Monadic PNMatrices

General theory of Leibniz congruences and reduced logical matrices over arbitrary algebraic
signatures `L : FirstOrder.Language`, together with unary separators, monadic PNmatrices, and
discriminators. All results are proved under standard Lean axioms.

## Main declarations

- `MatrixLogic.LogicalMatrix.IsCompatibleCongruence`,
  `MatrixLogic.LogicalMatrix.leibnizCongruence`,
  `MatrixLogic.LogicalMatrix.leibnizCongruence_isCompatible`,
  `MatrixLogic.LogicalMatrix.le_leibnizCongruence_iff`,
  `MatrixLogic.LogicalMatrix.reducedMatrix`, `MatrixLogic.LogicalMatrix.IsReduced`,
  `MatrixLogic.LogicalMatrix.setSetRel_reducedMatrix_eq`,
  `MatrixLogic.LogicalMatrix.setFmlaRel_reducedMatrix_eq`,
  `MatrixLogic.LogicalMatrix.isReduced_reducedMatrix`:
  Leibniz congruences and reduced logical matrices.
- `MatrixLogic.PNMatrix.evalUnary`, `MatrixLogic.PNMatrix.IsSeparator`,
  `MatrixLogic.PNMatrix.Separates`, `MatrixLogic.PNMatrix.IsMonadic`,
  `MatrixLogic.PNMatrix.Discriminator`,
  `MatrixLogic.PNMatrix.nonempty_discriminator_iff_isMonadic`,
  `MatrixLogic.PNMatrix.exists_finite_discriminator_of_isMonadic`,
  `MatrixLogic.PNMatrix.Discriminator.var_eq_of_agree`:
  unary separators, monadic PNmatrices, and discriminators.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace MatrixLogic

/-! ### 1. Leibniz Congruence and Reduced Logical Matrices -/

section LeibnizCongruence

variable {L : Language.{u, v}} {A : Type w} [L.Structure A] [Nonempty A]

/-- Scoped `Nonempty` instance on the congruence quotient `c.Quotient` of a nonempty structure. -/
scoped instance instNonemptyCongruenceQuotient {M : Type w} [L.Structure M] [Nonempty M]
    (c : L.Congruence M) : Nonempty c.Quotient :=
  Nonempty.map c.toQuotient inferInstance

/-- A congruence `c : L.Congruence A` is *compatible* with `M` if `M.designated` is saturated
under `c`. -/
def LogicalMatrix.IsCompatibleCongruence (M : LogicalMatrix L A) (c : L.Congruence A) : Prop :=
  ∀ ⦃a b : A⦄, a ∈ M.designated → c a b → b ∈ M.designated

/-- Definitional expansion of `LogicalMatrix.IsCompatibleCongruence`. -/
theorem LogicalMatrix.isCompatibleCongruence_def (M : LogicalMatrix L A) (c : L.Congruence A) :
    M.IsCompatibleCongruence c =
      ∀ ⦃a b : A⦄, a ∈ M.designated → c a b → b ∈ M.designated := by rfl

/-- Characterization of `LogicalMatrix.IsCompatibleCongruence`. -/
@[simp, grind =]
theorem LogicalMatrix.isCompatibleCongruence_iff (M : LogicalMatrix L A) (c : L.Congruence A) :
    M.IsCompatibleCongruence c ↔
      ∀ ⦃a b : A⦄, a ∈ M.designated → c a b → b ∈ M.designated := by rfl

/-- Symmetric form of compatibility: `c`-related elements agree on membership in `M.designated`. -/
theorem LogicalMatrix.IsCompatibleCongruence.mem_designated_iff {M : LogicalMatrix L A}
    {c : L.Congruence A} (hc : M.IsCompatibleCongruence c) {a b : A} (hab : c a b) :
    a ∈ M.designated ↔ b ∈ M.designated :=
  ⟨fun ha ↦ hc ha hab, fun hb ↦ hc hb (c.symm hab)⟩

/-- The identity congruence `⊥` is compatible with every logical matrix. -/
theorem LogicalMatrix.isCompatibleCongruence_bot (M : LogicalMatrix L A) :
    M.IsCompatibleCongruence ⊥ := by
  intro a b ha hab; rw [Congruence.bot_rel] at hab; exact hab ▸ ha

/-- The *Leibniz congruence* $\Omega(\mathbb{M})$: the greatest congruence compatible with `M`. -/
def LogicalMatrix.leibnizCongruence (M : LogicalMatrix L A) : L.Congruence A :=
  sSup {c : L.Congruence A | M.IsCompatibleCongruence c}

/-- Definitional expansion of `LogicalMatrix.leibnizCongruence`. -/
theorem LogicalMatrix.leibnizCongruence_def (M : LogicalMatrix L A) :
    M.leibnizCongruence = sSup {c : L.Congruence A | M.IsCompatibleCongruence c} := by rfl

/-- Every compatible congruence lies below the Leibniz congruence. -/
theorem LogicalMatrix.le_leibnizCongruence_of_isCompatible (M : LogicalMatrix L A)
    {c : L.Congruence A} (hc : M.IsCompatibleCongruence c) :
    c ≤ M.leibnizCongruence :=
  le_sSup hc

omit [Nonempty A] in
private theorem funMap_reflTransGen_update {S : Set (L.Congruence A)} {n : ℕ}
    (f : L.Functions n) (z : Fin n → A) (i₀ : Fin n) {u v : A}
    (h : Relation.ReflTransGen (fun x y ↦ ∃ c ∈ S, c x y) u v) :
    Relation.ReflTransGen (fun x y ↦ ∃ c ∈ S, c x y)
      (Structure.funMap f (Function.update z i₀ u))
      (Structure.funMap f (Function.update z i₀ v)) := by
  classical
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail w y _ hwy ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases hwy with ⟨c, hcS, hcwy⟩
    refine ⟨c, hcS, c.fun_equiv f fun j ↦ ?_⟩
    by_cases hj : j = i₀
    · subst hj; simpa only [Function.update_self] using hcwy
    · simp only [Function.update_of_ne hj]; exact c.refl (z j)

omit [Nonempty A] in
private theorem funMap_reflTransGen {S : Set (L.Congruence A)} {n : ℕ}
    (f : L.Functions n) {x y : Fin n → A}
    (h : ∀ i : Fin n, Relation.ReflTransGen (fun a b ↦ ∃ c ∈ S, c a b) (x i) (y i)) :
    Relation.ReflTransGen (fun a b ↦ ∃ c ∈ S, c a b)
      (Structure.funMap f x) (Structure.funMap f y) := by
  classical
  let mix : ℕ → Fin n → A := fun k i ↦ if i.val < k then y i else x i
  have hstep : ∀ k : ℕ, k ≤ n →
      Relation.ReflTransGen (fun a b ↦ ∃ c ∈ S, c a b)
        (Structure.funMap f (mix 0)) (Structure.funMap f (mix k)) := by
    intro k hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      have hklt : k < n := Nat.lt_of_succ_le hk
      let i₀ : Fin n := ⟨k, hklt⟩
      have hupd0 : Function.update (mix k) i₀ (x i₀) = mix k := by
        funext j; by_cases hj : j = i₀
        · subst hj; simp [mix, i₀]
        · simp [Function.update_of_ne hj]
      have hupd1 : Function.update (mix k) i₀ (y i₀) = mix (k + 1) := by
        funext j; by_cases hj : j = i₀
        · subst hj; simp [mix, i₀]
        · simp only [Function.update_of_ne hj, mix]
          have hne : j.val ≠ k := fun hval ↦ hj (Fin.ext hval)
          have hiff : j.val < k ↔ j.val < k + 1 := by omega
          simp [hiff]
      have htr := funMap_reflTransGen_update f (mix k) i₀ (h i₀)
      rw [hupd0, hupd1] at htr
      exact (ih (Nat.le_of_lt hklt)).trans htr
  have h0 : mix 0 = x := by funext i; simp [mix]
  have hn : mix n = y := by funext i; simp [mix, i.isLt]
  have hres := hstep n le_rfl
  rw [h0, hn] at hres; exact hres

/-- The Leibniz congruence `M.leibnizCongruence` is itself compatible with `M`. -/
theorem LogicalMatrix.leibnizCongruence_isCompatible (M : LogicalMatrix L A) :
    M.IsCompatibleCongruence M.leibnizCongruence := by
  let S : Set (L.Congruence A) := {c : L.Congruence A | M.IsCompatibleCongruence c}
  let T : A → A → Prop := Relation.ReflTransGen fun x y ↦ ∃ c ∈ S, c x y
  have hsymm : ∀ {x y : A}, T x y → T y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail w z _ hwz ih =>
      rcases hwz with ⟨c, hcS, hcwz⟩
      exact Relation.ReflTransGen.head ⟨c, hcS, c.symm hcwz⟩ ih
  let cT : L.Congruence A :=
    { toSetoid := ⟨T, ⟨fun _ ↦ Relation.ReflTransGen.refl, fun h ↦ hsymm h,
        fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
      fun_equiv' := fun f _ _ h ↦ funMap_reflTransGen f h }
  have hle : M.leibnizCongruence ≤ cT :=
    sSup_le fun c hcS x y hxy ↦ Relation.ReflTransGen.single ⟨c, hcS, hxy⟩
  intro a b ha hab
  have hTab : T a b := hle hab
  clear hab
  induction hTab with
  | refl => exact ha
  | @tail w z _ hwz ih => rcases hwz with ⟨c, hcS, hcwz⟩; exact hcS ih hcwz

/-- A congruence `c` lies below `M.leibnizCongruence` iff `c` is compatible with `M`. -/
theorem LogicalMatrix.le_leibnizCongruence_iff (M : LogicalMatrix L A) (c : L.Congruence A) :
    c ≤ M.leibnizCongruence ↔ M.IsCompatibleCongruence c :=
  ⟨fun hle _ _ ha hab ↦ M.leibnizCongruence_isCompatible ha (hle hab),
   M.le_leibnizCongruence_of_isCompatible⟩

/-- The *reduced matrix* $\mathbb{M}^* = \mathbb{M}/\Omega(\mathbb{M})$. -/
def LogicalMatrix.reducedMatrix (M : LogicalMatrix L A) :
    LogicalMatrix L M.leibnizCongruence.Quotient where
  designated := M.leibnizCongruence.quotMk '' M.designated

/-- Definitional expansion of `LogicalMatrix.reducedMatrix`. -/
theorem LogicalMatrix.reducedMatrix_def (M : LogicalMatrix L A) :
    M.reducedMatrix = ⟨M.leibnizCongruence.quotMk '' M.designated⟩ := by rfl

/-- Designated values of `M.reducedMatrix`. -/
@[simp, grind =]
theorem LogicalMatrix.designated_reducedMatrix (M : LogicalMatrix L A) :
    M.reducedMatrix.designated = M.leibnizCongruence.quotMk '' M.designated := by rfl

/-- Membership of `M.leibnizCongruence.quotMk a` in `M.reducedMatrix.designated` is equivalent to
membership of `a` in `M.designated`. -/
theorem LogicalMatrix.quotMk_mem_reducedMatrix_designated_iff (M : LogicalMatrix L A) (a : A) :
    M.leibnizCongruence.quotMk a ∈ M.reducedMatrix.designated ↔ a ∈ M.designated := by
  simp only [LogicalMatrix.designated_reducedMatrix, Set.mem_image]
  exact ⟨fun ⟨_, hb, hba⟩ ↦ M.leibnizCongruence_isCompatible hb (Congruence.quotMk_eq_iff.mp hba),
    fun ha ↦ ⟨a, ha, rfl⟩⟩

/-- A logical matrix `M` is *reduced* if its Leibniz congruence is `⊥`. -/
def LogicalMatrix.IsReduced (M : LogicalMatrix L A) : Prop :=
  M.leibnizCongruence = ⊥

/-- Definitional expansion of `LogicalMatrix.IsReduced`. -/
theorem LogicalMatrix.isReduced_def (M : LogicalMatrix L A) :
    M.IsReduced = (M.leibnizCongruence = ⊥) := by rfl

/-- Characterization of `LogicalMatrix.IsReduced`. -/
@[simp, grind =]
theorem LogicalMatrix.isReduced_iff (M : LogicalMatrix L A) :
    M.IsReduced ↔ M.leibnizCongruence = ⊥ := by rfl

/-- Quotienting `M` by its Leibniz congruence preserves its $\textsc{Set-Set}$ consequence. -/
theorem LogicalMatrix.setSetRel_reducedMatrix_eq (M : LogicalMatrix L A) (P : Type*) :
    M.reducedMatrix.setSetRel P = M.setSetRel P := by
  ext Γ Δ; simp only [LogicalMatrix.setSetRel_iff]
  constructor
  · intro h v hΓ
    obtain ⟨δ, hδΔ, hδD⟩ := h (M.leibnizCongruence.quotMk ∘ v) fun γ hγ ↦ by
      rw [Congruence.realize_term_quotMk, LogicalMatrix.quotMk_mem_reducedMatrix_designated_iff]
      exact hΓ γ hγ
    rw [Congruence.realize_term_quotMk,
      LogicalMatrix.quotMk_mem_reducedMatrix_designated_iff] at hδD
    exact ⟨δ, hδΔ, hδD⟩
  · intro h v' hΓ
    choose v hv using fun p : P ↦ M.leibnizCongruence.quotMk_surjective (v' p)
    have hcomp : M.leibnizCongruence.quotMk ∘ v = v' := funext hv
    obtain ⟨δ, hδΔ, hδD⟩ := h v fun γ hγ ↦ by
      have hmem := hΓ γ hγ
      rw [← hcomp, Congruence.realize_term_quotMk,
        LogicalMatrix.quotMk_mem_reducedMatrix_designated_iff] at hmem
      exact hmem
    refine ⟨δ, hδΔ, ?_⟩
    rw [← hcomp, Congruence.realize_term_quotMk,
      LogicalMatrix.quotMk_mem_reducedMatrix_designated_iff]
    exact hδD

/-- Quotienting `M` by its Leibniz congruence preserves its $\textsc{Set-Fmla}$ consequence. -/
theorem LogicalMatrix.setFmlaRel_reducedMatrix_eq (M : LogicalMatrix L A) (P : Type*) :
    M.reducedMatrix.setFmlaRel P = M.setFmlaRel P := by
  rw [← LogicalMatrix.setSetCompanion_setSetRel, ← LogicalMatrix.setSetCompanion_setSetRel,
    LogicalMatrix.setSetRel_reducedMatrix_eq]

/-- The reduced matrix `M.reducedMatrix` is reduced (`M.reducedMatrix.IsReduced`). -/
theorem LogicalMatrix.isReduced_reducedMatrix (M : LogicalMatrix L A) :
    M.reducedMatrix.IsReduced := by
  rw [LogicalMatrix.isReduced_iff, eq_bot_iff]
  refine sSup_le fun η hη ↦ ?_
  let d : L.Congruence A := η.comap M.leibnizCongruence.quotMk
  have hd_compat : M.IsCompatibleCongruence d := fun a b ha hab ↦
    (M.quotMk_mem_reducedMatrix_designated_iff b).mp
      (hη ((M.quotMk_mem_reducedMatrix_designated_iff a).mpr ha) hab)
  have hd_le : d ≤ M.leibnizCongruence := M.le_leibnizCongruence_of_isCompatible hd_compat
  intro q₁ q₂ hq
  induction q₁ using Congruence.induction_on with | h x
  induction q₂ using Congruence.induction_on with | h y
  rw [Congruence.bot_rel, Congruence.toQuotient_eq_iff]
  exact hd_le hq

end LeibnizCongruence

/-! ### 2. PNMatrix Separators, Discriminators, and Monadicity -/

section SeparatorsAndMonadicity

variable {L : Language.{u, v}} {A : Type w} [MultiStructure L A] [Nonempty A]

/-- Set of truth values obtained by evaluating a unary schema `θ : L.Term Unit` under valuations
assigning `a` to `Term.var ()`. -/
def PNMatrix.evalUnary (_M : PNMatrix L A) (θ : L.Term Unit) (a : A) : Set A :=
  {y | ∃ v : L.Term Unit → A, MultiStructure.IsValuation v ∧ v (Term.var ()) = a ∧ v θ = y}

/-- Definitional expansion of `PNMatrix.evalUnary`. -/
theorem PNMatrix.evalUnary_def (M : PNMatrix L A) (θ : L.Term Unit) (a : A) :
    M.evalUnary θ a =
      {y | ∃ v : L.Term Unit → A,
        MultiStructure.IsValuation v ∧ v (Term.var ()) = a ∧ v θ = y} := by rfl

/-- Membership characterization for `PNMatrix.evalUnary`. -/
@[simp, grind =]
theorem PNMatrix.mem_evalUnary_iff (M : PNMatrix L A) (θ : L.Term Unit) (a y : A) :
    y ∈ M.evalUnary θ a ↔
      ∃ v : L.Term Unit → A,
        MultiStructure.IsValuation v ∧ v (Term.var ()) = a ∧ v θ = y := by rfl

/-- Evaluating `Term.var ()` at `a` yields a subset of `{a}`. -/
theorem PNMatrix.evalUnary_var_subset (M : PNMatrix L A) (a : A) :
    M.evalUnary (Term.var ()) a ⊆ {a} := by
  rintro y ⟨v, _, hva, hvy⟩; rw [Set.mem_singleton_iff, ← hvy, hva]

/-- Over a total multialgebra, `M.evalUnary (Term.var ()) a = {a}`. -/
theorem PNMatrix.evalUnary_var_eq_singleton (M : PNMatrix L A)
    (htot : MultiStructure.IsTotal L A) (a : A) :
    M.evalUnary (Term.var ()) a = {a} := by
  refine Set.Subset.antisymm (M.evalUnary_var_subset a) ?_
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  rw [hy]
  obtain ⟨v, hv, hvar⟩ := MultiStructure.exists_isValuation_extending_var htot (fun _ : Unit ↦ a)
  exact ⟨v, hv, hvar (), hvar ()⟩

/-- A unary schema `θ : L.Term Unit` *separates* truth values `x` and `y` in `M`. -/
def PNMatrix.IsSeparator (M : PNMatrix L A) (θ : L.Term Unit) (x y : A) : Prop :=
  (M.evalUnary θ x ⊆ M.designated ∧ M.evalUnary θ y ⊆ M.designatedᶜ) ∨
    (M.evalUnary θ x ⊆ M.designatedᶜ ∧ M.evalUnary θ y ⊆ M.designated)

/-- Definitional expansion of `PNMatrix.IsSeparator`. -/
theorem PNMatrix.isSeparator_def (M : PNMatrix L A) (θ : L.Term Unit) (x y : A) :
    M.IsSeparator θ x y =
      ((M.evalUnary θ x ⊆ M.designated ∧ M.evalUnary θ y ⊆ M.designatedᶜ) ∨
        (M.evalUnary θ x ⊆ M.designatedᶜ ∧ M.evalUnary θ y ⊆ M.designated)) := by rfl

/-- Characterization of `PNMatrix.IsSeparator`. -/
@[simp, grind =]
theorem PNMatrix.isSeparator_iff (M : PNMatrix L A) (θ : L.Term Unit) (x y : A) :
    M.IsSeparator θ x y ↔
      (M.evalUnary θ x ⊆ M.designated ∧ M.evalUnary θ y ⊆ M.designatedᶜ) ∨
        (M.evalUnary θ x ⊆ M.designatedᶜ ∧ M.evalUnary θ y ⊆ M.designated) := by rfl

/-- Direct valuation characterization of `PNMatrix.IsSeparator`. -/
theorem PNMatrix.isSeparator_iff_valuations (M : PNMatrix L A) (θ : L.Term Unit) (x y : A) :
    M.IsSeparator θ x y ↔
      ((∀ v : L.Term Unit → A, MultiStructure.IsValuation v →
          v (Term.var ()) = x → v θ ∈ M.designated) ∧
        (∀ v : L.Term Unit → A, MultiStructure.IsValuation v →
          v (Term.var ()) = y → v θ ∉ M.designated)) ∨
      ((∀ v : L.Term Unit → A, MultiStructure.IsValuation v →
          v (Term.var ()) = x → v θ ∉ M.designated) ∧
        (∀ v : L.Term Unit → A, MultiStructure.IsValuation v →
          v (Term.var ()) = y → v θ ∈ M.designated)) := by
  have hsubD : ∀ z : A, M.evalUnary θ z ⊆ M.designated ↔
      ∀ v : L.Term Unit → A, MultiStructure.IsValuation v →
        v (Term.var ()) = z → v θ ∈ M.designated := fun z ↦
    ⟨fun h v hv hvz ↦ h ⟨v, hv, hvz, rfl⟩, fun h _ ⟨v, hv, hvz, hy⟩ ↦ hy ▸ h v hv hvz⟩
  have hsubC : ∀ z : A, M.evalUnary θ z ⊆ M.designatedᶜ ↔
      ∀ v : L.Term Unit → A, MultiStructure.IsValuation v →
        v (Term.var ()) = z → v θ ∉ M.designated := fun z ↦
    ⟨fun h v hv hvz ↦ h ⟨v, hv, hvz, rfl⟩, fun h _ ⟨v, hv, hvz, hy⟩ ↦ hy ▸ h v hv hvz⟩
  simp only [PNMatrix.isSeparator_iff, hsubD, hsubC]

/-- Separation is symmetric in `x` and `y`. -/
theorem PNMatrix.IsSeparator.symm {M : PNMatrix L A} {θ : L.Term Unit} {x y : A}
    (h : M.IsSeparator θ x y) : M.IsSeparator θ y x :=
  h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)

/-- A designated value and an undesignated value are always separated by `Term.var ()`. -/
theorem PNMatrix.isSeparator_var_of_mem_notMem (M : PNMatrix L A) {x y : A}
    (hx : x ∈ M.designated) (hy : y ∉ M.designated) :
    M.IsSeparator (Term.var ()) x y :=
  Or.inl ⟨(M.evalUnary_var_subset x).trans (Set.singleton_subset_iff.mpr hx),
    (M.evalUnary_var_subset y).trans (Set.singleton_subset_iff.mpr hy)⟩

/-- A set of unary schemas `Θ` *separates* `x` and `y` in `M`. -/
def PNMatrix.Separates (M : PNMatrix L A) (Θ : Set (L.Term Unit)) (x y : A) : Prop :=
  ∃ θ ∈ Θ, M.IsSeparator θ x y

/-- Definitional expansion of `PNMatrix.Separates`. -/
theorem PNMatrix.separates_def (M : PNMatrix L A) (Θ : Set (L.Term Unit)) (x y : A) :
    M.Separates Θ x y = ∃ θ ∈ Θ, M.IsSeparator θ x y := by rfl

/-- Characterization of `PNMatrix.Separates`. -/
@[simp, grind =]
theorem PNMatrix.separates_iff (M : PNMatrix L A) (Θ : Set (L.Term Unit)) (x y : A) :
    M.Separates Θ x y ↔ ∃ θ ∈ Θ, M.IsSeparator θ x y := by rfl

/-- `PNMatrix.Separates` is symmetric in `x` and `y`. -/
theorem PNMatrix.Separates.symm {M : PNMatrix L A} {Θ : Set (L.Term Unit)} {x y : A}
    (h : M.Separates Θ x y) : M.Separates Θ y x :=
  let ⟨θ, hθ, hsep⟩ := h; ⟨θ, hθ, hsep.symm⟩

/-- `PNMatrix.Separates` is monotone in `Θ`. -/
theorem PNMatrix.Separates.mono {M : PNMatrix L A} {Θ₁ Θ₂ : Set (L.Term Unit)} {x y : A}
    (hsub : Θ₁ ⊆ Θ₂) (h : M.Separates Θ₁ x y) : M.Separates Θ₂ x y :=
  let ⟨θ, hθ, hsep⟩ := h; ⟨θ, hsub hθ, hsep⟩

/-- A PNmatrix `M` is *monadic* if every pair of distinct truth values is separated by some unary
schema `θ : L.Term Unit`. -/
def PNMatrix.IsMonadic (M : PNMatrix L A) : Prop :=
  ∀ x y : A, x ≠ y → ∃ θ : L.Term Unit, M.IsSeparator θ x y

/-- Definitional expansion of `PNMatrix.IsMonadic`. -/
theorem PNMatrix.isMonadic_def (M : PNMatrix L A) :
    M.IsMonadic = ∀ x y : A, x ≠ y → ∃ θ : L.Term Unit, M.IsSeparator θ x y := by rfl

/-- Characterization of `PNMatrix.IsMonadic`. -/
@[simp, grind =]
theorem PNMatrix.isMonadic_iff (M : PNMatrix L A) :
    M.IsMonadic ↔ ∀ x y : A, x ≠ y → ∃ θ : L.Term Unit, M.IsSeparator θ x y := by rfl

/-- A *discriminator* (monadic separator family) for a PNmatrix `M`. -/
structure PNMatrix.Discriminator (M : PNMatrix L A) where
  /-- Set of unary separator schemas $\Theta \subseteq L.\mathrm{Term}\,\mathrm{Unit}$. -/
  separators : Set (L.Term Unit)
  /-- Every pair of distinct truth values is separated by some formula in `separators`. -/
  separates : ∀ ⦃x y : A⦄, x ≠ y → M.Separates separators x y

/-- A PNmatrix is monadic iff it admits a discriminator. -/
theorem PNMatrix.nonempty_discriminator_iff_isMonadic (M : PNMatrix L A) :
    Nonempty M.Discriminator ↔ M.IsMonadic := by
  constructor
  · rintro ⟨d⟩ x y hxy; obtain ⟨θ, _, hsep⟩ := d.separates hxy; exact ⟨θ, hsep⟩
  · intro hmon
    exact ⟨⟨Set.univ, fun x y hxy ↦ let ⟨θ, hsep⟩ := hmon x y hxy; ⟨θ, Set.mem_univ _, hsep⟩⟩⟩

/-- Every finite monadic PNmatrix admits a discriminator with finitely many separator formulas. -/
theorem PNMatrix.exists_finite_discriminator_of_isMonadic [Finite A] (M : PNMatrix L A)
    (hmon : M.IsMonadic) :
    ∃ d : M.Discriminator, d.separators.Finite := by
  classical
  let pairs : Set (A × A) := {p | p.1 ≠ p.2}
  have hpairs_fin : pairs.Finite := Set.toFinite pairs
  choose f hf using fun p : pairs ↦ hmon p.1.1 p.1.2 p.2
  have _ : Finite pairs := hpairs_fin.to_subtype
  exact ⟨⟨Set.range f, fun x y hxy ↦ ⟨f ⟨(x, y), hxy⟩, ⟨⟨(x, y), hxy⟩, rfl⟩, hf ⟨(x, y), hxy⟩⟩⟩,
    Set.finite_range f⟩

/-- If two valuations on `L.Term Unit` agree on designatedness across all separators of a
discriminator `d`, then they assign the same truth value to `Term.var ()`. -/
theorem PNMatrix.Discriminator.var_eq_of_agree {M : PNMatrix L A} (d : M.Discriminator)
    {v₁ v₂ : L.Term Unit → A} (hv₁ : MultiStructure.IsValuation v₁)
    (hv₂ : MultiStructure.IsValuation v₂)
    (hagree : ∀ θ ∈ d.separators, v₁ θ ∈ M.designated ↔ v₂ θ ∈ M.designated) :
    v₁ (Term.var ()) = v₂ (Term.var ()) := by
  by_contra hne
  obtain ⟨θ, hθ, hsep⟩ := d.separates hne
  have h1 : v₁ θ ∈ M.evalUnary θ (v₁ (Term.var ())) := ⟨v₁, hv₁, rfl, rfl⟩
  have h2 : v₂ θ ∈ M.evalUnary θ (v₂ (Term.var ())) := ⟨v₂, hv₂, rfl, rfl⟩
  rcases hsep with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hy h2 ((hagree θ hθ).mp (hx h1))
  · exact hx h1 ((hagree θ hθ).mpr (hy h2))

end SeparatorsAndMonadicity

end MatrixLogic
