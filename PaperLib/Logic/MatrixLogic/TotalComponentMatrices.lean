module

public import PaperLib.Logic.MatrixLogic.PNMatrix
public import PaperLib.Logic.MatrixLogic.LeibnizCongruence
public import Mathlib.Order.Zorn

/-!
# Total Components, Matrix Equivalences, and Automorphism Non-Monadicity of PNMatrices

General theory of subset restrictions, strong isomorphisms, total components, maximal total
components (via Zorn's lemma), the Caleiro–Marcelino total-component consequence characterization,
and automorphism-based non-monadicity for partial nondeterministic matrices (PNmatrices) over
arbitrary algebraic signatures `L : FirstOrder.Language`. All results are proved under standard
Lean axioms.

## Main declarations

- `MatrixLogic.MultiStructure.restrict`, `MatrixLogic.PNMatrix.restrict`,
  `MatrixLogic.PNMatrix.isValuation_restrict_iff`: subset restrictions of multialgebras and
  PNmatrices.
- `MatrixLogic.PNMatrix.Equiv`, `MatrixLogic.PNMatrix.Equiv.setSetRel_eq`,
  `MatrixLogic.PNMatrix.Equiv.setFmlaRel_eq`, `MatrixLogic.PNMatrix.setSetRel_eq_of_equiv`,
  `MatrixLogic.PNMatrix.setFmlaRel_eq_of_equiv`: strong PNmatrix equivalences and invariance of
  $\textsc{Set-Set}$ and $\textsc{Set-Fmla}$ consequence relations.
- `MatrixLogic.PNMatrix.IsTotalComponent`, `MatrixLogic.PNMatrix.isTotalComponent_iff_isTotal`,
  `MatrixLogic.PNMatrix.IsMaximalTotalComponent`,
  `MatrixLogic.PNMatrix.exists_maximalTotalComponent_superset`,
  `MatrixLogic.PNMatrix.setSetRel_eq_totalComponents`,
  `MatrixLogic.PNMatrix.setSetRel_eq_maximalTotalComponents`,
  `MatrixLogic.PNMatrix.setFmlaRel_eq_maximalTotalComponents`: total components, Zorn existence
  of maximal total components, and the Caleiro–Marcelino total-component characterization.
- `MatrixLogic.PNMatrix.not_isSeparator_of_aut`, `MatrixLogic.PNMatrix.not_isMonadic_of_aut`,
  `MatrixLogic.PNMatrix.not_isMonadic_of_totalComponent_aut`: non-monadicity of PNmatrices
  admitting a nontrivial automorphism fixing designatedness.
-/

public section

universe u v w w₁ w₂

open FirstOrder FirstOrder.Language

namespace MatrixLogic

/-! ### 1. Restrictions and Strong Equivalences of PNMatrices -/

section RestrictAndEquiv

/-- Restriction of an `L`-multialgebra on `A` to a subset `X : Set A`. -/
@[instance_reducible]
def MultiStructure.restrict (L : Language.{u, v}) {A : Type w} [MultiStructure L A] (X : Set A) :
    MultiStructure L X where
  multiFunMap f a := {y : X | y.1 ∈ MultiStructure.multiFunMap f (fun i ↦ (a i).1)}

/-- Definitional expansion of `MultiStructure.restrict`. -/
theorem MultiStructure.restrict_def (L : Language.{u, v}) {A : Type w} [MultiStructure L A]
    (X : Set A) :
    MultiStructure.restrict L X =
      ⟨fun f a ↦ {y : X | y.1 ∈ MultiStructure.multiFunMap f (fun i ↦ (a i).1)}⟩ := by
  rfl

/-- Membership characterization for operations in `MultiStructure.restrict L X`. -/
@[simp, grind =]
theorem MultiStructure.mem_multiFunMap_restrict {L : Language.{u, v}} {A : Type w}
    [MultiStructure L A] (X : Set A) {n : ℕ} (f : L.Functions n) (a : Fin n → X) (y : X) :
    y ∈ @MultiStructure.multiFunMap L X (MultiStructure.restrict L X) n f a ↔
      y.1 ∈ MultiStructure.multiFunMap f (fun i ↦ (a i).1) := by
  rfl

/-- Restriction of a PNmatrix `M` over `A` to a nonempty subset `X : Set A`. -/
@[expose]
def PNMatrix.restrict {L : Language.{u, v}} {A : Type w} [MultiStructure L A] [Nonempty A]
    (M : PNMatrix L A) (X : Set A) [Nonempty X] :
    @PNMatrix L X (MultiStructure.restrict L X) _ :=
  @PNMatrix.mk L X (MultiStructure.restrict L X) _ {x : X | x.1 ∈ M.designated}

/-- Definitional expansion of `PNMatrix.restrict`. -/
theorem PNMatrix.restrict_def {L : Language.{u, v}} {A : Type w} [MultiStructure L A] [Nonempty A]
    (M : PNMatrix L A) (X : Set A) [Nonempty X] :
    M.restrict X =
      @PNMatrix.mk L X (MultiStructure.restrict L X) _ {x : X | x.1 ∈ M.designated} := by
  rfl

/-- Designated set of `M.restrict X`. -/
@[simp, grind =]
theorem PNMatrix.designated_restrict {L : Language.{u, v}} {A : Type w} [MultiStructure L A]
    [Nonempty A] (M : PNMatrix L A) (X : Set A) [Nonempty X] :
    @PNMatrix.designated L X (MultiStructure.restrict L X) _ (M.restrict X) =
      {x : X | x.1 ∈ M.designated} := by
  rfl

/-- Membership characterization for designated elements of `M.restrict X`. -/
@[grind =]
theorem PNMatrix.mem_designated_restrict {L : Language.{u, v}} {A : Type w} [MultiStructure L A]
    [Nonempty A] (M : PNMatrix L A) (X : Set A) [Nonempty X] (x : X) :
    x ∈ @PNMatrix.designated L X (MultiStructure.restrict L X) _ (M.restrict X) ↔
      x.1 ∈ M.designated := by
  rfl

/-- A map `v : L.Term P → X` is a valuation in `MultiStructure.restrict L X` iff `Subtype.val ∘ v`
is a valuation in `A`. -/
theorem PNMatrix.isValuation_restrict_iff {L : Language.{u, v}} {A : Type w} {P : Type*}
    [MultiStructure L A] (X : Set A) (v : L.Term P → X) :
    @MultiStructure.IsValuation L X P (MultiStructure.restrict L X) v ↔
      MultiStructure.IsValuation (fun t : L.Term P ↦ (v t).1) := by
  rw [@MultiStructure.isValuation_iff L X P (MultiStructure.restrict L X),
    MultiStructure.isValuation_iff]
  rfl

/-- Strong isomorphism (equivalence) between two PNmatrices `M₁` on `A` and `M₂` on `B`,
preserving and reflecting all multivalued operations and designated truth values. -/
structure PNMatrix.Equiv {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [s₁ : MultiStructure L A] [s₂ : MultiStructure L B] [Nonempty A] [Nonempty B]
    (M₁ : @PNMatrix L A s₁ _) (M₂ : @PNMatrix L B s₂ _) where
  /-- Underlying bijection between carriers. -/
  toEquiv : A ≃ B
  /-- Preservation and reflection of multivalued operations. -/
  map_multiFun_iff' : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A) (y : A),
    y ∈ @MultiStructure.multiFunMap L A s₁ n f a ↔
      toEquiv y ∈ @MultiStructure.multiFunMap L B s₂ n f (toEquiv ∘ a)
  /-- Preservation and reflection of designated truth values. -/
  mem_designated_iff' : ∀ a : A,
    a ∈ @PNMatrix.designated L A s₁ _ M₁ ↔ toEquiv a ∈ @PNMatrix.designated L B s₂ _ M₂

namespace PNMatrix.Equiv

variable {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
variable [s₁ : MultiStructure L A] [s₂ : MultiStructure L B] [Nonempty A] [Nonempty B]
variable {M₁ : @PNMatrix L A s₁ _} {M₂ : @PNMatrix L B s₂ _}

instance instFunLike : FunLike (PNMatrix.Equiv M₁ M₂) A B where
  coe e := e.toEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; simp only [mk.injEq]; exact Equiv.coe_fn_injective h

@[ext]
theorem ext {e₁ e₂ : PNMatrix.Equiv M₁ M₂} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Operation preservation and reflection along a `PNMatrix.Equiv`. -/
theorem map_multiFun_iff (e : PNMatrix.Equiv M₁ M₂) {n : ℕ} (f : L.Functions n)
    (a : Fin n → A) (y : A) :
    y ∈ @MultiStructure.multiFunMap L A s₁ n f a ↔
      e y ∈ @MultiStructure.multiFunMap L B s₂ n f (e ∘ a) :=
  e.map_multiFun_iff' f a y

/-- Designatedness preservation and reflection along a `PNMatrix.Equiv`. -/
theorem mem_designated_iff (e : PNMatrix.Equiv M₁ M₂) (a : A) :
    a ∈ @PNMatrix.designated L A s₁ _ M₁ ↔ e a ∈ @PNMatrix.designated L B s₂ _ M₂ :=
  e.mem_designated_iff' a

/-- Inverse equivalence of PNmatrices. -/
@[expose]
def symm (e : PNMatrix.Equiv M₁ M₂) : PNMatrix.Equiv M₂ M₁ where
  toEquiv := e.toEquiv.symm
  map_multiFun_iff' f b z := by
    have h := e.map_multiFun_iff' f (e.toEquiv.symm ∘ b) (e.toEquiv.symm z)
    have hcomp : (⇑e.toEquiv ∘ (⇑e.toEquiv.symm ∘ b)) = b := by
      funext i; exact e.toEquiv.apply_symm_apply (b i)
    rw [e.toEquiv.apply_symm_apply, hcomp] at h
    exact h.symm
  mem_designated_iff' b := by
    have h := e.mem_designated_iff' (e.toEquiv.symm b)
    rw [e.toEquiv.apply_symm_apply] at h
    exact h.symm

@[grind =]
theorem symm_apply (e : PNMatrix.Equiv M₁ M₂) (b : B) : e.symm b = e.toEquiv.symm b := rfl

@[simp, grind =]
theorem apply_symm_apply (e : PNMatrix.Equiv M₁ M₂) (b : B) : e (e.symm b) = b :=
  e.toEquiv.apply_symm_apply b

@[simp, grind =]
theorem symm_apply_apply (e : PNMatrix.Equiv M₁ M₂) (a : A) : e.symm (e a) = a :=
  e.toEquiv.symm_apply_apply a

/-- Valuation equivalence induced by `PNMatrix.Equiv`. -/
theorem isValuation_comp_iff (e : PNMatrix.Equiv M₁ M₂) {P : Type*} (v : L.Term P → A) :
    @MultiStructure.IsValuation L B P s₂ (e ∘ v) ↔ @MultiStructure.IsValuation L A P s₁ v := by
  rw [@MultiStructure.isValuation_iff L B P s₂, @MultiStructure.isValuation_iff L A P s₁]
  refine forall₃_congr fun n f ts ↦ ?_
  exact (e.map_multiFun_iff f (fun i ↦ v (ts i)) (v (Term.func f ts))).symm

/-- Strongly equivalent PNmatrices induce identical $\textsc{Set-Set}$ consequence relations. -/
theorem setSetRel_eq (e : PNMatrix.Equiv M₁ M₂) (P : Type*) :
    @PNMatrix.setSetRel L A s₁ _ M₁ P = @PNMatrix.setSetRel L B s₂ _ M₂ P := by
  ext Γ Δ
  rw [@PNMatrix.setSetRel_iff L A s₁ _ P M₁, @PNMatrix.setSetRel_iff L B s₂ _ P M₂]
  constructor
  · intro h v hv hΓ
    have hv' : @MultiStructure.IsValuation L A P s₁ (e.symm ∘ v) :=
      (e.symm.isValuation_comp_iff v).mpr hv
    obtain ⟨δ, hδΔ, hδD⟩ := h (e.symm ∘ v) hv' fun γ hγ ↦
      (e.symm.mem_designated_iff (v γ)).mp (hΓ γ hγ)
    exact ⟨δ, hδΔ, (e.symm.mem_designated_iff (v δ)).mpr hδD⟩
  · intro h v hv hΓ
    have hv' : @MultiStructure.IsValuation L B P s₂ (e ∘ v) :=
      (e.isValuation_comp_iff v).mpr hv
    obtain ⟨δ, hδΔ, hδD⟩ := h (e ∘ v) hv' fun γ hγ ↦
      (e.mem_designated_iff (v γ)).mp (hΓ γ hγ)
    exact ⟨δ, hδΔ, (e.mem_designated_iff (v δ)).mpr hδD⟩

/-- Strongly equivalent PNmatrices induce identical $\textsc{Set-Fmla}$ consequence relations. -/
theorem setFmlaRel_eq (e : PNMatrix.Equiv M₁ M₂) (P : Type*) :
    @PNMatrix.setFmlaRel L A s₁ _ M₁ P = @PNMatrix.setFmlaRel L B s₂ _ M₂ P := by
  rw [← @PNMatrix.setSetCompanion_setSetRel L A s₁ _,
    ← @PNMatrix.setSetCompanion_setSetRel L B s₂ _, e.setSetRel_eq P]

end PNMatrix.Equiv

/-- Invariance of $\textsc{Set-Set}$ consequence under an explicit carrier equivalence
preserving operations and designated values in both directions. -/
theorem PNMatrix.setSetRel_eq_of_equiv {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [s₁ : MultiStructure L A] [s₂ : MultiStructure L B] [Nonempty A] [Nonempty B]
    (M₁ : @PNMatrix L A s₁ _) (M₂ : @PNMatrix L B s₂ _) (e : A ≃ B)
    (hfun : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A) (y : A),
      y ∈ @MultiStructure.multiFunMap L A s₁ n f a ↔
        e y ∈ @MultiStructure.multiFunMap L B s₂ n f (e ∘ a))
    (hdes : ∀ a : A,
      a ∈ @PNMatrix.designated L A s₁ _ M₁ ↔ e a ∈ @PNMatrix.designated L B s₂ _ M₂)
    (P : Type*) :
    @PNMatrix.setSetRel L A s₁ _ M₁ P = @PNMatrix.setSetRel L B s₂ _ M₂ P :=
  PNMatrix.Equiv.setSetRel_eq ⟨e, hfun, hdes⟩ P

/-- Invariance of $\textsc{Set-Fmla}$ consequence under an explicit carrier equivalence
preserving operations and designated values in both directions. -/
theorem PNMatrix.setFmlaRel_eq_of_equiv {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [s₁ : MultiStructure L A] [s₂ : MultiStructure L B] [Nonempty A] [Nonempty B]
    (M₁ : @PNMatrix L A s₁ _) (M₂ : @PNMatrix L B s₂ _) (e : A ≃ B)
    (hfun : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A) (y : A),
      y ∈ @MultiStructure.multiFunMap L A s₁ n f a ↔
        e y ∈ @MultiStructure.multiFunMap L B s₂ n f (e ∘ a))
    (hdes : ∀ a : A,
      a ∈ @PNMatrix.designated L A s₁ _ M₁ ↔ e a ∈ @PNMatrix.designated L B s₂ _ M₂)
    (P : Type*) :
    @PNMatrix.setFmlaRel L A s₁ _ M₁ P = @PNMatrix.setFmlaRel L B s₂ _ M₂ P :=
  PNMatrix.Equiv.setFmlaRel_eq ⟨e, hfun, hdes⟩ P

end RestrictAndEquiv

/-! ### 2. Total Components and Maximal Total Components -/

section TotalComponents

variable {L : Language.{u, v}} {A : Type w} [MultiStructure L A] [Nonempty A]

/-- A subset `X : Set A` is a *total component* of a PNmatrix `M` if `X` is nonempty and every
operation of `L` produces at least one output in `X` on every tuple of inputs from `X`. -/
def PNMatrix.IsTotalComponent (_M : PNMatrix L A) (X : Set A) : Prop :=
  X.Nonempty ∧
    ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A),
      (∀ i, a i ∈ X) → ((MultiStructure.multiFunMap f a) ∩ X).Nonempty

/-- Definitional expansion of `PNMatrix.IsTotalComponent`. -/
theorem PNMatrix.isTotalComponent_def (M : PNMatrix L A) (X : Set A) :
    M.IsTotalComponent X =
      (X.Nonempty ∧
        ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A),
          (∀ i, a i ∈ X) → ((MultiStructure.multiFunMap f a) ∩ X).Nonempty) := by
  rfl

/-- Characterization of `PNMatrix.IsTotalComponent`. -/
@[simp, grind =]
theorem PNMatrix.isTotalComponent_iff (M : PNMatrix L A) (X : Set A) :
    M.IsTotalComponent X ↔
      X.Nonempty ∧
        ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A),
          (∀ i, a i ∈ X) → ((MultiStructure.multiFunMap f a) ∩ X).Nonempty := by
  rfl

/-- `X` is a total component of `M` iff `X` is nonempty and the restricted multialgebra
`MultiStructure.restrict L X` is total. -/
theorem PNMatrix.isTotalComponent_iff_isTotal (M : PNMatrix L A) (X : Set A) :
    M.IsTotalComponent X ↔
      X.Nonempty ∧ ∀ [Nonempty X], @MultiStructure.IsTotal L X (MultiStructure.restrict L X) := by
  rw [PNMatrix.isTotalComponent_iff]
  constructor
  · rintro ⟨hne, hclosed⟩
    refine ⟨hne, fun {_} ↦ ?_⟩
    rw [@MultiStructure.isTotal_iff L X (MultiStructure.restrict L X)]
    intro n f a
    obtain ⟨y, hyfun, hyX⟩ := hclosed f (fun i ↦ (a i).1) (fun i ↦ (a i).2)
    exact ⟨⟨y, hyX⟩, hyfun⟩
  · rintro ⟨hne, htot⟩
    let instX : Nonempty X := ⟨⟨hne.some, hne.some_mem⟩⟩
    have htot' := @htot instX
    rw [@MultiStructure.isTotal_iff L X (MultiStructure.restrict L X)] at htot'
    refine ⟨hne, fun {n} f a ha ↦ ?_⟩
    obtain ⟨⟨y, hyX⟩, hyfun⟩ := htot' f (fun i ↦ ⟨a i, ha i⟩)
    exact ⟨y, hyfun, hyX⟩

/-- A subset `X : Set A` is a *maximal total component* of `M` if `X` is a total component and
no proper superset of `X` is a total component. -/
def PNMatrix.IsMaximalTotalComponent (M : PNMatrix L A) (X : Set A) : Prop :=
  M.IsTotalComponent X ∧ ∀ Y : Set A, M.IsTotalComponent Y → X ⊆ Y → X = Y

/-- Definitional expansion of `PNMatrix.IsMaximalTotalComponent`. -/
theorem PNMatrix.isMaximalTotalComponent_def (M : PNMatrix L A) (X : Set A) :
    M.IsMaximalTotalComponent X =
      (M.IsTotalComponent X ∧ ∀ Y : Set A, M.IsTotalComponent Y → X ⊆ Y → X = Y) := by
  rfl

/-- Characterization of `PNMatrix.IsMaximalTotalComponent`. -/
@[simp, grind =]
theorem PNMatrix.isMaximalTotalComponent_iff (M : PNMatrix L A) (X : Set A) :
    M.IsMaximalTotalComponent X ↔
      M.IsTotalComponent X ∧ ∀ Y : Set A, M.IsTotalComponent Y → X ⊆ Y → X = Y := by
  rfl

private theorem chain_fin_mem_single {α : Type*} {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) (n : ℕ) (a : Fin n → α) (ha : ∀ i, a i ∈ ⋃₀ c) :
    ∃ Y ∈ c, ∀ i, a i ∈ Y := by
  induction n with
  | zero =>
    obtain ⟨Y, hYc⟩ := hne
    exact ⟨Y, hYc, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨Y₁, hY₁, ha₁⟩ := ih (fun i ↦ a i.castSucc) (fun i ↦ ha i.castSucc)
    obtain ⟨Y₂, hY₂, ha₂⟩ := Set.mem_sUnion.mp (ha (Fin.last k))
    rcases hc.total hY₁ hY₂ with hsub | hsub
    · refine ⟨Y₂, hY₂, fun i ↦ ?_⟩
      refine Fin.lastCases ha₂ (fun j ↦ hsub (ha₁ j)) i
    · refine ⟨Y₁, hY₁, fun i ↦ ?_⟩
      refine Fin.lastCases (hsub ha₂) ha₁ i

/-- Zorn extension for total components: every total component `X` of `M` is contained in a
maximal total component `Y` of `M`. -/
theorem PNMatrix.exists_maximalTotalComponent_superset (M : PNMatrix L A) {X : Set A}
    (hX : M.IsTotalComponent X) :
    ∃ Y : Set A, X ⊆ Y ∧ M.IsMaximalTotalComponent Y := by
  let S : Set (Set A) := {Z : Set A | M.IsTotalComponent Z}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ Z ∈ c, Z ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ?_, fun Z hZ ↦ Set.subset_sUnion_of_mem hZ⟩
    change M.IsTotalComponent (⋃₀ c)
    rw [PNMatrix.isTotalComponent_iff]
    refine ⟨?_, fun f a ha ↦ ?_⟩
    · obtain ⟨Z, hZ⟩ := hne
      obtain ⟨x, hx⟩ := (hcS hZ).1
      exact ⟨x, Set.mem_sUnion.mpr ⟨Z, hZ, hx⟩⟩
    · obtain ⟨Y, hYc, haY⟩ := chain_fin_mem_single hc hne _ a ha
      obtain ⟨y, hyfun, hyY⟩ := (hcS hYc).2 f a haY
      exact ⟨y, hyfun, Set.mem_sUnion.mpr ⟨Y, hYc, hyY⟩⟩
  obtain ⟨Y, hXY, hmax⟩ := zorn_subset_nonempty S hchain X hX
  exact ⟨Y, hXY, hmax.prop, fun Z hZ hYZ ↦ hmax.eq_of_subset hZ hYZ⟩

private theorem isTotalComponent_range_of_isValuation (M : PNMatrix L A) {P : Type*}
    {v : L.Term P → A} (hv : MultiStructure.IsValuation v) (t₀ : L.Term P) :
    M.IsTotalComponent (Set.range v) := by
  rw [MultiStructure.isValuation_iff] at hv
  refine ⟨⟨v t₀, ⟨t₀, rfl⟩⟩, fun {n} f a ha ↦ ?_⟩
  choose ts hts using ha
  have hmem : v (Term.func f ts) ∈ MultiStructure.multiFunMap f a := by
    have hfun : (fun i ↦ v (ts i)) = a := funext hts
    rw [← hfun]
    exact hv f ts
  exact ⟨v (Term.func f ts), hmem, ⟨Term.func f ts, rfl⟩⟩

/-- Canonical `Nonempty X` witness extracted from `M.IsTotalComponent X`. -/
theorem PNMatrix.IsTotalComponent.nonempty {M : PNMatrix L A} {X : Set A}
    (hX : M.IsTotalComponent X) : Nonempty X :=
  ⟨⟨((M.isTotalComponent_iff X).mp hX).1.some,
    ((M.isTotalComponent_iff X).mp hX).1.some_mem⟩⟩

private theorem setSetRel_of_restrict_subset (M : PNMatrix L A) {P : Type*}
    {Γ Δ : Set (L.Term P)} {X : Set A} (hX : M.IsTotalComponent X)
    (hsub : @PNMatrix.setSetRel L X (MultiStructure.restrict L X) hX.nonempty
      (@PNMatrix.restrict L A _ _ M X hX.nonempty) P Γ Δ) :
    ∀ v : L.Term P → A, MultiStructure.IsValuation v → Set.range v ⊆ X →
      (∀ γ ∈ Γ, v γ ∈ M.designated) → ∃ δ ∈ Δ, v δ ∈ M.designated := by
  intro v hv hvX hΓ
  let instX : Nonempty X := hX.nonempty
  let vX : L.Term P → X := fun t ↦ ⟨v t, hvX ⟨t, rfl⟩⟩
  have hvX_val : @MultiStructure.IsValuation L X P (MultiStructure.restrict L X) vX :=
    (PNMatrix.isValuation_restrict_iff X vX).mpr hv
  obtain ⟨δ, hδΔ, hδD⟩ :=
    (@PNMatrix.setSetRel_iff L X (MultiStructure.restrict L X) instX P
      (@PNMatrix.restrict L A _ _ M X instX)).mp hsub
      vX hvX_val (fun γ hγ ↦ (@PNMatrix.mem_designated_restrict L A _ _ M X instX (vX γ)).mpr
        (hΓ γ hγ))
  exact ⟨δ, hδΔ, (@PNMatrix.mem_designated_restrict L A _ _ M X instX (vX δ)).mp hδD⟩

/-- **Caleiro–Marcelino Total-Component Characterization**: $\textsc{Set-Set}$ consequence in a
PNmatrix `M` coincides with consequence across all total components `X` of `M`
(for any variable type `P` with `Nonempty (L.Term P)`). -/
theorem PNMatrix.setSetRel_eq_totalComponents (M : PNMatrix L A) (P : Type*)
    [Nonempty (L.Term P)] (Γ Δ : Set (L.Term P)) :
    M.setSetRel P Γ Δ ↔
      ∀ (X : Set A) (hX : M.IsTotalComponent X),
        @PNMatrix.setSetRel L X (MultiStructure.restrict L X) hX.nonempty
          (@PNMatrix.restrict L A _ _ M X hX.nonempty) P Γ Δ := by
  constructor
  · intro hM X hX
    let instX : Nonempty X := hX.nonempty
    rw [@PNMatrix.setSetRel_iff L X (MultiStructure.restrict L X) instX P
      (@PNMatrix.restrict L A _ _ M X instX)]
    intro v hv hΓ
    have hvA : MultiStructure.IsValuation (fun t : L.Term P ↦ (v t).1) :=
      (PNMatrix.isValuation_restrict_iff X v).mp hv
    obtain ⟨δ, hδΔ, hδD⟩ :=
      (M.setSetRel_iff (P := P)).mp hM (fun t ↦ (v t).1) hvA
        (fun γ hγ ↦ (@PNMatrix.mem_designated_restrict L A _ _ M X instX (v γ)).mp (hΓ γ hγ))
    exact ⟨δ, hδΔ, (@PNMatrix.mem_designated_restrict L A _ _ M X instX (v δ)).mpr hδD⟩
  · intro htot
    rw [M.setSetRel_iff (P := P)]
    intro v hv hΓ
    obtain ⟨t₀⟩ := ‹Nonempty (L.Term P)›
    have hX := isTotalComponent_range_of_isValuation M hv t₀
    exact setSetRel_of_restrict_subset M hX (htot (Set.range v) hX) v hv Set.Subset.rfl hΓ

/-- **Caleiro–Marcelino Maximal Total-Component Characterization**: $\textsc{Set-Set}$ consequence
in a PNmatrix `M` coincides with consequence across all maximal total components `X` of `M`. -/
theorem PNMatrix.setSetRel_eq_maximalTotalComponents (M : PNMatrix L A) (P : Type*)
    [Nonempty (L.Term P)] (Γ Δ : Set (L.Term P)) :
    M.setSetRel P Γ Δ ↔
      ∀ (X : Set A) (hX : M.IsMaximalTotalComponent X),
        @PNMatrix.setSetRel L X (MultiStructure.restrict L X)
          ((M.isMaximalTotalComponent_iff X).mp hX).1.nonempty
          (@PNMatrix.restrict L A _ _ M X
            ((M.isMaximalTotalComponent_iff X).mp hX).1.nonempty)
          P Γ Δ := by
  rw [PNMatrix.setSetRel_eq_totalComponents]
  refine ⟨fun h X hX ↦ h X ((M.isMaximalTotalComponent_iff X).mp hX).1, fun h X hX ↦ ?_⟩
  obtain ⟨Y, hXY, hY⟩ := M.exists_maximalTotalComponent_superset hX
  let instX : Nonempty X := hX.nonempty
  let instY : Nonempty Y := ((M.isMaximalTotalComponent_iff Y).mp hY).1.nonempty
  rw [@PNMatrix.setSetRel_iff L X (MultiStructure.restrict L X) instX P
    (@PNMatrix.restrict L A _ _ M X instX)]
  intro v hv hΓ
  let vY : L.Term P → Y := fun t ↦ ⟨(v t).1, hXY (v t).2⟩
  have hvY : @MultiStructure.IsValuation L Y P (MultiStructure.restrict L Y) vY :=
    (PNMatrix.isValuation_restrict_iff Y vY).mpr ((PNMatrix.isValuation_restrict_iff X v).mp hv)
  obtain ⟨δ, hδΔ, hδD⟩ :=
    (@PNMatrix.setSetRel_iff L Y (MultiStructure.restrict L Y) instY P
      (@PNMatrix.restrict L A _ _ M Y instY)).mp (h Y hY)
      vY hvY (fun γ hγ ↦ (@PNMatrix.mem_designated_restrict L A _ _ M Y instY (vY γ)).mpr
        ((@PNMatrix.mem_designated_restrict L A _ _ M X instX (v γ)).mp (hΓ γ hγ)))
  exact ⟨δ, hδΔ, (@PNMatrix.mem_designated_restrict L A _ _ M X instX (v δ)).mpr
    ((@PNMatrix.mem_designated_restrict L A _ _ M Y instY (vY δ)).mp hδD)⟩

/-- **Caleiro–Marcelino Maximal Total-Component Characterization ($\textsc{Set-Fmla}$)**:
$\textsc{Set-Fmla}$ consequence in `M` coincides with consequence across all maximal total
components of `M`. -/
theorem PNMatrix.setFmlaRel_eq_maximalTotalComponents (M : PNMatrix L A) (P : Type*)
    (Γ : Set (L.Term P)) (φ : L.Term P) :
    M.setFmlaRel P Γ φ ↔
      ∀ (X : Set A) (hX : M.IsMaximalTotalComponent X),
        @PNMatrix.setFmlaRel L X (MultiStructure.restrict L X)
          ((M.isMaximalTotalComponent_iff X).mp hX).1.nonempty
          (@PNMatrix.restrict L A _ _ M X
            ((M.isMaximalTotalComponent_iff X).mp hX).1.nonempty)
          P Γ φ := by
  have _ : Nonempty (L.Term P) := ⟨φ⟩
  rw [← M.setSetCompanion_setSetRel, setSetCompanion_iff,
    PNMatrix.setSetRel_eq_maximalTotalComponents]
  refine forall₂_congr fun X hX ↦ ?_
  let instX : Nonempty X := ((M.isMaximalTotalComponent_iff X).mp hX).1.nonempty
  rw [← @PNMatrix.setSetCompanion_setSetRel L X (MultiStructure.restrict L X) instX,
    setSetCompanion_iff]

end TotalComponents

/-! ### 3. Automorphism Non-Monadicity Criteria for PNMatrices -/

section AutNonMonadicity

variable {L : Language.{u, v}} {A : Type w} [MultiStructure L A] [Nonempty A]

/-- If `e : PNMatrix.Equiv M M` is an automorphism of `M` mapping `x` to `y` (`e x = y`), and
`x` is realized at `Term.var ()` by some valuation `v : L.Term Unit → A`, then no unary formula
`θ : L.Term Unit` separates `x` and `y` in `M`. -/
theorem PNMatrix.not_isSeparator_of_aut (M : PNMatrix L A) (e : PNMatrix.Equiv M M)
    {x y : A} (hxy : e x = y)
    (hv : ∃ v : L.Term Unit → A, MultiStructure.IsValuation v ∧ v (Term.var ()) = x)
    (θ : L.Term Unit) :
    ¬ M.IsSeparator θ x y := by
  obtain ⟨v, hv_val, hv_var⟩ := hv
  have hev_val : MultiStructure.IsValuation (e ∘ v) := (e.isValuation_comp_iff v).mpr hv_val
  have hev_var : (e ∘ v) (Term.var ()) = y := by simp only [Function.comp_apply, hv_var, hxy]
  have hmem_x : v θ ∈ M.evalUnary θ x :=
    (M.mem_evalUnary_iff θ x (v θ)).mpr ⟨v, hv_val, hv_var, rfl⟩
  have hmem_y : (e ∘ v) θ ∈ M.evalUnary θ y :=
    (M.mem_evalUnary_iff θ y ((e ∘ v) θ)).mpr ⟨e ∘ v, hev_val, hev_var, rfl⟩
  have hdes : v θ ∈ M.designated ↔ (e ∘ v) θ ∈ M.designated := e.mem_designated_iff (v θ)
  rw [M.isSeparator_iff]
  rintro (⟨hxD, hyC⟩ | ⟨hxC, hyD⟩)
  · exact hyC hmem_y (hdes.mp (hxD hmem_x))
  · exact hxC hmem_x (hdes.mpr (hyD hmem_y))

/-- If `e : PNMatrix.Equiv M M` swaps or maps `x` to a distinct element `y ≠ x` (`e x = y`) and
`x` is realized at `Term.var ()` by some valuation `v : L.Term Unit → A`, then `M` is not
monadic. -/
theorem PNMatrix.not_isMonadic_of_aut (M : PNMatrix L A) (e : PNMatrix.Equiv M M)
    {x y : A} (hne : x ≠ y) (hxy : e x = y)
    (hv : ∃ v : L.Term Unit → A, MultiStructure.IsValuation v ∧ v (Term.var ()) = x) :
    ¬ M.IsMonadic := by
  rw [M.isMonadic_iff]
  intro hmon
  obtain ⟨θ, hsep⟩ := hmon x y hne
  exact M.not_isSeparator_of_aut e hxy hv θ hsep

/-- Convenient specialization: if `e : PNMatrix.Equiv M M` satisfies `e x = y` with `x ≠ y` and
`x` belongs to some total component `X` of `M`, then `M` is not monadic. -/
theorem PNMatrix.not_isMonadic_of_totalComponent_aut (M : PNMatrix L A) (e : PNMatrix.Equiv M M)
    {X : Set A} (hX : M.IsTotalComponent X) {x y : A} (hxX : x ∈ X) (hne : x ≠ y)
    (hxy : e x = y) :
    ¬ M.IsMonadic := by
  let _ : Nonempty X := ⟨⟨x, hxX⟩⟩
  have htot : @MultiStructure.IsTotal L X (MultiStructure.restrict L X) :=
    ((M.isTotalComponent_iff_isTotal X).mp hX).2
  obtain ⟨vX, hvX, hvX_var⟩ :=
    @MultiStructure.exists_isValuation_extending_var L X Unit (MultiStructure.restrict L X) htot
      (fun _ : Unit ↦ ⟨x, hxX⟩)
  have hvA : MultiStructure.IsValuation (fun t : L.Term Unit ↦ (vX t).1) :=
    (PNMatrix.isValuation_restrict_iff X vX).mp hvX
  have hvA_var : (vX (Term.var ())).1 = x := congrArg Subtype.val (hvX_var ())
  exact M.not_isMonadic_of_aut e hne hxy ⟨fun t ↦ (vX t).1, hvA, hvA_var⟩

end AutNonMonadicity

end MatrixLogic
