module

public import PaperLib.ModelTheory.Classification.DistalTheory

import PaperLib.ModelTheory.NIP.DistalCutting
import PaperLib.ModelTheory.NIP.DistalCellDecomp
import PaperLib.ModelTheory.LinearOrder.DenseOrder
import Mathlib.Tactic.FinCases

/-!
# Distal Regularity, Strong Erdős–Hajnal Theorem, and Definable Group Products

This module proves the Chernikov–Starchenko distal strong Erdős–Hajnal theorem
(`FirstOrder.Language.chernikov_starchenko_strong_erdos_hajnal`) for finitary `n`-partite
parameter-definable relations in distal structures unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), derives corollaries for restricted vertex sets,
arbitrary finite coordinate index types, multiplication and 6-ary triple-product relations in
definable groups, non-distality of `(ℕ, bit)`, and undefinability of bit arithmetic in `(ℚ, ≤)`,
and establishes direct base cases (`n ≤ 1`, finite structures, and binary definable relations in
dense linear orders without endpoints) together with sharpness counterexamples.

## Main declarations

- `FirstOrder.Language.chernikov_starchenko_base_arity_le_one`,
  `FirstOrder.Language.chernikov_starchenko_base_finite_structure`,
  `FirstOrder.Language.chernikov_starchenko_base_dlo_binary`:
  direct strong Erdős–Hajnal theorems under standard Lean axioms for arity `n ≤ 1`, finite ambient
  structures, and binary parameter-definable relations in models of `Language.order.dlo`.
- `FirstOrder.Language.not_chernikov_starchenko_without_isDistal`,
  `FirstOrder.Language.not_chernikov_starchenko_without_definable`:
  sharpness counterexamples under standard Lean axioms showing that neither distality of
  `L.completeTheory M` nor definability of `R` can be omitted.
- `FirstOrder.Language.chernikov_starchenko_strong_erdos_hajnal`:
  the Chernikov–Starchenko distal strong Erdős–Hajnal theorem, proved unconditionally under
  standard Lean axioms from `PaperLib.FirstOrder.Language.Theory.IsDistal.admitsWeakDistalDecompIn`
  and `PaperLib.FirstOrder.Language.hasStrongErdosHajnal_of_forall_admitsWeakDistalDecompIn`.
- `FirstOrder.Language.chernikov_starchenko_strong_erdos_hajnal_of_definable`,
  `FirstOrder.Language.chernikov_starchenko_strong_erdos_hajnal_subsets`,
  `FirstOrder.Language.chernikov_starchenko_strong_erdos_hajnal_subtype`,
  `FirstOrder.Language.chernikov_starchenko_strong_erdos_hajnal_finite_index`:
  corollaries for `A`-definable relations, injective coordinate restrictions, subtype boxes, and
  arbitrary finite coordinate index types.
- `FirstOrder.Language.IsDefinableGroup.hasStrongErdosHajnal_mulEq`,
  `FirstOrder.Language.IsDefinableGroup.hasStrongErdosHajnal_tripleProdEq`,
  `FirstOrder.Language.not_isDistal_completeTheory_natBitStructure`,
  `FirstOrder.Language.not_definable_natBitRel_rat_order`:
  corollaries for definable groups in distal structures, non-distality of the bit structure on `ℕ`,
  and undefinability of the bit relation in `(ℚ, ≤)`.
-/

public section

universe u v w

namespace FirstOrder.Language

/-! ### 1. Unconditional Base Cases and Sharpness Counterexamples (Standard Lean Axioms) -/

section BaseCasesAndSharpness

/-- Unconditional arity-`≤ 1` base case under standard Lean axioms: for `n ≤ 1`, every `n`-partite
relation `R : Set (∀ i : Fin n, α i → M)` satisfies `Set.HasStrongErdosHajnal`. -/
theorem chernikov_starchenko_base_arity_le_one {M : Type w}
    {n : ℕ} (hn : n ≤ 1) {α : Fin n → Type*} (R : Set (∀ i : Fin n, α i → M)) :
    Set.HasStrongErdosHajnal R := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact Set.hasStrongErdosHajnal_of_isEmpty R
  · exact Set.hasStrongErdosHajnal_of_unique R

/-- Unconditional finite-domain base case under standard Lean axioms: over any finite type `M`,
every finitary `n`-partite relation `R : Set (∀ i : Fin n, α i → M)` satisfies
`Set.HasStrongErdosHajnal`. -/
theorem chernikov_starchenko_base_finite_structure {M : Type w}
    [Finite M] {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (R : Set (∀ i : Fin n, α i → M)) :
    Set.HasStrongErdosHajnal R :=
  Set.hasStrongErdosHajnal_of_finite R

/-- Unconditional binary dense-linear-order base case under standard Lean axioms: in any nonempty
model `M` of `Language.order.dlo` (such as `(ℚ, ≤)` or `(ℝ, ≤)`), every finitary binary relation
`R : Set (∀ i : Fin 2, α i → M)` definable with parameters in `M` satisfies
`Set.HasStrongErdosHajnal`. -/
theorem chernikov_starchenko_base_dlo_binary {M : Type w} [Language.order.Structure M]
    [Nonempty M] [M ⊨ Language.order.dlo] {α : Fin 2 → Type*} [∀ i, Finite (α i)]
    {R : Set (∀ i : Fin 2, α i → M)}
    (hR : (Set.univ : Set M).Definable Language.order
      {v : (Σ i : Fin 2, α i) → M | (fun i a ↦ v ⟨i, a⟩) ∈ R}) :
    Set.HasStrongErdosHajnal R := by
  classical
  obtain ⟨A₀, _, hA₀⟩ := Set.definable_iff_finitely_definable.mp hR
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hA₀
  have : Finite (α 0) := inferInstance
  have : Finite (α 1) := inferInstance
  cases nonempty_fintype ((A₀ : Set M) ⊕ α 0)
  cases nonempty_fintype (α 1)
  let p : ℕ := Fintype.card ((A₀ : Set M) ⊕ α 0)
  let q : ℕ := Fintype.card (α 1)
  let e₀ : (A₀ : Set M) ⊕ α 0 ≃ Fin p := Fintype.equivFin _
  let e₁ : α 1 ≃ Fin q := Fintype.equivFin _
  let relab : (A₀ : Set M) ⊕ (Σ i : Fin 2, α i) → Fin p ⊕ Fin q := fun s ↦
    match s with
    | Sum.inl c => Sum.inl (e₀ (Sum.inl c))
    | Sum.inr ⟨0, a₀⟩ => Sum.inl (e₀ (Sum.inr a₀))
    | Sum.inr ⟨1, a₁⟩ => Sum.inr (e₁ a₁)
  let φ : Language.order.Formula (Fin p ⊕ Fin q) := ψ.relabel relab
  let instLO : LinearOrder M := Language.order.linearOrderOfModels M
  have instOrd : @Language.OrderedStructure Language.order M _ instLO.toLE _ :=
    ⟨fun x ↦ by
      change Language.Structure.RelMap leSymb x ↔ Language.Structure.RelMap leSymb ![x 0, x 1]
      have hx : x = ![x 0, x 1] := by
        ext i
        fin_cases i <;> rfl
      conv_lhs => rw [hx]⟩
  let φ_qf : Language.order.Formula (Fin p ⊕ Fin q) := dlo.effectiveQE.elimFormula φ
  have hqf : φ_qf.IsQF := dlo.effectiveQE.isQF_elimFormula dlo.isSound_effectiveQE φ
  have hcell_qf : φ_qf.AdmitsWeakDistalDecompIn M :=
    @Formula.admitsWeakDistalDecompIn_of_isQF_order _ _ M instLO _ instOrd φ_qf hqf
  have hequiv : φ ⇔[Language.order.dlo] φ_qf :=
    dlo.effectiveQE.iff_elimFormula dlo.isSound_effectiveQE φ
  have hcell_φ : φ.AdmitsWeakDistalDecompIn M :=
    hcell_qf.congr fun a b ↦
      (hequiv.realize_bd_iff (M := M) (v := Sum.elim a b) (xs := default)).symm
  have hEH_φ := hcell_φ.hasStrongErdosHajnal
  let f : ∀ i : Fin 2, (α i → M) → Fin.cases (Fin p → M) (fun _ ↦ Fin q → M) i :=
    Fin.cases (fun x₀ ↦ Sum.elim (Subtype.val : A₀ → M) x₀ ∘ e₀.symm)
      (fun k ↦ Fin.cases (fun x₁ ↦ x₁ ∘ e₁.symm) (fun z : Fin 0 ↦ z.elim0) k)
  have hf0 : f 0 = fun x₀ ↦ Sum.elim (Subtype.val : A₀ → M) x₀ ∘ e₀.symm := rfl
  have hf1 : f 1 = fun x₁ ↦ x₁ ∘ e₁.symm := rfl
  have hf : ∀ i : Fin 2, Function.Injective (f i) := by
    intro i
    fin_cases i
    · change Function.Injective (f 0)
      rw [hf0]
      intro x₀ x₀' hx
      funext a₀
      have hval := congrFun hx (e₀ (Sum.inr a₀))
      simpa using hval
    · change Function.Injective (f 1)
      rw [hf1]
      intro x₁ x₁' hx
      funext a₁
      have hval := congrFun hx (e₁ a₁)
      simpa using hval
  have hpull := hEH_φ.preimage_pi f hf
  have heq : ((fun (x : ∀ i : Fin 2, α i → M) i ↦ f i (x i)) ⁻¹'
      {w : ∀ i : Fin 2, Fin.cases (Fin p → M) (fun _ ↦ Fin q → M) i |
        φ.Realize (Sum.elim (w 0) (w 1))}) = R := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, Formula.realize_relabel]
    have hcomp : (Sum.elim (f 0 (x 0)) (f 1 (x 1)) ∘ relab) =
        Sum.elim (Subtype.val : A₀ → M) (fun s : Σ i : Fin 2, α i ↦ x s.1 s.2) := by
      rw [hf0, hf1]
      funext s
      rcases s with c | ⟨i, a⟩
      · simp [relab]
      · fin_cases i <;> simp [relab]
    rw [hcomp]
    have hmem := Set.ext_iff.mp hψ (fun s : Σ i : Fin 2, α i ↦ x s.1 s.2)
    simp only [Set.mem_ofPred_eq] at hmem
    exact hmem.symm
  rwa [heq] at hpull

/-- Sharpness of the distality hypothesis `hdist` under standard Lean axioms: in `(ℕ, bit)`
(`bitLanguage`, `natBitStructure`), the binary bit-extraction relation is quantifier-free
`∅`-definable (hence `Set.univ`-definable), yet fails `Set.HasStrongErdosHajnal`. -/
theorem not_chernikov_starchenko_without_isDistal :
    let _ : bitLanguage.Structure ℕ := natBitStructure
    let R : Set (∀ _ : Fin 2, Unit → ℕ) := {p | (p 1 () / 2 ^ p 0 ()) % 2 = 1}
    (Set.univ : Set ℕ).Definable bitLanguage
      {v : (Σ _ : Fin 2, Unit) → ℕ | (fun i a ↦ v ⟨i, a⟩) ∈ R} ∧
      ¬ Set.HasStrongErdosHajnal R := by
  dsimp only
  let _ : bitLanguage.Structure ℕ := natBitStructure
  let R : Set (∀ _ : Fin 2, Unit → ℕ) := {p | (p 1 () / 2 ^ p 0 ()) % 2 = 1}
  constructor
  · let g : Unit ⊕ Unit → (Σ _ : Fin 2, Unit) :=
      Sum.elim (fun () ↦ ⟨0, ()⟩) (fun () ↦ ⟨1, ()⟩)
    have h0 : (∅ : Set ℕ).Definable bitLanguage
        {v : (Σ _ : Fin 2, Unit) → ℕ | (fun i a ↦ v ⟨i, a⟩) ∈ R} := by
      rw [Set.empty_definable_iff]
      refine ⟨bitFormula.relabel g, ?_⟩
      ext v
      simp [R, g, Formula.realize_relabel, realize_bitFormula_nat]
    exact h0.mono (Set.empty_subset _)
  · intro hEH
    let f : ∀ _ : Fin 2, ℕ → (Unit → ℕ) := fun _ n _ ↦ n
    have hf : ∀ i : Fin 2, Function.Injective (f i) :=
      fun _ a b hab ↦ congrFun hab ()
    exact Set.not_hasStrongErdosHajnal_natBitRel (hEH.preimage_pi f hf)

/-- Sharpness of the definability hypothesis `hR` under standard Lean axioms: on `(ℚ, ≤)` (whose
complete theory in `Language.order` is distal), the pushforward of the binary bit relation along
`Nat.cast : ℕ → ℚ` fails `Set.HasStrongErdosHajnal`. -/
theorem not_chernikov_starchenko_without_definable :
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    let R : Set (∀ _ : Fin 2, Unit → ℚ) :=
      {p | ∃ x y : ℕ, p 0 () = (x : ℚ) ∧ p 1 () = (y : ℚ) ∧ (y / 2 ^ x) % 2 = 1}
    (Language.order.completeTheory ℚ).IsDistal ∧ ¬ Set.HasStrongErdosHajnal R := by
  dsimp only
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  let R : Set (∀ _ : Fin 2, Unit → ℚ) :=
    {p | ∃ x y : ℕ, p 0 () = (x : ℚ) ∧ p 1 () = (y : ℚ) ∧ (y / 2 ^ x) % 2 = 1}
  refine ⟨isDistal_completeTheory_rat_order, fun hEH ↦ ?_⟩
  let f : ∀ _ : Fin 2, ℕ → (Unit → ℚ) := fun _ n _ ↦ (n : ℚ)
  have hf : ∀ i : Fin 2, Function.Injective (f i) := by
    intro _ a b hab
    exact Nat.cast_injective (congrFun hab ())
  have hpull := hEH.preimage_pi f hf
  have heq : ((fun (p : Fin 2 → ℕ) i ↦ f i (p i)) ⁻¹' R) =
      {p : Fin 2 → ℕ | (p 1 / 2 ^ p 0) % 2 = 1} := by
    ext p
    simp [R, f]
  rw [heq] at hpull
  exact Set.not_hasStrongErdosHajnal_natBitRel hpull

end BaseCasesAndSharpness

/-! ### 2. Chernikov–Starchenko Distal Strong Erdős–Hajnal Theorem and Corollaries -/

section ChernikovStarchenkoTheorem

/-- **Chernikov–Starchenko Distal Strong Erdős–Hajnal Theorem** (Chernikov and Starchenko,
*J. Eur. Math. Soc.* **20**(10) (2018), 2437–2466): in any nonempty structure `M` whose complete
first-order theory is distal, every finitary `n`-partite relation definable with parameters in `M`
satisfies the strong Erdős–Hajnal property. Proved unconditionally under standard Lean axioms. -/
theorem chernikov_starchenko_strong_erdos_hajnal
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    {R : Set (∀ i : Fin n, α i → M)}
    (hR : (Set.univ : Set M).Definable L
      {v : (Σ i : Fin n, α i) → M | (fun i a ↦ v ⟨i, a⟩) ∈ R}) :
    Set.HasStrongErdosHajnal R :=
  PaperLib.FirstOrder.Language.hasStrongErdosHajnal_of_forall_admitsWeakDistalDecompIn
    (fun _ _ φ ↦ PaperLib.FirstOrder.Language.Theory.IsDistal.admitsWeakDistalDecompIn hdist φ) hR

/-- Parameter-set specialization of `chernikov_starchenko_strong_erdos_hajnal` for relations
`A`-definable over any subset `A : Set M`. -/
theorem chernikov_starchenko_strong_erdos_hajnal_of_definable
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {A : Set M} {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    {R : Set (∀ i : Fin n, α i → M)}
    (hR : A.Definable L {v : (Σ i : Fin n, α i) → M | (fun i a ↦ v ⟨i, a⟩) ∈ R}) :
    Set.HasStrongErdosHajnal R :=
  chernikov_starchenko_strong_erdos_hajnal hdist (hR.mono (Set.subset_univ A))

/-- Restriction of a parameter-definable `n`-partite relation in a distal structure `M` along
arbitrary coordinatewise injections `f : ∀ i, X i → (α i → M)` satisfies
`Set.HasStrongErdosHajnal`. -/
theorem chernikov_starchenko_strong_erdos_hajnal_subsets
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    {X : Fin n → Type*} (f : ∀ i, X i → (α i → M)) (hf : ∀ i, Function.Injective (f i))
    {R : Set (∀ i : Fin n, α i → M)}
    (hR : (Set.univ : Set M).Definable L
      {v : (Σ i : Fin n, α i) → M | (fun i a ↦ v ⟨i, a⟩) ∈ R}) :
    Set.HasStrongErdosHajnal ((fun x i ↦ f i (x i)) ⁻¹' R) :=
  (chernikov_starchenko_strong_erdos_hajnal hdist hR).preimage_pi f hf

/-- Subtype-box specialization of `chernikov_starchenko_strong_erdos_hajnal_subsets` for arbitrary
subsets `S : ∀ i : Fin n, Set (α i → M)`. -/
theorem chernikov_starchenko_strong_erdos_hajnal_subtype
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (S : ∀ i : Fin n, Set (α i → M))
    {R : Set (∀ i : Fin n, α i → M)}
    (hR : (Set.univ : Set M).Definable L
      {v : (Σ i : Fin n, α i) → M | (fun i a ↦ v ⟨i, a⟩) ∈ R}) :
    Set.HasStrongErdosHajnal {x : ∀ i : Fin n, S i | (fun i ↦ (x i : α i → M)) ∈ R} :=
  chernikov_starchenko_strong_erdos_hajnal_subsets hdist (fun _ ↦ Subtype.val)
    (fun _ ↦ Subtype.val_injective) hR

private lemma eqRec_fun_apply {ι : Type*} {α : ι → Type*} {M : Type w} {i₁ i₂ : ι}
    (h : i₁ = i₂) (z : α i₁ → M) (a : α i₂) :
    (h ▸ z : α i₂ → M) a = z (h.symm ▸ a) := by
  subst h
  rfl

/-- Generalization of `chernikov_starchenko_strong_erdos_hajnal` from `Fin n` to an arbitrary
finite coordinate index type `ι`. -/
theorem chernikov_starchenko_strong_erdos_hajnal_finite_index
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {ι : Type*} [Finite ι] {α : ι → Type*} [∀ i, Finite (α i)]
    {R : Set (∀ i : ι, α i → M)}
    (hR : (Set.univ : Set M).Definable L
      {v : (Σ i : ι, α i) → M | (fun i a ↦ v ⟨i, a⟩) ∈ R}) :
    Set.HasStrongErdosHajnal R := by
  classical
  cases nonempty_fintype ι
  let n : ℕ := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let E : (∀ j : Fin n, α (e.symm j) → M) ≃ (∀ i : ι, α i → M) :=
    Equiv.piCongrLeft (fun i : ι ↦ α i → M) e.symm
  let R' : Set (∀ j : Fin n, α (e.symm j) → M) := E ⁻¹' R
  let g : (Σ i : ι, α i) → (Σ j : Fin n, α (e.symm j)) :=
    fun p ↦ ⟨e p.1, (e.symm_apply_apply p.1).symm ▸ p.2⟩
  have hR' : (Set.univ : Set M).Definable L
      {v : (Σ j : Fin n, α (e.symm j)) → M | (fun j a ↦ v ⟨j, a⟩) ∈ R'} := by
    have hpre := hR.preimage_comp g
    refine Eq.mp ?_ hpre
    congr 1
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, R', Function.comp_def]
    have harg : (fun (i : ι) (a : α i) ↦ v (g ⟨i, a⟩)) = E (fun j a ↦ v ⟨j, a⟩) := by
      funext i a
      simp only [E, g, Equiv.piCongrLeft_apply]
      exact (eqRec_fun_apply (e.symm_apply_apply i) (fun b ↦ v ⟨e i, b⟩) a).symm
    rw [harg]
  have hEH' : Set.HasStrongErdosHajnal R' :=
    chernikov_starchenko_strong_erdos_hajnal hdist hR'
  have hpull := Set.HasStrongErdosHajnal.reindex (Y := fun i : ι ↦ α i → M) e hEH'
  have heq : ((fun (y : ∀ i : ι, α i → M) j ↦ y (e.symm j)) ⁻¹' R') = R := by
    ext y
    simp only [Set.mem_preimage, R']
    change E (E.symm y) ∈ R ↔ y ∈ R
    rw [E.apply_symm_apply]
  rwa [heq] at hpull

/-- In any group `G` definable in a nonempty structure `M` whose complete theory is distal, the
ternary multiplication graph `{(x₀, x₁, x₂) ∈ G³ | x₀ * x₁ = x₂}` satisfies
`Set.HasStrongErdosHajnal`. -/
theorem IsDefinableGroup.hasStrongErdosHajnal_mulEq
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {G : Type*} [Group G] (hG : L.IsDefinableGroup M G) :
    Set.HasStrongErdosHajnal {x : Fin 3 → G | x 0 * x 1 = x 2} := by
  rw [isDefinableGroup_iff] at hG
  rcases hG with ⟨d, emb, hemb, hΓ⟩
  let R₃ : Set (∀ _ : Fin 3, Fin d → M) :=
    {u | ∃ x y : G, u 0 = emb x ∧ u 1 = emb y ∧ u 2 = emb (x * y)}
  have hDef₃ : (Set.univ : Set M).Definable L
      {v : (Σ _ : Fin 3, Fin d) → M | (fun i j ↦ v ⟨i, j⟩) ∈ R₃} := by
    have hpre := hΓ.preimage_comp (fun p : Fin 3 × Fin d ↦ (⟨p.1, p.2⟩ : Σ _ : Fin 3, Fin d))
    simpa [R₃] using hpre
  have hEH₃ := chernikov_starchenko_strong_erdos_hajnal hdist hDef₃
  have hpull := hEH₃.preimage_pi (fun _ : Fin 3 ↦ emb) (fun _ ↦ hemb)
  have heq : ((fun (x : Fin 3 → G) (i : Fin 3) ↦ emb (x i)) ⁻¹' R₃) =
      {x : Fin 3 → G | x 0 * x 1 = x 2} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, R₃]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      rw [hemb ha, hemb hb, ← hemb hab]
    · intro hmul
      exact ⟨x 0, x 1, rfl, rfl, congrArg emb hmul.symm⟩
  rwa [heq] at hpull

/-- In any group `G` definable in a nonempty structure `M` whose complete theory is distal, the
6-ary triple-product equality relation `{x : Fin 6 → G | x 0 * x 1 * x 2 = x 3 * x 4 * x 5}`
satisfies `Set.HasStrongErdosHajnal`. -/
theorem IsDefinableGroup.hasStrongErdosHajnal_tripleProdEq
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {G : Type*} [Group G] (hG : L.IsDefinableGroup M G) :
    Set.HasStrongErdosHajnal {x : Fin 6 → G | x 0 * x 1 * x 2 = x 3 * x 4 * x 5} := by
  obtain ⟨d, emb, hemb, hDef₆⟩ := definable_tripleProdEq_of_isDefinableGroup hG
  let R₆ : Set (∀ _ : Fin 6, Fin d → M) :=
    {u | ∃ x : Fin 6 → G, (∀ i : Fin 6, u i = emb (x i)) ∧
      x 0 * x 1 * x 2 = x 3 * x 4 * x 5}
  have hEH₆ : Set.HasStrongErdosHajnal R₆ :=
    chernikov_starchenko_strong_erdos_hajnal hdist hDef₆
  have hpull := hEH₆.preimage_pi (fun _ : Fin 6 ↦ emb) (fun _ ↦ hemb)
  have heq : ((fun (x : Fin 6 → G) (i : Fin 6) ↦ emb (x i)) ⁻¹' R₆) =
      {x : Fin 6 → G | x 0 * x 1 * x 2 = x 3 * x 4 * x 5} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, R₆]
    constructor
    · rintro ⟨x', hx', hprod⟩
      have hxx' : x = x' := funext fun i ↦ hemb (hx' i)
      rwa [hxx']
    · intro hprod
      exact ⟨x, fun _ ↦ rfl, hprod⟩
  rwa [heq] at hpull

/-- The complete theory of `(ℕ, bit)` (`bitLanguage`, `natBitStructure`) is not distal. -/
theorem not_isDistal_completeTheory_natBitStructure :
    let _ : bitLanguage.Structure ℕ := natBitStructure
    ¬ (bitLanguage.completeTheory ℕ).IsDistal := by
  dsimp only
  let _ : bitLanguage.Structure ℕ := natBitStructure
  intro hdist
  obtain ⟨hDef, hNotEH⟩ := not_chernikov_starchenko_without_isDistal
  exact hNotEH (chernikov_starchenko_strong_erdos_hajnal hdist hDef)

/-- The binary bit-extraction relation embedded into `ℚ` via `Nat.cast` is not definable (even
with arbitrary parameters from `ℚ`) in the ordered structure `(ℚ, ≤)`. -/
theorem not_definable_natBitRel_rat_order :
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    ¬ (Set.univ : Set ℚ).Definable Language.order
      {v : (Σ _ : Fin 2, Unit) → ℚ |
        ∃ x y : ℕ, v ⟨0, ()⟩ = (x : ℚ) ∧ v ⟨1, ()⟩ = (y : ℚ) ∧ (y / 2 ^ x) % 2 = 1} := by
  dsimp only
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  intro hDef
  obtain ⟨hdist, hNotEH⟩ := not_chernikov_starchenko_without_definable
  exact hNotEH (chernikov_starchenko_strong_erdos_hajnal hdist hDef)

end ChernikovStarchenkoTheorem

end FirstOrder.Language
