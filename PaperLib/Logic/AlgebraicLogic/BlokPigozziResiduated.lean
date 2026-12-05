module

public import PaperLib.Logic.AlgebraicLogic.Algebraizable
public import PaperLib.Logic.AlgebraicLogic.Reduction
public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Order.Lattice.ResiduatedSpectrum.Basic
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.PFilter

import Mathlib.Data.Fin.Basic

/-!
# Blok–Pigozzi Leibniz Isomorphism and Algebraizability of `IPC`, `FL`, and `K`

This module develops core structural theorems of Blok–Pigozzi abstract algebraic logic over
arbitrary signatures `L : Language.{u, v}` under standard Lean axioms:

1. **Deductive Filters, Relative Congruences & Leibniz Isomorphism**:
   `MatrixLogic.DeductiveFilter R M`, `MatrixLogic.VCongruence`,
   `MatrixLogic.IsAlgebraizableWith.leibnizCong_rel_iff` (for `FirstOrder.Language.leibnizCong`),
   `MatrixLogic.IsAlgebraizableWith.deductiveFilterOrderIso`,
   `MatrixLogic.isAlgebraizableWith_singleton_defEq`, and
   `MatrixLogic.IsAlgebraizableWith.of_models_imp`.
2. **Heyting–Residuated Filter Equivalence**: `HeytingAlgebra.filterOrderIsoNormalDeductiveFilter`.
3. **Canonical Algebraizable Logics**: `IsAlgebraizableWith` proofs and nontrivial witnesses for
   `IPC` (`heytingVariety`), `FL`, `FL_e`, `FL_{ew}`, `FL_{ec}` (`residuatedLatticeVariety`, plus
   `deductiveFilterOrderIso_residuatedLattice_compat`), and normal modal logic `K` (`modalVariety`).
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

/-! ### Deductive Filters, Leibniz Operator, and Blok–Pigozzi Isomorphism -/

namespace MatrixLogic

section DeductiveFilters

variable {L : Language.{u, v}} {P : Type*}

/-- A deductive filter (`R`-filter) on an `L`-algebra `M` with respect to a set-formula
consequence relation `R` is a subset closed under `R`-deductions along every valuation `P → M`. -/
structure DeductiveFilter (R : SetFmlaRelation L P) (M : Type*) [L.Structure M] where
  /-- Underlying set of designated elements in `M`. -/
  carrier : Set M
  /-- Closure under `R`-deductions along every valuation `v : P → M`. -/
  closed : ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, R Γ φ →
    ∀ v : P → M, (∀ γ ∈ Γ, γ.realize v ∈ carrier) → φ.realize v ∈ carrier

namespace DeductiveFilter

variable {R : SetFmlaRelation L P} {M : Type*} [L.Structure M]

/-- `SetLike` instance identifying a deductive filter with its carrier subset of `M`. -/
instance instSetLike : SetLike (DeductiveFilter R M) M where
  coe F := F.carrier; coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Two deductive filters are equal iff they contain the same elements of `M`. -/
@[ext] theorem ext {F G : DeductiveFilter R M} (h : ∀ a : M, a ∈ F ↔ a ∈ G) : F = G := SetLike.ext h

/-- Membership in `F.carrier` coincides with membership in `F`. -/
@[simp] theorem mem_carrier {F : DeductiveFilter R M} {a : M} : a ∈ F.carrier ↔ a ∈ F := by rfl

/-- Membership in `DeductiveFilter.mk s h` coincides with membership in `s`. -/
@[simp] theorem mem_mk {s : Set M} {h} {a : M} : a ∈ (⟨s, h⟩ : DeductiveFilter R M) ↔ a ∈ s := by
  rfl

/-- Closure of `F` under `R`-deductions. -/
theorem mem_of_entails (F : DeductiveFilter R M) {Γ : Set (L.Term P)} {φ : L.Term P}
    (hR : R Γ φ) (v : P → M) (hv : ∀ γ ∈ Γ, γ.realize v ∈ F) : φ.realize v ∈ F := F.closed hR v hv

/-- Partial order on `DeductiveFilter R M` given by inclusion of carrier subsets. -/
instance instPartialOrder : PartialOrder (DeductiveFilter R M) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

/-- Order comparison on `DeductiveFilter R M` is inclusion of underlying subsets. -/
theorem le_def {F G : DeductiveFilter R M} : F ≤ G ↔ (F : Set M) ⊆ (G : Set M) := by rfl

/-- Complete lattice structure on `DeductiveFilter R M` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (DeductiveFilter R M) where
  inf F G := ⟨(F : Set M) ∩ (G : Set M), fun _ _ hR v hv ↦
    ⟨F.closed hR v fun γ hγ ↦ (hv γ hγ).1, G.closed hR v fun γ hγ ↦ (hv γ hγ).2⟩⟩
  inf_le_left _ _ _ ha := ha.1; inf_le_right _ _ _ ha := ha.2
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  sInf 𝒮 := ⟨{a : M | ∀ F ∈ 𝒮, a ∈ F}, fun _ _ hR v hv F hF ↦ F.closed hR v fun γ hγ ↦ hv γ hγ F hF⟩
  isGLB_sInf _ := ⟨fun _ hF _ ha ↦ ha _ hF, fun _ hK _ ha _ hF ↦ hK hF ha⟩
  top := ⟨Set.univ, fun _ _ _ _ _ ↦ trivial⟩; le_top _ _ _ := trivial
  bot := ⟨{a : M | ∀ F : DeductiveFilter R M, a ∈ F}, fun _ _ hR v hv F ↦
    F.closed hR v fun γ hγ ↦ hv γ hγ F⟩
  bot_le F _ ha := ha F
  sup F G := ⟨{a : M | ∀ H : DeductiveFilter R M, (F : Set M) ⊆ H → (G : Set M) ⊆ H → a ∈ H},
    fun _ _ hR v hv H hFH hGH ↦ H.closed hR v fun γ hγ ↦ hv γ hγ H hFH hGH⟩
  le_sup_left _ _ _ ha _ hFH _ := hFH ha; le_sup_right _ _ _ ha _ _ hGH := hGH ha
  sup_le _ _ K hFK hGK _ ha := ha K hFK hGK
  sSup 𝒮 := ⟨{a : M | ∀ H : DeductiveFilter R M, (∀ F ∈ 𝒮, (F : Set M) ⊆ H) → a ∈ H},
    fun _ _ hR v hv H hH ↦ H.closed hR v fun γ hγ ↦ hv γ hγ H hH⟩
  isLUB_sSup _ := ⟨fun _ hF _ ha _ hH ↦ hH _ hF ha, fun K hK _ ha ↦ ha K hK⟩

/-- Membership characterization for binary infima of deductive filters. -/
@[simp, grind =] theorem mem_inf_iff {F G : DeductiveFilter R M} {a : M} :
    a ∈ F ⊓ G ↔ a ∈ F ∧ a ∈ G := by rfl

/-- Membership characterization for arbitrary infima of deductive filters. -/
@[simp, grind =] theorem mem_sInf_iff {𝒮 : Set (DeductiveFilter R M)} {a : M} :
    a ∈ sInf 𝒮 ↔ ∀ F ∈ 𝒮, a ∈ F := by rfl

/-- Underlying set of the top deductive filter `⊤` is `Set.univ`. -/
@[simp, grind =] theorem coe_top : ((⊤ : DeductiveFilter R M) : Set M) = Set.univ := by rfl

/-- Every element of `M` belongs to the top deductive filter `⊤`. -/
@[simp] theorem mem_top (a : M) : a ∈ (⊤ : DeductiveFilter R M) := trivial

/-- Membership characterization for the bottom deductive filter `⊥`. -/
@[simp, grind =] theorem mem_bot_iff {a : M} :
    a ∈ (⊥ : DeductiveFilter R M) ↔ ∀ F : DeductiveFilter R M, a ∈ F := by rfl
end DeductiveFilter
end DeductiveFilters

section LeibnizOperator

variable {L : Language.{u, v}}

/-- A relative `V`-congruence on an `L`-structure `M` is a congruence whose quotient models `V`. -/
@[expose] def VCongruence (V : L.Variety) (M : Type*) [L.Structure M] : Type _ :=
  {c : L.Congruence M // V.Models c.Quotient}

namespace VCongruence

variable {V : L.Variety} {M : Type*} [L.Structure M]

/-- Partial order on `VCongruence V M` induced by inclusion of underlying `L`-congruences. -/
instance instPartialOrder : PartialOrder (VCongruence V M) := Subtype.partialOrder _

/-- Order comparison on `VCongruence V M` is inclusion of underlying congruences. -/
theorem le_def {c d : VCongruence V M} : c ≤ d ↔ c.1 ≤ d.1 := by rfl

/-- Two `V`-congruences are equal iff their underlying `L`-congruences agree. -/
@[ext] theorem ext {c d : VCongruence V M} (h : ∀ a b : M, c.1 a b ↔ d.1 a b) : c = d :=
  Subtype.ext (Congruence.ext h)

/-- Every `L`-congruence on a `V`-model `M` is a `V`-congruence. -/
def ofModels (hM : V.Models M) (c : L.Congruence M) : VCongruence V M := ⟨c, hM.quotient c⟩

/-- Underlying congruence of `VCongruence.ofModels`. -/
@[simp, grind =] theorem ofModels_val (hM : V.Models M) (c : L.Congruence M) :
    (ofModels hM c).1 = c := by rfl

end VCongruence
end LeibnizOperator

section BlokPigozziIsomorphism

variable {L : Language.{u, v}} {V : L.Variety} {Δ : Finset (L.Term (Fin 2))}
  {E : Finset (L.Term Unit × L.Term Unit)} {P : Type (max u w)} {R : SetFmlaRelation L P}

private theorem term_relabel_from_finset {M : Type*} (p : L.Term (Unit ⊕ M)) :
    ∃ (S : Finset M) (pS : L.Term (Unit ⊕ ↥S)),
      pS.relabel (Sum.elim Sum.inl fun s : ↥S ↦ Sum.inr s.1) = p := by
  classical
  induction p with
  | var u =>
    rcases u with ⟨⟩ | m
    · exact ⟨∅, Term.var (Sum.inl ()), rfl⟩
    · exact ⟨{m}, Term.var (Sum.inr ⟨m, Finset.mem_singleton_self m⟩), rfl⟩
  | func f ts ih =>
    choose Ss qs hqs using ih
    let S : Finset M := Finset.univ.biUnion Ss
    let lift (i : Fin _) : Unit ⊕ ↥(Ss i) → Unit ⊕ ↥S :=
      Sum.elim Sum.inl fun s ↦ Sum.inr ⟨s.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, s.2⟩⟩
    refine ⟨S, Term.func f fun i ↦ (qs i).relabel (lift i), ?_⟩
    simp only [Term.relabel]; congr 1; funext i; rw [Term.relabel_relabel]
    have hcomp : (Sum.elim Sum.inl fun s : ↥S ↦ Sum.inr s.1) ∘ lift i =
        Sum.elim Sum.inl fun s : ↥(Ss i) ↦ Sum.inr s.1 := by ext u; cases u <;> rfl
    rw [hcomp, hqs i]

private theorem leibnizCong_step_of_equiv [Infinite P]
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R) {M : Type (max u w)}
    [L.Structure M] (F : DeductiveFilter R M) (p : L.Term (Unit ⊕ M)) {u v : M}
    (huv : ∀ δ ∈ Δ, δ.realize ![u, v] ∈ F) (hpu : p.realize (Sum.elim (fun _ ↦ u) id) ∈ F) :
    p.realize (Sum.elim (fun _ ↦ v) id) ∈ F := by
  classical
  obtain ⟨S, pS, hpS⟩ := term_relabel_from_finset p
  let emb : Unit ⊕ (Unit ⊕ ↥S) ↪ P := (Fintype.equivFin _).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding P))
  let embS : Unit ⊕ ↥S ↪ P := Function.Embedding.inr.trans emb
  let q : L.Term P := pS.relabel embS
  let x₀ : P := embS (Sum.inl ()); let p₁ : P := emb (Sum.inl ())
  have hp₁_ne : p₁ ≠ x₀ := fun h ↦ Sum.inl_ne_inr (emb.injective h)
  have hq_real : ∀ c : M, q.realize (fun z : P ↦
      if h : ∃ s : Unit ⊕ ↥S, embS s = z then Sum.elim (fun _ ↦ c) (fun s : ↥S ↦ s.1) h.choose
      else u) = p.realize (Sum.elim (fun _ ↦ c) id) := fun c ↦ by
    let valP : P → M := fun z ↦
      if h : ∃ s : Unit ⊕ ↥S, embS s = z then Sum.elim (fun _ ↦ c) (fun s : ↥S ↦ s.1) h.choose
      else u
    have hval_emb : valP ∘ embS = Sum.elim (fun _ ↦ c) (fun s : ↥S ↦ s.1) := by
      ext s; dsimp only [Function.comp_apply, valP]
      split_ifs with hex
      · exact congrArg (Sum.elim (fun _ ↦ c) (fun s : ↥S ↦ s.1)) (embS.injective hex.choose_spec)
      · exact absurd ⟨s, rfl⟩ hex
    calc q.realize valP = pS.realize (valP ∘ embS) := Term.realize_relabel
      _ = pS.realize (Sum.elim (fun _ ↦ c) (fun s : ↥S ↦ s.1)) := by rw [hval_emb]
      _ = (pS.relabel (Sum.elim Sum.inl fun s : ↥S ↦ Sum.inr s.1)).realize
            (Sum.elim (fun _ ↦ c) id) := by
          rw [Term.realize_relabel]; refine congrArg pS.realize (funext fun s ↦ ?_); cases s <;> rfl
      _ = p.realize (Sum.elim (fun _ ↦ c) id) := by rw [hpS]
  let σ : P → L.Term P := fun z ↦ if z = x₀ then Term.var p₁ else Term.var z
  have hVE : VarietyEntails.{u, v, max u w} V E
      (insert q {ψ | ∃ δ ∈ Δ, ψ = δ.applyBin (Term.var x₀) (Term.var p₁)}) (q.subst σ) := by
    intro N _ _ hN w hw
    have heq_w : w x₀ = w p₁ := (hAlg.eq_iff_satisfiesDefEqs N hN (w x₀) (w p₁)).mpr fun δ hδ ↦ by
      simpa only [Term.realize_applyBin, Term.realize_var] using
        hw _ (Set.mem_insert_of_mem q ⟨δ, hδ, rfl⟩)
    have hsub : (q.subst σ).realize w = q.realize w := by
      rw [Term.realize_subst]; refine congrArg q.realize (funext fun z ↦ ?_); dsimp only [σ]
      split_ifs with hz; · rw [hz, Term.realize_var, heq_w]
      · rfl
    rw [hsub]; exact hw q (Set.mem_insert _ _)
  let valM : P → M := fun z ↦ if z = p₁ then v else
    if h : ∃ s : Unit ⊕ ↥S, embS s = z then Sum.elim (fun _ ↦ u) (fun s : ↥S ↦ s.1) h.choose else u
  have hvalM_x₀ : valM x₀ = u := by
    dsimp only [valM]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hp₁_ne]
    split_ifs with hex; · rw [embS.injective hex.choose_spec]; rfl
    · exact absurd ⟨Sum.inl (), rfl⟩ hex
  have hvalM_p₁ : valM p₁ = v := by simp only [valM, ↓reduceIte]
  have hq_u : q.realize valM = p.realize (Sum.elim (fun _ ↦ u) id) := by
    refine (Term.realize_congr_vars fun z hz ↦ ?_).trans (hq_real u)
    rw [Term.vars_relabel] at hz; rcases hz with ⟨s, _, rfl⟩
    dsimp only [valM]; exact ite_eq_right_iff.mpr fun h ↦ absurd (emb.injective h) Sum.inr_ne_inl
  have hq_v : (q.subst σ).realize valM = p.realize (Sum.elim (fun _ ↦ v) id) := by
    rw [Term.realize_subst]; refine (Term.realize_congr_vars fun z hz ↦ ?_).trans (hq_real v)
    rw [Term.vars_relabel] at hz; rcases hz with ⟨⟨⟩ | s', _, rfl⟩
    · dsimp only [σ, x₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Term.realize_var,
      hvalM_p₁]
      split_ifs with hex; · rw [embS.injective hex.choose_spec]; rfl
      · exact absurd ⟨Sum.inl (), rfl⟩ hex
    · have hne₁ : embS (Sum.inr s') ≠ x₀ := fun h ↦ Sum.inr_ne_inl (embS.injective h)
      have hne₂ : embS (Sum.inr s') ≠ p₁ := fun h ↦ Sum.inr_ne_inl (emb.injective h)
      dsimp only [σ, valM]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne₁), Term.realize_var,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne₂)]
      split_ifs with hex; · rw [embS.injective hex.choose_spec]; rfl
      · exact absurd ⟨Sum.inr s', rfl⟩ hex
  have hres := F.mem_of_entails ((hAlg.iff_varietyEntails _ _).mpr hVE) valM (by
    rintro χ (rfl | ⟨δ, hδ, rfl⟩); · rwa [hq_u]
    · simpa only [Term.realize_applyBin, Term.realize_var, hvalM_x₀, hvalM_p₁] using huv δ hδ)
  rwa [hq_v] at hres

/-- In any algebraizable logic over `V`, the Leibniz congruence of a deductive filter `F` on an
`L`-structure `M` relates `a` and `b` iff `δ(a, b) ∈ F` for every equivalence formula `δ ∈ Δ`. -/
theorem IsAlgebraizableWith.leibnizCong_rel_iff [Infinite P]
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R) {M : Type (max u w)}
    [L.Structure M] (F : DeductiveFilter R M) (a b : M) :
    FirstOrder.Language.leibnizCong L M (F : Set M) a b ↔
      ∀ δ ∈ Δ, δ.realize ![a, b] ∈ F := by
  let p₀ : P := Infinite.natEmbedding P 0
  let p₁ : P := Infinite.natEmbedding P 1
  have hp_ne : p₀ ≠ p₁ := fun h ↦ Nat.zero_ne_one ((Infinite.natEmbedding P).injective h)
  constructor
  · intro hab δ hδ
    have hrefl : δ.realize ![b, b] ∈ F := by
      simpa only [Term.realize_applyBin, Term.realize_var] using
        F.mem_of_entails (hAlg.emp_applyBin_var_self hδ p₀) (fun _ ↦ b) (fun _ ↦ False.elim)
    have hcons_ab : Fin.cons a (fun _ : Fin 1 ↦ b) = ![a, b] := by ext i; fin_cases i <;> rfl
    have hcons_bb : Fin.cons b (fun _ : Fin 1 ↦ b) = ![b, b] := by ext i; fin_cases i <;> rfl
    have h := (hab 1 δ (fun _ ↦ b)).mpr (by rw [hcons_bb]; exact hrefl)
    rwa [hcons_ab] at h
  · intro hΔ n t q
    let p : L.Term (Unit ⊕ M) := t.relabel (Fin.cases (Sum.inl ()) (fun i ↦ Sum.inr (q i)))
    have hp_real : ∀ c : M, p.realize (Sum.elim (fun _ ↦ c) id) = t.realize (Fin.cons c q) :=
      fun c ↦ by
        rw [Term.realize_relabel]
        refine congrArg t.realize (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
    rw [← hp_real a, ← hp_real b]
    refine ⟨leibnizCong_step_of_equiv hAlg F p hΔ,
      leibnizCong_step_of_equiv hAlg F p fun δ hδ ↦ ?_⟩
    classical
    have hVE_symm : VarietyEntails.{u, v, max u w} V E
        {ψ | ∃ ξ ∈ Δ, ψ = ξ.applyBin (Term.var p₀) (Term.var p₁)}
        (δ.applyBin (Term.var p₁) (Term.var p₀)) := by
      intro N _ _ hN w hw
      have heq_w : w p₀ = w p₁ :=
        (hAlg.eq_iff_satisfiesDefEqs N hN (w p₀) (w p₁)).mpr fun ξ hξ ↦ by
          simpa only [Term.realize_applyBin, Term.realize_var] using hw _ ⟨ξ, hξ, rfl⟩
      simp only [Term.realize_applyBin, Term.realize_var, heq_w]
      exact (hAlg.eq_iff_satisfiesDefEqs N hN (w p₁) (w p₁)).mp rfl δ hδ
    let val_ab : P → M := fun z ↦ if z = p₀ then a else b
    have hp₀_ab : val_ab p₀ = a := by simp only [val_ab, ↓reduceIte]
    have hp₁_ab : val_ab p₁ = b := ite_eq_right_iff.mpr fun h ↦ absurd h.symm hp_ne
    have hres := F.mem_of_entails ((hAlg.iff_varietyEntails _ _).mpr hVE_symm) val_ab (by
      rintro _ ⟨ξ, hξ, rfl⟩
      simpa only [Term.realize_applyBin, Term.realize_var, hp₀_ab, hp₁_ab] using hΔ ξ hξ)
    simpa only [Term.realize_applyBin, Term.realize_var, hp₁_ab, hp₀_ab] using hres

/-- Deductive filter `{a : M | SatisfiesDefEqs E (c.1.quotMk a)}` associated to `c`. -/
def IsAlgebraizableWith.toDeductiveFilter
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R) {M : Type (max u w)}
    [L.Structure M] [Nonempty M] (c : VCongruence V M) : DeductiveFilter R M where
  carrier := {a : M | SatisfiesDefEqs E (c.1.quotMk a)}
  closed {Γ φ} hR v hv := by
    have hne : Nonempty c.1.Quotient := ⟨c.1.quotMk (Classical.arbitrary M)⟩
    have hres := ((hAlg.iff_varietyEntails Γ φ).mp hR) c.1.Quotient c.2 (c.1.quotMk ∘ v)
      fun γ hγ ↦ by rw [HomClass.realize_term c.1.quotMk]; exact hv γ hγ
    rwa [HomClass.realize_term c.1.quotMk] at hres

/-- Membership characterization for `IsAlgebraizableWith.toDeductiveFilter`. -/
@[simp, grind =] theorem IsAlgebraizableWith.mem_toDeductiveFilter_iff
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R) {M : Type (max u w)}
    [L.Structure M] [Nonempty M] (c : VCongruence V M) (a : M) :
    a ∈ hAlg.toDeductiveFilter c ↔ SatisfiesDefEqs E (c.1.quotMk a) := by rfl

/-- **Blok–Pigozzi Isomorphism Theorem**: for any algebraizable logic `IsAlgebraizableWith V Δ E R`
over an infinite variable set `P` and any nonempty `V`-model `M`, the Leibniz operator
`F ↦ FirstOrder.Language.leibnizCong L M F` and defining-equation filter map form an order
isomorphism `DeductiveFilter R M ≃o VCongruence V M`. -/
def IsAlgebraizableWith.deductiveFilterOrderIso [Infinite P]
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R) {M : Type (max u w)}
    [L.Structure M] [Nonempty M] (hM : V.Models M) :
    DeductiveFilter R M ≃o VCongruence V M where
  toFun F := VCongruence.ofModels hM (FirstOrder.Language.leibnizCong L M (F : Set M))
  invFun c := hAlg.toDeductiveFilter c
  left_inv F := by
    refine DeductiveFilter.ext fun a ↦ ?_
    rw [hAlg.mem_toDeductiveFilter_iff, satisfiesDefEqs_iff]
    let p₀ : P := Classical.arbitrary P
    let c := FirstOrder.Language.leibnizCong L M (F : Set M)
    have hc : (VCongruence.ofModels hM c).1 = c := VCongruence.ofModels_val hM c
    have h1 : (fun _ : Unit ↦ c.quotMk a) = c.quotMk ∘ (fun _ : Unit ↦ a) := rfl
    constructor
    · intro hsat
      refine F.mem_of_entails (hAlg.fmla_iff_defEqs (Term.var p₀)).2 (fun _ ↦ a) ?_
      rintro _ ⟨δ, hδ, e, he, rfl⟩
      simp only [Term.realize_applyBin, Term.realize_applyUnary, Term.realize_var]
      let u := e.1.realize (fun _ ↦ a); let w := e.2.realize (fun _ ↦ a)
      have hrel : c u w := by
        have h := hsat e he; dsimp only at h; rw [hc, h1, HomClass.realize_term c.quotMk,
          HomClass.realize_term c.quotMk] at h
        exact c.quotMk_eq_iff.mp h
      have hrefl : δ.realize ![u, u] ∈ F := by
        simpa only [Term.realize_applyBin, Term.realize_var] using
          F.mem_of_entails (hAlg.emp_applyBin_var_self hδ p₀) (fun _ ↦ u) (fun _ ↦ False.elim)
      have hsub_u : (Fin.cons u (fun _ : Fin 1 ↦ u)) ∘ ![1, 0] = ![u, u] := by
        ext i; fin_cases i <;> rfl
      have hsub_w : (Fin.cons w (fun _ : Fin 1 ↦ u)) ∘ ![1, 0] = ![u, w] := by
        ext i; fin_cases i <;> rfl
      have hrel1 := (hrel 1 (δ.relabel ![1, 0]) (fun _ ↦ u)).mp
      rw [Term.realize_relabel, Term.realize_relabel, hsub_u, hsub_w] at hrel1
      exact hrel1 hrefl
    · intro ha e he
      dsimp only; rw [hc, h1, HomClass.realize_term c.quotMk, HomClass.realize_term c.quotMk,
        c.quotMk_eq_iff, hAlg.leibnizCong_rel_iff]
      intro δ hδ
      simpa only [Term.realize_applyBin, Term.realize_applyUnary, Term.realize_var] using
        F.mem_of_entails ((hAlg.fmla_iff_defEqs (Term.var p₀)).1 δ hδ e he) (fun _ ↦ a)
          (fun _ hmem ↦ by rw [Set.mem_singleton_iff] at hmem; subst hmem; exact ha)
  right_inv c := by
    refine VCongruence.ext fun a b ↦ ?_
    have hne : Nonempty c.1.Quotient := ⟨c.1.quotMk a⟩
    rw [VCongruence.ofModels_val, hAlg.leibnizCong_rel_iff, ← c.1.quotMk_eq_iff,
      hAlg.eq_iff_satisfiesDefEqs c.1.Quotient c.2]
    refine forall₂_congr fun δ _ ↦ ?_
    rw [hAlg.mem_toDeductiveFilter_iff]
    have htuple : ![c.1.quotMk a, c.1.quotMk b] = c.1.quotMk ∘ ![a, b] := by
      ext i; fin_cases i <;> rfl
    rw [htuple, HomClass.realize_term c.1.quotMk]
  map_rel_iff' {F G} := by
    constructor
    · intro hle a ha
      have hle' : FirstOrder.Language.leibnizCong L M (F : Set M) ≤
          FirstOrder.Language.leibnizCong L M (G : Set M) := hle
      let p₀ : P := Classical.arbitrary P
      obtain ⟨hfwd, hback⟩ := hAlg.fmla_iff_defEqs (Term.var p₀)
      refine G.mem_of_entails hback (fun _ ↦ a) ?_
      rintro _ ⟨δ, hδ, e, he, rfl⟩
      simp only [Term.realize_applyBin, Term.realize_applyUnary, Term.realize_var]
      let u := e.1.realize (fun _ ↦ a); let w := e.2.realize (fun _ ↦ a)
      have hF_uw : ∀ ξ ∈ Δ, ξ.realize ![u, w] ∈ F := fun ξ hξ ↦ by
        simpa only [Term.realize_applyBin, Term.realize_applyUnary, Term.realize_var] using
          F.mem_of_entails (hfwd ξ hξ e he) (fun _ ↦ a) (fun _ hmem ↦ by
            rw [Set.mem_singleton_iff] at hmem; subst hmem; exact ha)
      exact ((hAlg.leibnizCong_rel_iff G u w).mp
        (hle' ((hAlg.leibnizCong_rel_iff F u w).mpr hF_uw))) δ hδ
    · intro hsub a b hab
      change FirstOrder.Language.leibnizCong L M (F : Set M) a b at hab
      change FirstOrder.Language.leibnizCong L M (G : Set M) a b
      rw [hAlg.leibnizCong_rel_iff] at hab ⊢
      exact fun δ hδ ↦ hsub (hab δ hδ)

/-- Forward evaluation of `IsAlgebraizableWith.deductiveFilterOrderIso`. -/
@[simp, grind =] theorem IsAlgebraizableWith.deductiveFilterOrderIso_apply [Infinite P]
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R) {M : Type (max u w)}
    [L.Structure M] [Nonempty M] (hM : V.Models M) (F : DeductiveFilter R M) :
    hAlg.deductiveFilterOrderIso hM F =
      VCongruence.ofModels hM (FirstOrder.Language.leibnizCong L M (F : Set M)) := by rfl

/-- Inverse evaluation of `IsAlgebraizableWith.deductiveFilterOrderIso`. -/
@[simp, grind =] theorem IsAlgebraizableWith.deductiveFilterOrderIso_symm_apply [Infinite P]
    (hAlg : IsAlgebraizableWith.{u, v, max u w} V Δ E R) {M : Type (max u w)}
    [L.Structure M] [Nonempty M] (hM : V.Models M) (c : VCongruence V M) :
    (hAlg.deductiveFilterOrderIso hM).symm c = hAlg.toDeductiveFilter c := by rfl

/-- General algebraizability criterion for a single defining equation `E = {(e₁, e₂)}`: if `Δ`
characterizes equality in every nonempty `V`-model via `E`, then `VarietyEntails V {(e₁, e₂)}` is
Blok–Pigozzi algebraizable over `V`. -/
theorem isAlgebraizableWith_singleton_defEq {Q : Type w} (e₁ e₂ : L.Term Unit)
    (heq : ∀ (M : Type w) [L.Structure M] [Nonempty M], V.Models M → ∀ a b : M,
      a = b ↔ ∀ δ ∈ Δ, SatisfiesDefEqs {(e₁, e₂)} (δ.realize ![a, b])) :
    IsAlgebraizableWith.{u, v, w} V Δ {(e₁, e₂)}
      (VarietyEntails.{u, v, w} V {(e₁, e₂)} (P := Q)) := by
  refine ⟨fun _ _ ↦ Iff.rfl, fun φ ↦ ⟨fun δ hδ e he M _ _ hM v hv ↦ ?_,
    fun M _ _ hM v hv ↦ ?_⟩, heq⟩
  · have he' : e = (e₁, e₂) := Finset.mem_singleton.mp he; subst he'
    have hsat : e₁.realize (fun _ ↦ φ.realize v) = e₂.realize (fun _ ↦ φ.realize v) :=
      (satisfiesDefEqs_iff.mp (hv φ (Set.mem_singleton φ))) (e₁, e₂) (Finset.mem_singleton_self _)
    have h := (heq M hM _ _).mp hsat δ hδ
    rwa [Term.realize_applyBin, Term.realize_applyUnary, Term.realize_applyUnary]
  · have hall : ∀ δ ∈ Δ, SatisfiesDefEqs {(e₁, e₂)}
        (δ.realize ![e₁.realize (fun _ ↦ φ.realize v), e₂.realize (fun _ ↦ φ.realize v)]) := by
      intro δ hδ
      have hmem := hv (δ.applyBin (e₁.applyUnary φ) (e₂.applyUnary φ))
        ⟨δ, hδ, (e₁, e₂), Finset.mem_singleton_self _, rfl⟩
      rwa [Term.realize_applyBin, Term.realize_applyUnary, Term.realize_applyUnary] at hmem
    have hsat := (heq M hM _ _).mpr hall
    simp only [satisfiesDefEqs_iff, Finset.mem_singleton, forall_eq, hsat]

/-- Any variety `W` whose models are `V`-models inherits Blok–Pigozzi algebraizability with the
same equivalence system `Δ` and defining equations `E`. -/
theorem IsAlgebraizableWith.of_models_imp {Q : Type w} {R₀ : SetFmlaRelation L Q}
    (hAlg : IsAlgebraizableWith.{u, v, w} V Δ E R₀) {W : L.Variety}
    (hsub : ∀ (M : Type w) [L.Structure M], W.Models M → V.Models M) :
    IsAlgebraizableWith.{u, v, w} W Δ E (VarietyEntails.{u, v, w} W E (P := Q)) := by
  refine ⟨fun _ _ ↦ Iff.rfl, fun φ ↦ ⟨fun δ hδ e he M _ _ hM v hv ↦ ?_,
    fun M _ _ hM v hv ↦ ?_⟩, fun M _ _ hM a b ↦ hAlg.eq_iff_satisfiesDefEqs M (hsub M hM) a b⟩
  · exact ((hAlg.iff_varietyEntails _ _).mp ((hAlg.fmla_iff_defEqs φ).1 δ hδ e he))
      M (hsub M hM) v hv
  · exact ((hAlg.iff_varietyEntails _ _).mp (hAlg.fmla_iff_defEqs φ).2) M (hsub M hM) v hv

end BlokPigozziIsomorphism
end MatrixLogic

/-! ### Heyting–Residuated Lattice Filter Equivalence -/

namespace HeytingAlgebra

/-- Under `HeytingAlgebra.toCommResiduatedLattice H`, monoidal multiplication is binary meet `⊓`. -/
@[simp, grind =] theorem toCommResiduatedLattice_mul {H : Type*} [HeytingAlgebra H] (x y : H) :
    @HMul.hMul H H H (@instHMul H (toCommResiduatedLattice H).toMul) x y = x ⊓ y := by rfl

/-- Under `HeytingAlgebra.toCommResiduatedLattice H`, the monoidal unit is `⊤`. -/
@[simp, grind =] theorem toCommResiduatedLattice_one {H : Type*} [HeytingAlgebra H] :
    @One.one H (toCommResiduatedLattice H).toOne = (⊤ : H) := by rfl

/-- Under `HeytingAlgebra.toCommResiduatedLattice H`, left division is Heyting implication `⇨`. -/
theorem toCommResiduatedLattice_ldiv {H : Type*} [HeytingAlgebra H] (x y : H) :
    @ResiduatedLatticeOps.ldiv H
      (toCommResiduatedLattice H).toResiduatedLattice.toResiduatedLatticeOps x y = x ⇨ y := by rfl

/-- Under `HeytingAlgebra.toCommResiduatedLattice H`, right division `rdiv y x` is `x ⇨ y`. -/
theorem toCommResiduatedLattice_rdiv {H : Type*} [HeytingAlgebra H] (y x : H) :
    @ResiduatedLatticeOps.rdiv H
      (toCommResiduatedLattice H).toResiduatedLattice.toResiduatedLatticeOps y x = x ⇨ y := by rfl

/-- Canonical order isomorphism identifying lattice order filters `Order.PFilter H` of a Heyting
algebra `H` with normal deductive filters `NormalDeductiveFilter H` of its commutative residuated
lattice reduct `HeytingAlgebra.toCommResiduatedLattice H`. -/
def filterOrderIsoNormalDeductiveFilter (H : Type*) [HeytingAlgebra H] :
    Order.PFilter H ≃o
      @NormalDeductiveFilter H (toCommResiduatedLattice H).toResiduatedLattice := by
  let _ : CommResiduatedLattice H := toCommResiduatedLattice H
  have h1 : (1 : H) = ⊤ := rfl
  exact
    { toFun := fun F ↦
        { carrier := (F : Set H)
          one_mem' := by rw [h1]; obtain ⟨x, hx⟩ := F.nonempty; exact F.mem_of_le le_top hx
          mem_of_le' := fun hx hxy ↦ F.mem_of_le hxy hx
          mul_mem' := F.inf_mem, inf_mem' := F.inf_mem
          leftConj_mem' := fun a x hx ↦ by
            rw [ResiduatedLattice.leftConj_def, h1]; change (a ⇨ x ⊓ a) ⊓ ⊤ ∈ F
            exact F.mem_of_le (le_inf (le_himp_iff.mpr (by rw [inf_comm])) le_top) hx
          rightConj_mem' := fun a x hx ↦ by
            rw [ResiduatedLattice.rightConj_def, h1]; change (a ⇨ a ⊓ x) ⊓ ⊤ ∈ F
            exact F.mem_of_le (le_inf (le_himp_iff.mpr (by rw [inf_comm])) le_top) hx }
      invFun := fun F ↦
        ⟨{ carrier := OrderDual.ofDual ⁻¹' (F : Set H)
           lower' := fun {x y} hxy hy ↦ F.mem_of_le hy hxy
           nonempty' := ⟨OrderDual.toDual (⊤ : H), h1 ▸ F.one_mem⟩
           directed' := fun x hx y hy ↦
             ⟨OrderDual.toDual (OrderDual.ofDual x ⊓ OrderDual.ofDual y),
               F.inf_mem hx hy, inf_le_left, inf_le_right⟩ }⟩
      left_inv := fun _ ↦ SetLike.coe_injective (Set.ext fun _ ↦ Iff.rfl)
      right_inv := fun _ ↦ NormalDeductiveFilter.ext fun _ ↦ Iff.rfl
      map_rel_iff' := Iff.rfl }

/-- Forward evaluation of `HeytingAlgebra.filterOrderIsoNormalDeductiveFilter`. -/
@[simp, grind =] theorem filterOrderIsoNormalDeductiveFilter_apply {H : Type*} [HeytingAlgebra H]
    (F : Order.PFilter H) (x : H) : x ∈ filterOrderIsoNormalDeductiveFilter H F ↔ x ∈ F := by rfl

/-- Inverse evaluation of `HeytingAlgebra.filterOrderIsoNormalDeductiveFilter`. -/
@[simp, grind =] theorem filterOrderIsoNormalDeductiveFilter_symm_apply {H : Type*}
    [HeytingAlgebra H]
    (F : @NormalDeductiveFilter H (toCommResiduatedLattice H).toResiduatedLattice) (x : H) :
    x ∈ (filterOrderIsoNormalDeductiveFilter H).symm F ↔ x ∈ F := by rfl

end HeytingAlgebra

/-! ### Algebraizability of Intuitionistic Propositional Calculus (`IPC`) -/

namespace MatrixLogic

/-- Nullary constant symbols `⊥` and `⊤` of `ipcLang`. -/
inductive IpcConst : Type | bot | top deriving DecidableEq

/-- Binary connective symbols `∧`, `∨`, and `→` of `ipcLang`. -/
inductive IpcBinOp : Type | meet | join | imp deriving DecidableEq

/-- Algebraic first-order signature `(⊥, ⊤, ∧, ∨, →)` of Intuitionistic Propositional Calculus. -/
@[expose, reducible] def ipcLang : FirstOrder.Language.{0, 0} where
  Functions | 0 => IpcConst | 2 => IpcBinOp | _ => Empty
  Relations _ := Empty

/-- Decidable equality on function symbols of `ipcLang` in every arity `n`. -/
instance instDecidableEqIpcFunctions : ∀ n : ℕ, DecidableEq (ipcLang.Functions n)
  | 0 => inferInstanceAs (DecidableEq IpcConst) | 2 => inferInstanceAs (DecidableEq IpcBinOp)
  | 1 | _ + 3 => inferInstanceAs (DecidableEq Empty)

/-- Syntactic falsum term `⊥` in `ipcLang.Term α`. -/
@[expose] def ipcBotTerm {α : Type*} : ipcLang.Term α :=
  .func (L := ipcLang) (l := 0) .bot finZeroElim

/-- Syntactic verum term `⊤` in `ipcLang.Term α`. -/
@[expose] def ipcTopTerm {α : Type*} : ipcLang.Term α :=
  .func (L := ipcLang) (l := 0) .top finZeroElim

/-- Syntactic conjunction term `s ∧ t` in `ipcLang.Term α`. -/
@[expose] def ipcMeetTerm {α : Type*} (s t : ipcLang.Term α) : ipcLang.Term α :=
  .func (L := ipcLang) (l := 2) .meet ![s, t]

/-- Syntactic disjunction term `s ∨ t` in `ipcLang.Term α`. -/
@[expose] def ipcJoinTerm {α : Type*} (s t : ipcLang.Term α) : ipcLang.Term α :=
  .func (L := ipcLang) (l := 2) .join ![s, t]

/-- Syntactic implication term `s → t` in `ipcLang.Term α`. -/
@[expose] def ipcImpTerm {α : Type*} (s t : ipcLang.Term α) : ipcLang.Term α :=
  .func (L := ipcLang) (l := 2) .imp ![s, t]

private theorem ipcRealize_top {α M : Type*} [ipcLang.Structure M] (v : α → M) :
    (ipcTopTerm : ipcLang.Term α).realize v =
      Structure.funMap (L := ipcLang) (n := 0) IpcConst.top finZeroElim := by
  simp only [ipcTopTerm, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)

private theorem ipcRealize_bin {α M : Type*} [ipcLang.Structure M] (op : IpcBinOp)
    (s t : ipcLang.Term α) (v : α → M) :
    (Term.func (L := ipcLang) (l := 2) op ![s, t]).realize v =
      Structure.funMap (L := ipcLang) (n := 2) op ![s.realize v, t.realize v] := by
  simp only [Term.realize_func]; refine congrArg _ (funext fun i ↦ ?_); fin_cases i <;> rfl

private inductive HeytingAx : Type
  | meetAssoc | meetComm | meetIdem | joinAssoc | joinComm | joinIdem | meetJoinAbsorb
  | joinMeetAbsorb | botMeet | topMeet | impRefl | meetImpEq | meetImpAbsorb | impMeetDistrib

private def HeytingAx.eq : HeytingAx → ipcLang.FinEquation
  | .meetAssoc => ⟨3, ipcMeetTerm (ipcMeetTerm (.var 0) (.var 1)) (.var 2),
      ipcMeetTerm (.var 0) (ipcMeetTerm (.var 1) (.var 2))⟩
  | .meetComm => ⟨2, ipcMeetTerm (.var 0) (.var 1), ipcMeetTerm (.var 1) (.var 0)⟩
  | .meetIdem => ⟨1, ipcMeetTerm (.var 0) (.var 0), .var 0⟩
  | .joinAssoc => ⟨3, ipcJoinTerm (ipcJoinTerm (.var 0) (.var 1)) (.var 2),
      ipcJoinTerm (.var 0) (ipcJoinTerm (.var 1) (.var 2))⟩
  | .joinComm => ⟨2, ipcJoinTerm (.var 0) (.var 1), ipcJoinTerm (.var 1) (.var 0)⟩
  | .joinIdem => ⟨1, ipcJoinTerm (.var 0) (.var 0), .var 0⟩
  | .meetJoinAbsorb => ⟨2, ipcMeetTerm (.var 0) (ipcJoinTerm (.var 0) (.var 1)), .var 0⟩
  | .joinMeetAbsorb => ⟨2, ipcJoinTerm (.var 0) (ipcMeetTerm (.var 0) (.var 1)), .var 0⟩
  | .botMeet => ⟨1, ipcMeetTerm ipcBotTerm (.var 0), ipcBotTerm⟩
  | .topMeet => ⟨1, ipcMeetTerm ipcTopTerm (.var 0), .var 0⟩
  | .impRefl => ⟨1, ipcImpTerm (.var 0) (.var 0), ipcTopTerm⟩
  | .meetImpEq => ⟨2, ipcMeetTerm (.var 0) (ipcImpTerm (.var 0) (.var 1)),
      ipcMeetTerm (.var 0) (.var 1)⟩
  | .meetImpAbsorb => ⟨2, ipcMeetTerm (.var 1) (ipcImpTerm (.var 0) (.var 1)), .var 1⟩
  | .impMeetDistrib => ⟨3, ipcImpTerm (.var 0) (ipcMeetTerm (.var 1) (.var 2)),
      ipcMeetTerm (ipcImpTerm (.var 0) (.var 1)) (ipcImpTerm (.var 0) (.var 2))⟩

/-- The equational variety of Heyting algebras over `ipcLang`. -/
def heytingVariety : ipcLang.Variety := ⟨Set.range HeytingAx.eq⟩

end MatrixLogic

namespace HeytingAlgebra

/-- Canonical `ipcLang`-structure on any `HeytingAlgebra H`. -/
@[expose, instance_reducible]
def toIpcStructure (H : Type*) [HeytingAlgebra H] : MatrixLogic.ipcLang.Structure H where
  funMap {n} f x :=
    match n, f with
    | 0, .bot => ⊥ | 0, .top => ⊤ | 2, .meet => x 0 ⊓ x 1 | 2, .join => x 0 ⊔ x 1
    | 2, .imp => x 0 ⇨ x 1
  RelMap _ _ := False

/-- Every `HeytingAlgebra H` models `MatrixLogic.heytingVariety`. -/
theorem models_heytingVariety (H : Type*) [HeytingAlgebra H] :
    @Variety.Models MatrixLogic.ipcLang MatrixLogic.heytingVariety H (toIpcStructure H) := by
  let _ : MatrixLogic.ipcLang.Structure H := toIpcStructure H
  rintro _ ⟨ax, rfl⟩; rw [satisfiesEquation_iff]
  cases ax <;> dsimp only [MatrixLogic.HeytingAx.eq] <;> intro v <;>
    simp only [MatrixLogic.ipcMeetTerm, MatrixLogic.ipcJoinTerm, MatrixLogic.ipcImpTerm,
      MatrixLogic.ipcBotTerm, MatrixLogic.ipcTopTerm, Term.realize_func, Term.realize_var]
  all_goals first
    | exact inf_assoc _ _ _ | exact inf_comm _ _ | exact inf_idem _ | exact sup_assoc _ _ _
    | exact sup_comm _ _ | exact sup_idem _ | exact inf_sup_self | exact sup_inf_self
    | exact bot_inf_eq _ | exact top_inf_eq _ | exact himp_self | exact inf_himp_self _ _
    | exact inf_eq_left.mpr le_himp | exact himp_inf_distrib _ _ _

end HeytingAlgebra

namespace MatrixLogic

/-- Equivalence system `Δ = {x₀ → x₁, x₁ → x₀}` for Intuitionistic Propositional Calculus. -/
@[expose] def ipcEquivSys : Finset (ipcLang.Term (Fin 2)) :=
  {ipcImpTerm (Term.var 0) (Term.var 1), ipcImpTerm (Term.var 1) (Term.var 0)}

/-- Defining equation set `E = {(x, ⊤)}` for Intuitionistic Propositional Calculus. -/
@[expose] def ipcDefEqs : Finset (ipcLang.Term Unit × ipcLang.Term Unit) :=
  {(Term.var (), ipcTopTerm)}

/-- Algebraic consequence relation of Intuitionistic Propositional Calculus `IPC`. -/
def ipcEntails (P : Type w) : SetFmlaRelation ipcLang P :=
  VarietyEntails.{0, 0, w} heytingVariety ipcDefEqs

/-- Definitional equality for `MatrixLogic.ipcEntails`. -/
theorem ipcEntails_def (P : Type w) :
    ipcEntails P = VarietyEntails.{0, 0, w} heytingVariety ipcDefEqs := by rfl

/-- **Algebraizability of Intuitionistic Propositional Calculus (`IPC`)**: `ipcEntails P` is
Blok–Pigozzi algebraizable over `heytingVariety` with `Δ = {x₀ → x₁, x₁ → x₀}` and `E = {(x, ⊤)}`.
-/
theorem isAlgebraizableWith_ipc (P : Type w) :
    IsAlgebraizableWith.{0, 0, w} heytingVariety ipcEquivSys ipcDefEqs (ipcEntails P) := by
  rw [ipcEntails_def]
  refine isAlgebraizableWith_singleton_defEq (Term.var ()) ipcTopTerm fun M _ _ hM a b ↦ ?_
  simp only [ipcEquivSys, ipcImpTerm, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, satisfiesDefEqs_iff, ipcRealize_top, ipcRealize_bin, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let topM : M := Structure.funMap (L := ipcLang) (n := 0) .top finZeroElim
  let meetM (x y : M) : M := Structure.funMap (L := ipcLang) (n := 2) .meet ![x, y]
  let impM (x y : M) : M := Structure.funMap (L := ipcLang) (n := 2) .imp ![x, y]
  have hax : ∀ ax : HeytingAx, SatisfiesEquation M ax.eq.2.1 ax.eq.2.2 :=
    fun ax ↦ hM ax.eq ⟨ax, rfl⟩
  have hcomm : ∀ x y : M, meetM x y = meetM y x := fun x y ↦ by
    have h := satisfiesEquation_iff.mp (hax .meetComm) ![x, y]
    simp only [HeytingAx.eq, ipcMeetTerm, ipcRealize_bin, Term.realize_var] at h; exact h
  have hrefl : ∀ x : M, impM x x = topM := fun x ↦ by
    have h := satisfiesEquation_iff.mp (hax .impRefl) ![x]
    simp only [HeytingAx.eq, ipcImpTerm, ipcRealize_bin, ipcRealize_top, Term.realize_var] at h
    exact h
  have hmp : ∀ x y : M, meetM x (impM x y) = meetM x y := fun x y ↦ by
    have h := satisfiesEquation_iff.mp (hax .meetImpEq) ![x, y]
    simp only [HeytingAx.eq, ipcMeetTerm, ipcImpTerm, ipcRealize_bin,
      Term.realize_var] at h; exact h
  have habs : ∀ x y : M, meetM y (impM x y) = y := fun x y ↦ by
    have h := satisfiesEquation_iff.mp (hax .meetImpAbsorb) ![x, y]
    simp only [HeytingAx.eq, ipcMeetTerm, ipcImpTerm, ipcRealize_bin,
      Term.realize_var] at h; exact h
  have htop : ∀ x : M, meetM x topM = x := fun x ↦ by rw [← hrefl x]; exact habs x x
  refine ⟨fun h ↦ h ▸ ⟨hrefl a, hrefl a⟩, fun ⟨hab, hba⟩ ↦ ?_⟩
  change impM a b = topM at hab; change impM b a = topM at hba
  calc a = meetM a topM := (htop a).symm
    _ = meetM a (impM a b) := by rw [hab]
    _ = meetM a b := hmp a b
    _ = meetM b a := hcomm a b
    _ = meetM b (impM b a) := (hmp b a).symm
    _ = meetM b topM := by rw [hba]
    _ = b := htop b

/-- Nontrivial non-Boolean Heyting algebra witness for `IPC`: the 3-element chain
`ULift.{w} (Fin 3)` models `heytingVariety` and refutes `p ∨ (p → ⊥)`. -/
theorem exists_nontrivial_nonBoolean_ipc_model :
    ∃ (M : Type w) (str : ipcLang.Structure M) (_ : Nontrivial M),
      @Variety.Models ipcLang heytingVariety M str ∧
      ∃ x : M,
        @Structure.funMap ipcLang M str 2 .join
          ![x, @Structure.funMap ipcLang M str 2 .imp
            ![x, @Structure.funMap ipcLang M str 0 .bot finZeroElim] ] ≠
          @Structure.funMap ipcLang M str 0 .top finZeroElim := by
  let H := ULift.{w} (Fin 3)
  let _ : HeytingAlgebra H := Equiv.heytingAlgebra (Equiv.ulift : H ≃ Fin 3)
  refine ⟨H, HeytingAlgebra.toIpcStructure H,
    ⟨⟨ULift.up 0, ULift.up 2, fun h ↦ by cases congrArg ULift.down h⟩⟩,
    HeytingAlgebra.models_heytingVariety H, ULift.up (1 : Fin 3), fun h ↦ ?_⟩
  have h' : (1 : Fin 3) ⊔ ((1 : Fin 3) ⇨ ⊥) = ⊤ := congrArg ULift.down h
  have hinf : (1 : Fin 3) ⊓ ((1 : Fin 3) ⇨ ⊥) ≤ ⊥ := inf_himp_le
  have hbot : ((1 : Fin 3) ⇨ ⊥) = ⊥ := by
    rcases le_total (1 : Fin 3) ((1 : Fin 3) ⇨ ⊥) with hle | hle
    · rw [inf_eq_left.mpr hle] at hinf; exact absurd hinf (by decide)
    · rw [inf_eq_right.mpr hle] at hinf; exact le_bot_iff.mp hinf
  rw [hbot, sup_bot_eq] at h'; exact absurd h' (by decide)

/-! ### Algebraizability of Full Lambek Calculus (`FL`, `FL_e`, `FL_{ew}`, `FL_{ec}`) -/

/-- Nullary unit constant symbol `1` of `flLang`. -/
inductive FlConst : Type | one deriving DecidableEq

/-- Binary connective symbols `∧`, `∨`, `*`, `\`, `/` of `flLang`. -/
inductive FlBinOp : Type | meet | join | mul | ldiv | rdiv deriving DecidableEq

/-- Algebraic first-order signature `(1, ∧, ∨, *, \, /)` of Full Lambek Calculus `FL`. -/
@[expose, reducible] def flLang : FirstOrder.Language.{0, 0} where
  Functions | 0 => FlConst | 2 => FlBinOp | _ => Empty
  Relations _ := Empty

/-- Decidable equality on function symbols of `flLang` in every arity `n`. -/
instance instDecidableEqFlFunctions : ∀ n : ℕ, DecidableEq (flLang.Functions n)
  | 0 => inferInstanceAs (DecidableEq FlConst) | 2 => inferInstanceAs (DecidableEq FlBinOp)
  | 1 | _ + 3 => inferInstanceAs (DecidableEq Empty)

/-- Syntactic unit constant term `1` in `flLang.Term α`. -/
@[expose] def flOneTerm {α : Type*} : flLang.Term α := .func (L := flLang) (l := 0) .one finZeroElim

/-- Syntactic meet term `s ∧ t` in `flLang.Term α`. -/
@[expose] def flMeetTerm {α : Type*} (s t : flLang.Term α) : flLang.Term α :=
  .func (L := flLang) (l := 2) .meet ![s, t]

/-- Syntactic join term `s ∨ t` in `flLang.Term α`. -/
@[expose] def flJoinTerm {α : Type*} (s t : flLang.Term α) : flLang.Term α :=
  .func (L := flLang) (l := 2) .join ![s, t]

/-- Syntactic multiplication term `s * t` in `flLang.Term α`. -/
@[expose] def flMulTerm {α : Type*} (s t : flLang.Term α) : flLang.Term α :=
  .func (L := flLang) (l := 2) .mul ![s, t]

/-- Syntactic left division term `s \ t` in `flLang.Term α`. -/
@[expose] def flLdivTerm {α : Type*} (s t : flLang.Term α) : flLang.Term α :=
  .func (L := flLang) (l := 2) .ldiv ![s, t]

/-- Syntactic right division term `s / t` in `flLang.Term α`. -/
@[expose] def flRdivTerm {α : Type*} (s t : flLang.Term α) : flLang.Term α :=
  .func (L := flLang) (l := 2) .rdiv ![s, t]

private theorem flRealize_one {α M : Type*} [flLang.Structure M] (v : α → M) :
    (flOneTerm : flLang.Term α).realize v =
      Structure.funMap (L := flLang) (n := 0) FlConst.one finZeroElim := by
  simp only [flOneTerm, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)

private theorem flRealize_bin {α M : Type*} [flLang.Structure M] (op : FlBinOp)
    (s t : flLang.Term α) (v : α → M) :
    (Term.func (L := flLang) (l := 2) op ![s, t]).realize v =
      Structure.funMap (L := flLang) (n := 2) op ![s.realize v, t.realize v] := by
  simp only [Term.realize_func]; refine congrArg _ (funext fun i ↦ ?_); fin_cases i <;> rfl

private inductive RLAx : Type
  | meetAssoc | meetComm | meetIdem | joinAssoc | joinComm | joinIdem | meetJoinAbsorb
  | joinMeetAbsorb | mulAssoc | oneMul | mulOne | ldivCounit | ldivUnit | rdivCounit | rdivUnit

private def RLAx.eq : RLAx → flLang.FinEquation
  | .meetAssoc => ⟨3, flMeetTerm (flMeetTerm (.var 0) (.var 1)) (.var 2),
      flMeetTerm (.var 0) (flMeetTerm (.var 1) (.var 2))⟩
  | .meetComm => ⟨2, flMeetTerm (.var 0) (.var 1), flMeetTerm (.var 1) (.var 0)⟩
  | .meetIdem => ⟨1, flMeetTerm (.var 0) (.var 0), .var 0⟩
  | .joinAssoc => ⟨3, flJoinTerm (flJoinTerm (.var 0) (.var 1)) (.var 2),
      flJoinTerm (.var 0) (flJoinTerm (.var 1) (.var 2))⟩
  | .joinComm => ⟨2, flJoinTerm (.var 0) (.var 1), flJoinTerm (.var 1) (.var 0)⟩
  | .joinIdem => ⟨1, flJoinTerm (.var 0) (.var 0), .var 0⟩
  | .meetJoinAbsorb => ⟨2, flMeetTerm (.var 0) (flJoinTerm (.var 0) (.var 1)), .var 0⟩
  | .joinMeetAbsorb => ⟨2, flJoinTerm (.var 0) (flMeetTerm (.var 0) (.var 1)), .var 0⟩
  | .mulAssoc => ⟨3, flMulTerm (flMulTerm (.var 0) (.var 1)) (.var 2),
      flMulTerm (.var 0) (flMulTerm (.var 1) (.var 2))⟩
  | .oneMul => ⟨1, flMulTerm flOneTerm (.var 0), .var 0⟩
  | .mulOne => ⟨1, flMulTerm (.var 0) flOneTerm, .var 0⟩
  | .ldivCounit => ⟨3, flJoinTerm (flMulTerm (.var 0)
      (flMeetTerm (flLdivTerm (.var 0) (.var 2)) (.var 1))) (.var 2), .var 2⟩
  | .ldivUnit => ⟨3, flMeetTerm (.var 1)
      (flLdivTerm (.var 0) (flJoinTerm (flMulTerm (.var 0) (.var 1)) (.var 2))), .var 1⟩
  | .rdivCounit => ⟨3, flJoinTerm (flMulTerm
      (flMeetTerm (flRdivTerm (.var 2) (.var 1)) (.var 0)) (.var 1)) (.var 2), .var 2⟩
  | .rdivUnit => ⟨3, flMeetTerm (.var 0)
      (flRdivTerm (flJoinTerm (flMulTerm (.var 0) (.var 1)) (.var 2)) (.var 1)), .var 0⟩

/-- The equational variety of residuated lattices over `flLang`. -/
def residuatedLatticeVariety : flLang.Variety := ⟨Set.range RLAx.eq⟩

end MatrixLogic

namespace ResiduatedLattice

/-- Canonical `flLang`-structure on any `ResiduatedLattice A`. -/
@[expose, instance_reducible]
def toFlStructure (A : Type*) [ResiduatedLattice A] : MatrixLogic.flLang.Structure A where
  funMap {n} f x :=
    match n, f with
    | 0, .one => 1 | 2, .meet => x 0 ⊓ x 1 | 2, .join => x 0 ⊔ x 1 | 2, .mul => x 0 * x 1
    | 2, .ldiv => ResiduatedLatticeOps.ldiv (x 0) (x 1)
    | 2, .rdiv => ResiduatedLatticeOps.rdiv (x 0) (x 1)
  RelMap _ _ := False

/-- Every `ResiduatedLattice A` models `MatrixLogic.residuatedLatticeVariety`. -/
theorem models_residuatedLatticeVariety (A : Type*) [ResiduatedLattice A] :
    @Variety.Models MatrixLogic.flLang MatrixLogic.residuatedLatticeVariety A
      (toFlStructure A) := by
  let _ : MatrixLogic.flLang.Structure A := toFlStructure A
  rintro _ ⟨ax, rfl⟩; rw [satisfiesEquation_iff]
  cases ax <;> dsimp only [MatrixLogic.RLAx.eq] <;> intro v <;>
    simp only [MatrixLogic.flMeetTerm, MatrixLogic.flJoinTerm, MatrixLogic.flMulTerm,
      MatrixLogic.flLdivTerm, MatrixLogic.flRdivTerm, MatrixLogic.flOneTerm,
      Term.realize_func, Term.realize_var]
  all_goals first
    | exact inf_assoc _ _ _ | exact inf_comm _ _ | exact inf_idem _ | exact sup_assoc _ _ _
    | exact sup_comm _ _ | exact sup_idem _ | exact inf_sup_self | exact sup_inf_self
    | exact mul_assoc _ _ _ | exact one_mul _ | exact mul_one _
    | exact sup_eq_right.mpr
        ((ResiduatedLattice.mul_mono le_rfl inf_le_left).trans (ResiduatedLattice.mul_ldiv_le _ _))
    | exact inf_eq_left.mpr (ResiduatedLattice.le_ldiv_iff.mpr le_sup_left)
    | exact sup_eq_right.mpr
        ((ResiduatedLattice.mul_mono inf_le_left le_rfl).trans (ResiduatedLattice.rdiv_mul_le _ _))
    | exact inf_eq_left.mpr (ResiduatedLattice.le_rdiv_iff.mpr le_sup_left)

end ResiduatedLattice

namespace MatrixLogic

/-- Reconstruct a `ResiduatedLattice M` instance on any model `M` of
`residuatedLatticeVariety`. -/
@[instance_reducible]
def residuatedLatticeOfModels (M : Type w) [flLang.Structure M]
    (hM : residuatedLatticeVariety.Models M) : ResiduatedLattice M := by
  have hax : ∀ ax : RLAx, SatisfiesEquation M ax.eq.2.1 ax.eq.2.2 := fun ax ↦ hM ax.eq ⟨ax, rfl⟩
  let maxInst : Max M := ⟨fun x y ↦ Structure.funMap (L := flLang) (n := 2) .join ![x, y]⟩
  let minInst : Min M := ⟨fun x y ↦ Structure.funMap (L := flLang) (n := 2) .meet ![x, y]⟩
  let latInst : Lattice M := @Lattice.mk' M maxInst minInst
    (fun a b ↦ by
      have h := satisfiesEquation_iff.mp (hax .joinComm) ![a, b]
      simp only [RLAx.eq, flJoinTerm, flRealize_bin, Term.realize_var] at h; exact h)
    (fun a b c ↦ by
      have h := satisfiesEquation_iff.mp (hax .joinAssoc) ![a, b, c]
      simp only [RLAx.eq, flJoinTerm, flRealize_bin, Term.realize_var] at h; exact h)
    (fun a b ↦ by
      have h := satisfiesEquation_iff.mp (hax .meetComm) ![a, b]
      simp only [RLAx.eq, flMeetTerm, flRealize_bin, Term.realize_var] at h; exact h)
    (fun a b c ↦ by
      have h := satisfiesEquation_iff.mp (hax .meetAssoc) ![a, b, c]
      simp only [RLAx.eq, flMeetTerm, flRealize_bin, Term.realize_var] at h; exact h)
    (fun a b ↦ by
      have h := satisfiesEquation_iff.mp (hax .joinMeetAbsorb) ![a, b]
      simp only [RLAx.eq, flJoinTerm, flMeetTerm, flRealize_bin, Term.realize_var] at h; exact h)
    (fun a b ↦ by
      have h := satisfiesEquation_iff.mp (hax .meetJoinAbsorb) ![a, b]
      simp only [RLAx.eq, flMeetTerm, flJoinTerm, flRealize_bin, Term.realize_var] at h; exact h)
  let monInst : Monoid M :=
    { mul := fun x y ↦ Structure.funMap (L := flLang) (n := 2) .mul ![x, y]
      mul_assoc := fun a b c ↦ by
        have h := satisfiesEquation_iff.mp (hax .mulAssoc) ![a, b, c]
        simp only [RLAx.eq, flMulTerm, flRealize_bin, Term.realize_var] at h; exact h
      one := Structure.funMap (L := flLang) (n := 0) .one finZeroElim
      one_mul := fun a ↦ by
        have h := satisfiesEquation_iff.mp (hax .oneMul) ![a]
        simp only [RLAx.eq, flMulTerm, flRealize_bin, flRealize_one, Term.realize_var] at h; exact h
      mul_one := fun a ↦ by
        have h := satisfiesEquation_iff.mp (hax .mulOne) ![a]
        simp only [RLAx.eq, flMulTerm, flRealize_bin, flRealize_one, Term.realize_var] at h
        exact h }
  let ldivOp (x y : M) : M := Structure.funMap (L := flLang) (n := 2) .ldiv ![x, y]
  let rdivOp (x y : M) : M := Structure.funMap (L := flLang) (n := 2) .rdiv ![x, y]
  have hres := (@ResiduatedLattice.residuation_iff_equational M latInst monInst ldivOp rdivOp).mpr
    ⟨fun x y z ↦ by
      have h := satisfiesEquation_iff.mp (hax .ldivCounit) ![x, y, z]
      simp only [RLAx.eq, flJoinTerm, flMulTerm, flMeetTerm, flLdivTerm, flRealize_bin,
        Term.realize_var] at h; exact (@sup_eq_right M latInst.toSemilatticeSup _ _).mp h,
    fun x y z ↦ by
      have h := satisfiesEquation_iff.mp (hax .ldivUnit) ![x, y, z]
      simp only [RLAx.eq, flMeetTerm, flLdivTerm, flJoinTerm, flMulTerm, flRealize_bin,
        Term.realize_var] at h; exact (@inf_eq_left M latInst.toSemilatticeInf _ _).mp h,
    fun x y z ↦ by
      have h := satisfiesEquation_iff.mp (hax .rdivCounit) ![x, y, z]
      simp only [RLAx.eq, flJoinTerm, flMulTerm, flMeetTerm, flRdivTerm, flRealize_bin,
        Term.realize_var] at h; exact (@sup_eq_right M latInst.toSemilatticeSup _ _).mp h,
    fun x y z ↦ by
      have h := satisfiesEquation_iff.mp (hax .rdivUnit) ![x, y, z]
      simp only [RLAx.eq, flMeetTerm, flRdivTerm, flJoinTerm, flMulTerm, flRealize_bin,
        Term.realize_var] at h; exact (@inf_eq_left M latInst.toSemilatticeInf _ _).mp h⟩
  exact
    { toLattice := latInst, toMonoid := monInst, ldiv := ldivOp, rdiv := rdivOp,
      mul_le_iff_le_ldiv := fun x y z ↦ (hres x y z).1,
      mul_le_iff_le_rdiv := fun x y z ↦ (hres x y z).2 }

/-- Equivalence system `Δ = {x₀ \ x₁, x₁ \ x₀}` for Full Lambek Calculus `FL`. -/
@[expose] def flEquivSys : Finset (flLang.Term (Fin 2)) :=
  {flLdivTerm (Term.var 0) (Term.var 1), flLdivTerm (Term.var 1) (Term.var 0)}

/-- Defining equation set `E = {(1, 1 ∧ x)}` (expressing `1 ≤ x`) for Full Lambek Calculus `FL`. -/
@[expose] def flDefEqs : Finset (flLang.Term Unit × flLang.Term Unit) :=
  {(flOneTerm, flMeetTerm flOneTerm (Term.var ()))}

/-- Algebraic consequence relation of Full Lambek Calculus `FL` over `residuatedLatticeVariety`. -/
def flEntails (P : Type w) : SetFmlaRelation flLang P :=
  VarietyEntails.{0, 0, w} residuatedLatticeVariety flDefEqs

/-- Definitional equality for `MatrixLogic.flEntails`. -/
theorem flEntails_def (P : Type w) :
    flEntails P = VarietyEntails.{0, 0, w} residuatedLatticeVariety flDefEqs := by rfl

/-- **Algebraizability of Full Lambek Calculus (`FL`)**: `flEntails P` is Blok–Pigozzi algebraizable
over `residuatedLatticeVariety` with `Δ = {x₀ \ x₁, x₁ \ x₀}` and `E = {(1, 1 ∧ x)}`. -/
theorem isAlgebraizableWith_fl (P : Type w) :
    IsAlgebraizableWith.{0, 0, w} residuatedLatticeVariety flEquivSys flDefEqs (flEntails P) := by
  rw [flEntails_def]
  refine isAlgebraizableWith_singleton_defEq flOneTerm (flMeetTerm flOneTerm (Term.var ()))
    fun M _ _ hM a b ↦ ?_
  let _ : ResiduatedLattice M := residuatedLatticeOfModels M hM
  simp only [flEquivSys, flLdivTerm, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, satisfiesDefEqs_iff, flMeetTerm, flRealize_one, flRealize_bin, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change a = b ↔ ((1 : M) = 1 ⊓ ResiduatedLatticeOps.ldiv a b) ∧
    ((1 : M) = 1 ⊓ ResiduatedLatticeOps.ldiv b a)
  have hle : ∀ x : M, ((1 : M) = 1 ⊓ x) ↔ (1 : M) ≤ x :=
    fun x ↦ ⟨fun h ↦ le_trans (le_of_eq h) inf_le_right, fun h ↦ (inf_eq_left.mpr h).symm⟩
  rw [hle, hle, ResiduatedLattice.one_le_ldiv_iff, ResiduatedLattice.one_le_ldiv_iff,
    le_antisymm_iff]

/-- Canonical order isomorphism identifying `flLang`-congruences on a `ResiduatedLattice A`
(viewed as relative congruences in `residuatedLatticeVariety`) with `ResiduatedCon A`. -/
def flCongruenceOrderIsoResiduatedCon (A : Type w) [ResiduatedLattice A] :
    @VCongruence flLang residuatedLatticeVariety A (ResiduatedLattice.toFlStructure A) ≃o
      ResiduatedCon A := by
  let _ : flLang.Structure A := ResiduatedLattice.toFlStructure A
  let hA : residuatedLatticeVariety.Models A := ResiduatedLattice.models_residuatedLatticeVariety A
  have hbin : ∀ (c : flLang.Congruence A) (op : FlBinOp) {w x y z : A}, c w x → c y z →
      c (Structure.funMap (L := flLang) (n := 2) op ![w, y])
        (Structure.funMap (L := flLang) (n := 2) op ![x, z]) :=
    fun c op {_ _ _ _} hwx hyz ↦ c.fun_equiv' (n := 2) op fun i ↦ by fin_cases i <;> assumption
  exact
    { toFun := fun c ↦
        { r := c.1.r, iseqv := c.1.iseqv, sup := hbin c.1 .join, inf := hbin c.1 .meet,
          mul' := hbin c.1 .mul, ldiv' := hbin c.1 .ldiv, rdiv' := hbin c.1 .rdiv }
      invFun := fun c ↦ VCongruence.ofModels hA
        { r := c.r, iseqv := c.iseqv,
          fun_equiv' := fun {n} f {x y} h ↦ match n, f with
            | 0, .one => c.refl 1 | 2, .meet => c.inf (h 0) (h 1)
            | 2, .join => c.sup (h 0) (h 1) | 2, .mul => c.mul (h 0) (h 1)
            | 2, .ldiv => c.ldiv (h 0) (h 1) | 2, .rdiv => c.rdiv (h 0) (h 1) }
      left_inv := fun _ ↦ VCongruence.ext fun _ _ ↦ Iff.rfl
      right_inv := fun _ ↦ ResiduatedCon.ext fun _ _ ↦ Iff.rfl, map_rel_iff' := Iff.rfl }

/-- Underlying relation of `flCongruenceOrderIsoResiduatedCon`. -/
@[simp] theorem flCongruenceOrderIsoResiduatedCon_rel_iff {A : Type w} [ResiduatedLattice A]
    (c : @VCongruence flLang residuatedLatticeVariety A (ResiduatedLattice.toFlStructure A))
    (x y : A) : (flCongruenceOrderIsoResiduatedCon A c).r x y ↔ c.1 x y := by rfl

/-- Compatibility of `deductiveFilterOrderIso` for `FL` with `residuatedConOrderIso` on any
residuated lattice `A`: they agree on underlying carrier subsets of `A`. -/
theorem deductiveFilterOrderIso_residuatedLattice_compat (P : Type w) [Infinite P]
    (A : Type w) [ResiduatedLattice A]
    (F : @DeductiveFilter flLang P (flEntails P) A (ResiduatedLattice.toFlStructure A)) (a : A) :
    a ∈ residuatedConOrderIso A (flCongruenceOrderIsoResiduatedCon A
      (@IsAlgebraizableWith.deductiveFilterOrderIso flLang residuatedLatticeVariety flEquivSys
        flDefEqs P (flEntails P) _ (isAlgebraizableWith_fl P) A
        (ResiduatedLattice.toFlStructure A) ⟨1⟩
        (ResiduatedLattice.models_residuatedLatticeVariety A) F)) ↔ a ∈ F := by
  let _ : flLang.Structure A := ResiduatedLattice.toFlStructure A
  let _ : Nonempty A := ⟨1⟩
  let hA := ResiduatedLattice.models_residuatedLatticeVariety A
  let iso := (isAlgebraizableWith_fl P).deductiveFilterOrderIso hA
  have hback : a ∈ F ↔ a ∈ iso.symm (iso F) := by rw [iso.symm_apply_apply]
  rw [hback, IsAlgebraizableWith.deductiveFilterOrderIso_symm_apply,
    IsAlgebraizableWith.mem_toDeductiveFilter_iff, satisfiesDefEqs_iff,
    residuatedConOrderIso_apply, ResiduatedCon.mem_toFilter_iff,
    flCongruenceOrderIsoResiduatedCon_rel_iff]
  simp only [flDefEqs, Finset.mem_singleton, forall_eq, flMeetTerm, flRealize_one, flRealize_bin,
    Term.realize_var]
  have h1 : Structure.funMap (L := flLang) (n := 0) FlConst.one finZeroElim =
      (iso F).1.quotMk (1 : A) := rfl
  have h2 : Structure.funMap (L := flLang) (n := 2) FlBinOp.meet
      ![(iso F).1.quotMk (1 : A), (iso F).1.quotMk a] = (iso F).1.quotMk (1 ⊓ a) := rfl
  rw [h1, h2, (iso F).1.quotMk_eq_iff, inf_comm]
  exact ⟨fun h ↦ (iso F).1.symm h, fun h ↦ (iso F).1.symm h⟩

/-- Exchange equation `x₀ * x₁ ≈ x₁ * x₀` over `flLang`. -/
def flExchangeEq : flLang.FinEquation :=
  ⟨2, flMulTerm (Term.var 0) (Term.var 1), flMulTerm (Term.var 1) (Term.var 0)⟩

/-- Integrality (weakening) equation `x₀ ∧ 1 ≈ x₀` over `flLang`. -/
def flWeakeningEq : flLang.FinEquation := ⟨1, flMeetTerm (Term.var 0) flOneTerm, Term.var 0⟩

/-- Contraction (square-increasing) equation `x₀ ∧ (x₀ * x₀) ≈ x₀` over `flLang`. -/
def flContractionEq : flLang.FinEquation :=
  ⟨1, flMeetTerm (Term.var 0) (flMulTerm (Term.var 0) (Term.var 0)), Term.var 0⟩

/-- The variety of commutative residuated lattices (`FL_e` algebras). -/
def flEVariety : flLang.Variety := ⟨insert flExchangeEq residuatedLatticeVariety.equations⟩

/-- The variety of commutative integral residuated lattices (`FL_{ew}` algebras). -/
def flEWVariety : flLang.Variety := ⟨insert flWeakeningEq flEVariety.equations⟩

/-- The variety of commutative contractive residuated lattices (`FL_{ec}` algebras). -/
def flECVariety : flLang.Variety := ⟨insert flContractionEq flEVariety.equations⟩

/-- Algebraic consequence relation of `FL_e` (Full Lambek with exchange). -/
def flEEntails (P : Type w) : SetFmlaRelation flLang P :=
  VarietyEntails.{0, 0, w} flEVariety flDefEqs

/-- Algebraic consequence relation of `FL_{ew}` (Full Lambek with exchange and weakening). -/
def flEWEntails (P : Type w) : SetFmlaRelation flLang P :=
  VarietyEntails.{0, 0, w} flEWVariety flDefEqs

/-- Algebraic consequence relation of `FL_{ec}` (Full Lambek with exchange and contraction). -/
def flECEntails (P : Type w) : SetFmlaRelation flLang P :=
  VarietyEntails.{0, 0, w} flECVariety flDefEqs

/-- Algebraizability of `FL_e` over commutative residuated lattices (`flEVariety`). -/
theorem isAlgebraizableWith_flE (P : Type w) :
    IsAlgebraizableWith.{0, 0, w} flEVariety flEquivSys flDefEqs (flEEntails P) :=
  (isAlgebraizableWith_fl P).of_models_imp fun _ _ hM e he ↦ hM e (Set.mem_insert_of_mem _ he)

/-- Algebraizability of `FL_{ew}` over commutative integral residuated lattices (`flEWVariety`). -/
theorem isAlgebraizableWith_flEW (P : Type w) :
    IsAlgebraizableWith.{0, 0, w} flEWVariety flEquivSys flDefEqs (flEWEntails P) :=
  (isAlgebraizableWith_flE P).of_models_imp fun _ _ hM e he ↦ hM e (Set.mem_insert_of_mem _ he)

/-- Algebraizability of `FL_{ec}` over commutative contractive residuated lattices. -/
theorem isAlgebraizableWith_flEC (P : Type w) :
    IsAlgebraizableWith.{0, 0, w} flECVariety flEquivSys flDefEqs (flECEntails P) :=
  (isAlgebraizableWith_flE P).of_models_imp fun _ _ hM e he ↦ hM e (Set.mem_insert_of_mem _ he)

/-- Every `CommResiduatedLattice A` models `flEVariety`. -/
theorem models_flEVariety_of_comm (A : Type*) [CommResiduatedLattice A] :
    @Variety.Models flLang flEVariety A (ResiduatedLattice.toFlStructure A) := by
  let _ : flLang.Structure A := ResiduatedLattice.toFlStructure A
  rintro e (rfl | he)
  · rw [satisfiesEquation_iff]; dsimp only [flExchangeEq]; intro v
    simp only [flMulTerm, flRealize_bin, Term.realize_var]; exact mul_comm _ _
  · exact ResiduatedLattice.models_residuatedLatticeVariety A e he

/-- Every integral `CommResiduatedLattice A` models `flEWVariety`. -/
theorem models_flEWVariety_of_integral (A : Type*) [CommResiduatedLattice A]
    [IsIntegralResiduated A] :
    @Variety.Models flLang flEWVariety A (ResiduatedLattice.toFlStructure A) := by
  let _ : flLang.Structure A := ResiduatedLattice.toFlStructure A
  rintro e (rfl | he)
  · rw [satisfiesEquation_iff]; dsimp only [flWeakeningEq]; intro v
    simp only [flMeetTerm, flRealize_bin, flRealize_one, Term.realize_var]
    exact inf_eq_left.mpr (IsIntegralResiduated.le_one _)
  · exact models_flEVariety_of_comm A e he

/-- Nontrivial non-idempotent residuated lattice witness for `FL` and `FL_e`:
`ULift.{w} ResiduatedLattice.IntRL` models both `residuatedLatticeVariety` and `flEVariety` with
`x * x ≠ x`. -/
theorem exists_nontrivial_nonIdempotent_fl_model :
    ∃ (M : Type w) (str : flLang.Structure M) (_ : Nontrivial M),
      @Variety.Models flLang residuatedLatticeVariety M str ∧
      @Variety.Models flLang flEVariety M str ∧
      ∃ x : M, @Structure.funMap flLang M str 2 .mul ![x, x] ≠ x := by
  let A := ULift.{w} ResiduatedLattice.IntRL
  let _ : ResiduatedLattice A :=
    { le := (·.down ≤ ·.down), lt := (·.down < ·.down), le_refl := fun a ↦ le_refl a.down,
      le_trans := fun _ _ _ ↦ le_trans, le_antisymm :=
        fun _ _ h₁ h₂ ↦ ULift.ext (le_antisymm h₁ h₂),
      lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge, sup := fun a b ↦ ⟨a.down ⊔ b.down⟩,
      le_sup_left := fun a b ↦ @le_sup_left _ _ a.down b.down,
      le_sup_right := fun a b ↦ @le_sup_right _ _ a.down b.down, sup_le := fun _ _ _ ↦ sup_le,
      inf := fun a b ↦ ⟨a.down ⊓ b.down⟩, inf_le_left := fun a b ↦ @inf_le_left _ _ a.down b.down,
      inf_le_right := fun a b ↦ @inf_le_right _ _ a.down b.down, le_inf := fun _ _ _ ↦ le_inf,
      mul := fun a b ↦ ⟨a.down * b.down⟩, mul_assoc := fun a b c ↦ ULift.ext (mul_assoc _ _ _),
      one := ⟨1⟩, one_mul := fun a ↦ ULift.ext (one_mul a.down),
      mul_one := fun a ↦ ULift.ext (mul_one a.down),
      ldiv := fun a b ↦ ⟨ResiduatedLatticeOps.ldiv a.down b.down⟩,
      rdiv := fun a b ↦ ⟨ResiduatedLatticeOps.rdiv a.down b.down⟩,
      mul_le_iff_le_rdiv := fun a b c ↦ ResiduatedLattice.mul_le_iff_le_rdiv a.down b.down c.down,
      mul_le_iff_le_ldiv := fun a b c ↦ ResiduatedLattice.mul_le_iff_le_ldiv a.down b.down c.down }
  have hflE : @Variety.Models flLang flEVariety A (ResiduatedLattice.toFlStructure A) := by
    let _ : flLang.Structure A := ResiduatedLattice.toFlStructure A
    rintro e (rfl | he)
    · rw [satisfiesEquation_iff]; dsimp only [flExchangeEq]; intro v
      simp only [flMulTerm, flRealize_bin, Term.realize_var]
      exact ULift.ext (ResiduatedLattice.IntRL.ext (Int.add_comm _ _))
    · exact ResiduatedLattice.models_residuatedLatticeVariety A e he
  refine ⟨A, ResiduatedLattice.toFlStructure A,
    ⟨⟨⟨⟨0⟩⟩, ⟨⟨1⟩⟩, fun h ↦ by have hv : (0 : ℤ) = 1 := congrArg (·.down.val) h; omega⟩⟩,
    ResiduatedLattice.models_residuatedLatticeVariety A, hflE, ⟨⟨1⟩⟩,
    fun h ↦ by have hv : (1 : ℤ) + 1 = 1 := congrArg (·.down.val) h; omega⟩

/-- Nontrivial model witness for `FL_{ew}` and `FL_{ec}`: the Boolean residuated lattice
`ULift.{w} Bool` models both `flEWVariety` and `flECVariety`. -/
theorem exists_nontrivial_flEW_model :
    ∃ (M : Type w) (str : flLang.Structure M) (_ : Nontrivial M),
      @Variety.Models flLang flEWVariety M str ∧ @Variety.Models flLang flECVariety M str := by
  let H := ULift.{w} Bool
  let _ : HeytingAlgebra H := Equiv.heytingAlgebra (Equiv.ulift : H ≃ Bool)
  let _ : CommResiduatedLattice H := HeytingAlgebra.toCommResiduatedLattice H
  have hInt : IsIntegralResiduated H := ⟨fun x ↦ show x ≤ (⊤ : H) from le_top⟩
  let _ : flLang.Structure H := ResiduatedLattice.toFlStructure H
  refine ⟨H, ResiduatedLattice.toFlStructure H,
    ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg ULift.down h)⟩⟩,
    @models_flEWVariety_of_integral H _ hInt, ?_⟩
  rintro e (rfl | he)
  · rw [satisfiesEquation_iff]; dsimp only [flContractionEq]; intro v
    simp only [flMeetTerm, flMulTerm, flRealize_bin, Term.realize_var]
    change v 0 ⊓ (v 0 * v 0) = v 0
    have hmul : ∀ a b : H, a * b = a ⊓ b := HeytingAlgebra.toCommResiduatedLattice_mul
    rw [hmul, inf_idem, inf_idem]
  · exact models_flEVariety_of_comm H e he

/-! ### Algebraizability of Normal Modal Logic `K` -/

/-- Nullary constant symbols `⊥` and `⊤` of `modalLang`. -/
inductive ModalConst : Type | bot | top deriving DecidableEq

/-- Unary connective symbols `¬` and `□` of `modalLang`. -/
inductive ModalUnOp : Type | neg | box deriving DecidableEq

/-- Binary connective symbols `∧` and `∨` of `modalLang`. -/
inductive ModalBinOp : Type | meet | join deriving DecidableEq

/-- Algebraic first-order signature `(⊥, ⊤, ¬, □, ∧, ∨)` of normal modal logic `K`. -/
@[expose, reducible] def modalLang : FirstOrder.Language.{0, 0} where
  Functions | 0 => ModalConst | 1 => ModalUnOp | 2 => ModalBinOp | _ => Empty
  Relations _ := Empty

/-- Decidable equality on function symbols of `modalLang` in every arity `n`. -/
instance instDecidableEqModalFunctions : ∀ n : ℕ, DecidableEq (modalLang.Functions n)
  | 0 => inferInstanceAs (DecidableEq ModalConst) | 1 => inferInstanceAs (DecidableEq ModalUnOp)
  | 2 => inferInstanceAs (DecidableEq ModalBinOp) | _ + 3 => inferInstanceAs (DecidableEq Empty)

/-- Syntactic falsum term `⊥` in `modalLang.Term α`. -/
@[expose] def modalBotTerm {α : Type*} : modalLang.Term α :=
  .func (L := modalLang) (l := 0) .bot finZeroElim

/-- Syntactic verum term `⊤` in `modalLang.Term α`. -/
@[expose] def modalTopTerm {α : Type*} : modalLang.Term α :=
  .func (L := modalLang) (l := 0) .top finZeroElim

/-- Syntactic negation term `¬s` in `modalLang.Term α`. -/
@[expose] def modalNegTerm {α : Type*} (s : modalLang.Term α) : modalLang.Term α :=
  .func (L := modalLang) (l := 1) .neg ![s]

/-- Syntactic box term `□s` in `modalLang.Term α`. -/
@[expose] def modalBoxTerm {α : Type*} (s : modalLang.Term α) : modalLang.Term α :=
  .func (L := modalLang) (l := 1) .box ![s]

/-- Syntactic conjunction term `s ∧ t` in `modalLang.Term α`. -/
@[expose] def modalMeetTerm {α : Type*} (s t : modalLang.Term α) : modalLang.Term α :=
  .func (L := modalLang) (l := 2) .meet ![s, t]

/-- Syntactic disjunction term `s ∨ t` in `modalLang.Term α`. -/
@[expose] def modalJoinTerm {α : Type*} (s t : modalLang.Term α) : modalLang.Term α :=
  .func (L := modalLang) (l := 2) .join ![s, t]

/-- Derived material implication term `s → t := ¬s ∨ t` in `modalLang.Term α`. -/
@[expose] def modalImpTerm {α : Type*} (s t : modalLang.Term α) : modalLang.Term α :=
  modalJoinTerm (modalNegTerm s) t

private theorem modalRealize_bot {α M : Type*} [modalLang.Structure M] (v : α → M) :
    (modalBotTerm : modalLang.Term α).realize v =
      Structure.funMap (L := modalLang) (n := 0) ModalConst.bot finZeroElim := by
  simp only [modalBotTerm, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)

private theorem modalRealize_top {α M : Type*} [modalLang.Structure M] (v : α → M) :
    (modalTopTerm : modalLang.Term α).realize v =
      Structure.funMap (L := modalLang) (n := 0) ModalConst.top finZeroElim := by
  simp only [modalTopTerm, Term.realize_func]; exact congrArg _ (Subsingleton.elim _ _)

private theorem modalRealize_un {α M : Type*} [modalLang.Structure M] (op : ModalUnOp)
    (s : modalLang.Term α) (v : α → M) :
    (Term.func (L := modalLang) (l := 1) op ![s]).realize v =
      Structure.funMap (L := modalLang) (n := 1) op ![s.realize v] := by
  simp only [Term.realize_func]; refine congrArg _ (funext fun i ↦ ?_); fin_cases i; rfl

private theorem modalRealize_bin {α M : Type*} [modalLang.Structure M] (op : ModalBinOp)
    (s t : modalLang.Term α) (v : α → M) :
    (Term.func (L := modalLang) (l := 2) op ![s, t]).realize v =
      Structure.funMap (L := modalLang) (n := 2) op ![s.realize v, t.realize v] := by
  simp only [Term.realize_func]; refine congrArg _ (funext fun i ↦ ?_); fin_cases i <;> rfl

private inductive ModalAx : Type
  | meetAssoc | meetComm | meetIdem | joinAssoc | joinComm | joinIdem | meetJoinAbsorb
  | joinMeetAbsorb | meetJoinDistrib | botMeet | topMeet | negMeet | negJoin | boxTop | boxMeet

private def ModalAx.eq : ModalAx → modalLang.FinEquation
  | .meetAssoc => ⟨3, modalMeetTerm (modalMeetTerm (.var 0) (.var 1)) (.var 2),
      modalMeetTerm (.var 0) (modalMeetTerm (.var 1) (.var 2))⟩
  | .meetComm => ⟨2, modalMeetTerm (.var 0) (.var 1), modalMeetTerm (.var 1) (.var 0)⟩
  | .meetIdem => ⟨1, modalMeetTerm (.var 0) (.var 0), .var 0⟩
  | .joinAssoc => ⟨3, modalJoinTerm (modalJoinTerm (.var 0) (.var 1)) (.var 2),
      modalJoinTerm (.var 0) (modalJoinTerm (.var 1) (.var 2))⟩
  | .joinComm => ⟨2, modalJoinTerm (.var 0) (.var 1), modalJoinTerm (.var 1) (.var 0)⟩
  | .joinIdem => ⟨1, modalJoinTerm (.var 0) (.var 0), .var 0⟩
  | .meetJoinAbsorb => ⟨2, modalMeetTerm (.var 0) (modalJoinTerm (.var 0) (.var 1)), .var 0⟩
  | .joinMeetAbsorb => ⟨2, modalJoinTerm (.var 0) (modalMeetTerm (.var 0) (.var 1)), .var 0⟩
  | .meetJoinDistrib => ⟨3, modalMeetTerm (.var 0) (modalJoinTerm (.var 1) (.var 2)),
      modalJoinTerm (modalMeetTerm (.var 0) (.var 1)) (modalMeetTerm (.var 0) (.var 2))⟩
  | .botMeet => ⟨1, modalMeetTerm modalBotTerm (.var 0), modalBotTerm⟩
  | .topMeet => ⟨1, modalMeetTerm modalTopTerm (.var 0), .var 0⟩
  | .negMeet => ⟨1, modalMeetTerm (.var 0) (modalNegTerm (.var 0)), modalBotTerm⟩
  | .negJoin => ⟨1, modalJoinTerm (.var 0) (modalNegTerm (.var 0)), modalTopTerm⟩
  | .boxTop => ⟨0, modalBoxTerm modalTopTerm, modalTopTerm⟩
  | .boxMeet => ⟨2, modalBoxTerm (modalMeetTerm (.var 0) (.var 1)),
      modalMeetTerm (modalBoxTerm (.var 0)) (modalBoxTerm (.var 1))⟩

/-- The equational variety of modal algebras over `modalLang`. -/
def modalVariety : modalLang.Variety := ⟨Set.range ModalAx.eq⟩

/-- Equivalence system `Δ = {¬x₀ ∨ x₁, ¬x₁ ∨ x₀}` for normal modal logic `K`. -/
@[expose] def modalEquivSys : Finset (modalLang.Term (Fin 2)) :=
  {modalImpTerm (Term.var 0) (Term.var 1), modalImpTerm (Term.var 1) (Term.var 0)}

/-- Defining equation set `E = {(x, ⊤)}` for normal modal logic `K`. -/
@[expose] def modalDefEqs : Finset (modalLang.Term Unit × modalLang.Term Unit) :=
  {(Term.var (), modalTopTerm)}

/-- Algebraic consequence relation of normal modal logic `K` over `modalVariety`. -/
def modalKEntails (P : Type w) : SetFmlaRelation modalLang P :=
  VarietyEntails.{0, 0, w} modalVariety modalDefEqs

/-- Definitional equality for `MatrixLogic.modalKEntails`. -/
theorem modalKEntails_def (P : Type w) :
    modalKEntails P = VarietyEntails.{0, 0, w} modalVariety modalDefEqs := by rfl

/-- **Algebraizability of Normal Modal Logic `K`**: `modalKEntails P` is Blok–Pigozzi
algebraizable over `modalVariety` with `Δ = {¬x₀ ∨ x₁, ¬x₁ ∨ x₀}` and `E = {(x, ⊤)}`. -/
theorem isAlgebraizableWith_modalK (P : Type w) :
    IsAlgebraizableWith.{0, 0, w} modalVariety modalEquivSys modalDefEqs (modalKEntails P) := by
  rw [modalKEntails_def]
  refine isAlgebraizableWith_singleton_defEq (Term.var ()) modalTopTerm fun M _ _ hM a b ↦ ?_
  simp only [modalEquivSys, modalImpTerm, modalJoinTerm, modalNegTerm, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, satisfiesDefEqs_iff, modalRealize_top,
    modalRealize_bin, modalRealize_un, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let botM : M := Structure.funMap (L := modalLang) (n := 0) .bot finZeroElim
  let topM : M := Structure.funMap (L := modalLang) (n := 0) .top finZeroElim
  let negM (x : M) : M := Structure.funMap (L := modalLang) (n := 1) .neg ![x]
  let meetM (x y : M) : M := Structure.funMap (L := modalLang) (n := 2) .meet ![x, y]
  let joinM (x y : M) : M := Structure.funMap (L := modalLang) (n := 2) .join ![x, y]
  have hax : ∀ ax : ModalAx, SatisfiesEquation M ax.eq.2.1 ax.eq.2.2 := fun ax ↦ hM ax.eq ⟨ax, rfl⟩
  have hmeet_assoc : ∀ x y z : M, meetM (meetM x y) z = meetM x (meetM y z) := fun x y z ↦ by
    have h := satisfiesEquation_iff.mp (hax .meetAssoc) ![x, y, z]
    simp only [ModalAx.eq, modalMeetTerm, modalRealize_bin, Term.realize_var] at h; exact h
  have hmeet_comm : ∀ x y : M, meetM x y = meetM y x := fun x y ↦ by
    have h := satisfiesEquation_iff.mp (hax .meetComm) ![x, y]
    simp only [ModalAx.eq, modalMeetTerm, modalRealize_bin, Term.realize_var] at h; exact h
  have hjoin_comm : ∀ x y : M, joinM x y = joinM y x := fun x y ↦ by
    have h := satisfiesEquation_iff.mp (hax .joinComm) ![x, y]
    simp only [ModalAx.eq, modalJoinTerm, modalRealize_bin, Term.realize_var] at h; exact h
  have hjoin_idem : ∀ x : M, joinM x x = x := fun x ↦ by
    have h := satisfiesEquation_iff.mp (hax .joinIdem) ![x]
    simp only [ModalAx.eq, modalJoinTerm, modalRealize_bin, Term.realize_var] at h; exact h
  have hdistrib : ∀ x y z : M, meetM x (joinM y z) = joinM (meetM x y) (meetM x z) := fun x y z ↦ by
    have h := satisfiesEquation_iff.mp (hax .meetJoinDistrib) ![x, y, z]
    simp only [ModalAx.eq, modalMeetTerm, modalJoinTerm, modalRealize_bin, Term.realize_var] at h
    exact h
  have hbot : ∀ x : M, meetM botM x = botM := fun x ↦ by
    have h := satisfiesEquation_iff.mp (hax .botMeet) ![x]
    simp only [ModalAx.eq, modalMeetTerm, modalRealize_bin, modalRealize_bot, Term.realize_var] at h
    exact h
  have htop : ∀ x : M, meetM topM x = x := fun x ↦ by
    have h := satisfiesEquation_iff.mp (hax .topMeet) ![x]
    simp only [ModalAx.eq, modalMeetTerm, modalRealize_bin, modalRealize_top, Term.realize_var] at h
    exact h
  have hneg_meet : ∀ x : M, meetM x (negM x) = botM := fun x ↦ by
    have h := satisfiesEquation_iff.mp (hax .negMeet) ![x]
    simp only [ModalAx.eq, modalMeetTerm, modalNegTerm, modalRealize_bin, modalRealize_un,
      modalRealize_bot, Term.realize_var] at h; exact h
  have hneg_join : ∀ x : M, joinM x (negM x) = topM := fun x ↦ by
    have h := satisfiesEquation_iff.mp (hax .negJoin) ![x]
    simp only [ModalAx.eq, modalJoinTerm, modalNegTerm, modalRealize_bin, modalRealize_un,
      modalRealize_top, Term.realize_var] at h; exact h
  have habsorb : ∀ x y : M, joinM x (meetM x y) = x := fun x y ↦ by
    have h := satisfiesEquation_iff.mp (hax .joinMeetAbsorb) ![x, y]
    simp only [ModalAx.eq, modalJoinTerm, modalMeetTerm, modalRealize_bin, Term.realize_var] at h
    exact h
  have hle_of_imp : ∀ x y : M, joinM (negM x) y = topM → meetM x y = x := fun x y hxy ↦ by
    have hzero : meetM (meetM x (negM y)) (joinM (negM x) y) = botM := by
      rw [hdistrib]
      have h1 : meetM (meetM x (negM y)) (negM x) = botM := by
        rw [hmeet_comm x (negM y), hmeet_assoc, hneg_meet x, hmeet_comm, hbot]
      have h2 : meetM (meetM x (negM y)) y = botM := by
        rw [hmeet_assoc, hmeet_comm (negM y) y, hneg_meet y, hmeet_comm, hbot]
      rw [h1, h2, hjoin_idem]
    rw [hxy, hmeet_comm _ topM, htop] at hzero
    calc meetM x y = joinM (meetM x y) (meetM (meetM x y) (negM (meetM x y))) := (habsorb _ _).symm
      _ = joinM (meetM x y) botM := by rw [hneg_meet]
      _ = joinM (meetM x y) (meetM x (negM y)) := by rw [hzero]
      _ = meetM x (joinM y (negM y)) := (hdistrib _ _ _).symm
      _ = meetM x topM := by rw [hneg_join y]
      _ = meetM topM x := hmeet_comm _ _
      _ = x := htop x
  refine ⟨fun h ↦ h ▸ ?_, fun ⟨hab, hba⟩ ↦ ?_⟩
  · have hself : joinM (negM a) a = topM := by rw [hjoin_comm, hneg_join]
    exact ⟨hself, hself⟩
  · change joinM (negM a) b = topM at hab; change joinM (negM b) a = topM at hba
    calc a = meetM a b := (hle_of_imp a b hab).symm
      _ = meetM b a := hmeet_comm a b
      _ = b := hle_of_imp b a hba

@[instance_reducible]
private def modalModel4Struct : modalLang.Structure (ULift.{w} (Bool × Bool)) where
  funMap {n} f x :=
    match n, f with
    | 0, .bot => ULift.up (false, false) | 0, .top => ULift.up (true, true)
    | 1, .neg => ULift.up (!(x 0).down.1, !(x 0).down.2)
    | 1, .box => ULift.up ((x 0).down.1 && (x 0).down.2, (x 0).down.2)
    | 2, .meet => ULift.up ((x 0).down.1 && (x 1).down.1, (x 0).down.2 && (x 1).down.2)
    | 2, .join => ULift.up ((x 0).down.1 || (x 1).down.1, (x 0).down.2 || (x 1).down.2)
  RelMap _ _ := False

/-- Nontrivial modal algebra witness for `K`: the 4-element Kripke frame algebra
`ULift.{w} (Bool × Bool)` with `□(p, q) = (p && q, q)` models `modalVariety` and has a nontrivial
necessity operator (`□(true, false) ≠ (true, false)` and `□(true, false) ≠ ⊤`). -/
theorem exists_nontrivial_modalK_model :
    ∃ (M : Type w) (str : modalLang.Structure M) (_ : Nontrivial M),
      @Variety.Models modalLang modalVariety M str ∧
      ∃ x : M,
        @Structure.funMap modalLang M str 1 .box ![x] ≠ x ∧
          @Structure.funMap modalLang M str 1 .box ![x] ≠
            @Structure.funMap modalLang M str 0 .top finZeroElim := by
  let _ : modalLang.Structure (ULift.{w} (Bool × Bool)) := modalModel4Struct
  have hmod : @Variety.Models modalLang modalVariety (ULift.{w} (Bool × Bool))
      modalModel4Struct := by
    rintro _ ⟨ax, rfl⟩; rw [satisfiesEquation_iff]
    cases ax <;> dsimp only [ModalAx.eq] <;> intro v <;>
      simp only [modalMeetTerm, modalJoinTerm, modalNegTerm, modalBoxTerm,
        modalRealize_bin, modalRealize_un, modalRealize_bot, modalRealize_top, Term.realize_var]
    all_goals first
      | rfl
      | (generalize v 0 = x; rcases x with ⟨⟨a, b⟩⟩; cases a <;> cases b <;> rfl)
      | (generalize v 0 = x; generalize v 1 = y; rcases x with ⟨⟨a, b⟩⟩; rcases y with ⟨⟨c, d⟩⟩
         cases a <;> cases b <;> cases c <;> cases d <;> rfl)
  refine ⟨ULift.{w} (Bool × Bool), modalModel4Struct,
    ⟨⟨ULift.up (false, false), ULift.up (true, true),
      fun h ↦ Bool.false_ne_true (congrArg (fun z : ULift.{w} (Bool × Bool) ↦ z.down.1) h)⟩⟩,
    hmod, ULift.up (true, false),
    ⟨fun h ↦ Bool.false_ne_true (congrArg (fun z : ULift.{w} (Bool × Bool) ↦ z.down.1) h),
      fun h ↦ Bool.false_ne_true (congrArg (fun z : ULift.{w} (Bool × Bool) ↦ z.down.2) h)⟩⟩

end MatrixLogic
