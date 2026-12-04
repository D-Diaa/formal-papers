/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RingTheory.MvPolynomial.Cartier
public import PaperLib.AlgebraicGeometry.TangentPositivity.ExteriorDeriv

/-!
# Explicit Polynomial Cartier Strong Deformation Retraction

On `P = MvPolynomial (Fin n) k` over a prime field `k` of characteristic `p`, this module
constructs the explicit `P`-linear strong deformation retraction
`(cartierInvP, cartierProjP, cartierHomotopyP)` between `zeroDiffOmegaComplex k P` and
`frobDeRhamComplex p k P` using `MvPolynomial.cartier` and the minimum bad-index homotopy.
-/

public section

open scoped ExteriorAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

/-- Shorthand for the `n`-variable polynomial ring `k[X_0, ..., X_{n-1}]`. -/
abbrev PolyRing (k : Type u) [CommSemiring k] (n : ℕ) : Type u := MvPolynomial (Fin n) k

section CartierPoly

variable (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k] [CharP k p]
  (hk : ∀ c : k, c ^ p = c) (n : ℕ)

include hk in
private lemma expand_eq_frobenius_poly (f : PolyRing k n) :
    MvPolynomial.expand p f = f ^ p := by
  have _ : CharP (PolyRing k n) p := inferInstance
  induction f using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.expand_C, ← MvPolynomial.C_pow, hk c]
  | add f₁ f₂ h₁ h₂ => rw [map_add, add_pow_char, h₁, h₂]
  | mul_X f i hf => rw [map_mul, MvPolynomial.expand_X, mul_pow, hf]

include hk in
private lemma frobMod_poly_smul (g f : PolyRing k n) :
    (g • (FrobMod.mk (p := p) (k := k) (A := PolyRing k n) f)).val =
      MvPolynomial.expand p g * f := by
  rw [FrobMod.smul_val, FrobMod.val_mk, smul_eq_mul, expand_eq_frobenius_poly p k hk n g]

/-- Exponent vector `Fin n → Fin p` converted to `Fin n →₀ ℕ`. -/
private def expToFinsupp (β : Fin n → Fin p) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1

omit hp in
private lemma expToFinsupp_apply (β : Fin n → Fin p) (i : Fin n) :
    expToFinsupp p n β i = (β i).1 := rfl

omit hp in
private lemma expToFinsupp_lt (β : Fin n → Fin p) (i : Fin n) :
    expToFinsupp p n β i < p := (β i).2

/-- Monomial `X ^ β` in `k[X_0, ..., X_{n-1}]` for a residue exponent `β : Fin n → Fin p`. -/
private def polyBasisMonom (β : Fin n → Fin p) : PolyRing k n :=
  MvPolynomial.monomial (expToFinsupp p n β) 1

omit [CharP k p] in
private lemma sum_polyBasisMonom_cartier (f : PolyRing k n) :
    ∑ β : Fin n → Fin p,
      MvPolynomial.expand p (MvPolynomial.cartier k p (expToFinsupp p n β) f) *
        polyBasisMonom p k n β = f := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hsum := MvPolynomial.sum_monomial_mul_expand_cartier (n := p) (σ := Fin n) (R := k) f
  conv_rhs => rw [← hsum]
  refine Fintype.sum_equiv Finsupp.equivFunOnFinite.symm _ _ fun β ↦ ?_
  have heq : (Finsupp.equivFunOnFinite.symm β).mapRange Fin.val (Fin.val_zero p) =
      expToFinsupp p n β := by
    ext i; rfl
  rw [heq, mul_comm]; rfl

omit hp [CharP k p] in
private lemma cartier_polyBasisMonom [NeZero p] (β γ : Fin n → Fin p) :
    MvPolynomial.cartier k p (expToFinsupp p n β) (polyBasisMonom p k n γ) =
      if γ = β then 1 else 0 := by
  have h0 : polyBasisMonom p k n γ =
      MvPolynomial.monomial (p • (0 : Fin n →₀ ℕ) + expToFinsupp p n γ) (1 : k) := by
    simp [polyBasisMonom]
  rw [h0, TauCeti.MvPolynomial.cartier_monomial_nsmul_add (expToFinsupp_lt p n β)
    (expToFinsupp_lt p n γ)]
  by_cases h : γ = β
  · subst h; simp [MvPolynomial.monomial_zero']
  · have hne : expToFinsupp p n γ ≠ expToFinsupp p n β := fun heq ↦ h <| funext fun i ↦
      Fin.ext (congrArg (fun f : Fin n →₀ ℕ ↦ f i) heq)
    simp [h, hne]

/-- The standard `P`-basis `dX_s` of `⋀[P]^q Ω[P⁄k]`. -/
def polyOmegaBasis (q : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) q) (PolyRing k n)
      (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k]) :=
  (KaehlerDifferential.mvPolynomialBasis k (Fin n)).exteriorPower q

lemma polyOmegaBasis_apply (q : ℕ) (s : Set.powersetCard (Fin n) q) :
    polyOmegaBasis k n q s =
      exteriorPower.ιMulti_family (PolyRing k n) q
        (KaehlerDifferential.mvPolynomialBasis k (Fin n)) s :=
  exteriorPower.basis_apply (PolyRing k n) q
    (KaehlerDifferential.mvPolynomialBasis k (Fin n)) s

/-- Combined `P`-basis `e(β, s) = X^β dX_s` of `FrobMod p k P (⋀[P]^q Ω[P⁄k])`. -/
private def frobPolyOmegaBasis (q : ℕ) :
    Module.Basis ((Fin n → Fin p) × Set.powersetCard (Fin n) q) (PolyRing k n)
      (FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k])) := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let bΩ := polyOmegaBasis k n q
  refine Module.Basis.ofRepr
    { toFun x := Finsupp.equivFunOnFinite.symm fun βs ↦
        MvPolynomial.cartier k p (expToFinsupp p n βs.1) (bΩ.repr x.val βs.2)
      map_add' x y := by
        apply Finsupp.ext; rintro ⟨β, s⟩
        change MvPolynomial.cartier k p (expToFinsupp p n β) (bΩ.repr (x + y).val s) =
          MvPolynomial.cartier k p (expToFinsupp p n β) (bΩ.repr x.val s) +
            MvPolynomial.cartier k p (expToFinsupp p n β) (bΩ.repr y.val s)
        simp only [FrobMod.add_val, map_add, Finsupp.coe_add, Pi.add_apply]
      map_smul' g x := by
        apply Finsupp.ext; rintro ⟨β, s⟩
        change MvPolynomial.cartier k p (expToFinsupp p n β) (bΩ.repr (g • x).val s) =
          g * MvPolynomial.cartier k p (expToFinsupp p n β) (bΩ.repr x.val s)
        rw [FrobMod.smul_val, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          ← expand_eq_frobenius_poly p k hk n g]
        exact MvPolynomial.cartier_expand_mul (expToFinsupp_lt p n β) g _
      invFun c := FrobMod.mk (∑ βs : (Fin n → Fin p) × Set.powersetCard (Fin n) q,
        (MvPolynomial.expand p (c βs) * polyBasisMonom p k n βs.1) • bΩ βs.2)
      left_inv x := by
        apply FrobMod.ext
        change ∑ βs : (Fin n → Fin p) × Set.powersetCard (Fin n) q,
          (MvPolynomial.expand p (MvPolynomial.cartier k p (expToFinsupp p n βs.1)
            (bΩ.repr x.val βs.2)) * polyBasisMonom p k n βs.1) • bΩ βs.2 = x.val
        rw [Fintype.sum_prod_type_right]
        conv_rhs => rw [← bΩ.sum_repr x.val]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only
        rw [← Finset.sum_smul, sum_polyBasisMonom_cartier p k n]
      right_inv c := by
        apply Finsupp.ext; rintro ⟨β, s⟩
        change MvPolynomial.cartier k p (expToFinsupp p n β)
          (bΩ.repr (∑ γt, (MvPolynomial.expand p (c γt) *
            polyBasisMonom p k n γt.1) • bΩ γt.2) s) = c (β, s)
        rw [map_sum, Finset.sum_apply', map_sum, Finset.sum_eq_single (β, s)]
        · rw [map_smul, bΩ.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
            mul_one, MvPolynomial.cartier_expand_mul (expToFinsupp_lt p n β),
            cartier_polyBasisMonom]
          dsimp only
          simp only [↓reduceIte, mul_one]
        · rintro ⟨γ, t⟩ _ hne
          rw [map_smul, bΩ.repr_self, Finsupp.smul_apply, smul_eq_mul]
          by_cases ht : t = s
          · subst ht
            have hγ : γ ≠ β := fun h ↦ hne (Prod.ext h rfl)
            rw [Finsupp.single_eq_same, mul_one,
              MvPolynomial.cartier_expand_mul (expToFinsupp_lt p n β),
              cartier_polyBasisMonom, ite_eq_right (fun h ↦ absurd h hγ), mul_zero]
          · rw [Finsupp.single_eq_of_ne (Ne.symm ht), mul_zero, map_zero]
        · intro h; exact absurd (Finset.mem_univ (β, s)) h }

private lemma frobPolyOmegaBasis_apply (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) q) :
    (frobPolyOmegaBasis p k hk n q (β, s)).val =
      polyBasisMonom p k n β • polyOmegaBasis k n q s := by
  change ∑ γt, (MvPolynomial.expand p (Finsupp.single (β, s) (1 : PolyRing k n) γt) *
    polyBasisMonom p k n γt.1) • polyOmegaBasis k n q γt.2 = _
  rw [Finset.sum_eq_single (β, s)]
  · simp [Finsupp.single_eq_same]
  · intro γt _ hne
    rw [Finsupp.single_eq_of_ne hne, map_zero, zero_mul, zero_smul]
  · intro h; exact absurd (Finset.mem_univ (β, s)) h

/-- Sign `(-1) ^ #{i ∈ s : i < j}` for inserting `j` into a finite set `s : Finset (Fin n)`. -/
private def insertSign {n : ℕ} (j : Fin n) (s : Finset (Fin n)) : ℤ :=
  (-1 : ℤ) ^ (s.filter (· < j)).card

private lemma insertSign_mul_self {n : ℕ} (j : Fin n) (s : Finset (Fin n)) :
    insertSign j s * insertSign j s = 1 := by
  rw [insertSign, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma insertSign_erase_comm {n : ℕ} {r j : Fin n} (hrj : r < j)
    {s : Finset (Fin n)} (hr : r ∈ s) :
    insertSign r s * insertSign j (s.erase r) +
      insertSign j s * insertSign r (insert j s) = 0 := by
  have h1 : ((s.erase r).filter (· < j)).card + 1 = (s.filter (· < j)).card := by
    have hmem : r ∈ s.filter (· < j) := Finset.mem_filter.mpr ⟨hr, hrj⟩
    have heq : (s.erase r).filter (· < j) = (s.filter (· < j)).erase r := by
      ext i; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [heq, Finset.card_erase_add_one hmem]
  have h2 : ((insert j s).filter (· < r)).card = (s.filter (· < r)).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hi, hir⟩
      · exact absurd (hrj.trans hir) (lt_irrefl _)
      · exact ⟨hi, hir⟩
    · rintro ⟨hi, hir⟩; exact ⟨Or.inr hi, hir⟩
  simp only [insertSign, h2, ← h1, pow_succ]
  ring

/-- Wedging `ι (v j)` on the left with `ιMulti_family v s` for `j ∉ s` produces
`insertSign j s.val • ιMulti_family v ⟨insert j s.val, _⟩`. -/
private lemma ι_mul_ιMulti_family_insert {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n q : ℕ} (v : Fin n → M) (j : Fin n) (s : Set.powersetCard (Fin n) q) (hj : j ∉ s.val) :
    let s' : Set.powersetCard (Fin n) (q + 1) :=
      ⟨insert j s.val, by
        change (insert j s.val).card = q + 1; rw [Finset.card_insert_of_notMem hj, s.2]⟩
    ExteriorAlgebra.ι R (v j) * ExteriorAlgebra.ιMulti_family R q v s =
      insertSign j s.val • ExteriorAlgebra.ιMulti_family R (q + 1) v s' := by
  intro s'
  let e : Fin q ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s
  let e' : Fin (q + 1) ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s'
  let k : Fin (q + 1) :=
    ⟨(s.val.filter (· < j)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans s.2.le)⟩
  have hrange_e : Set.range e = (s.val : Set (Fin n)) := by
    ext i; exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i
  have hrange_e' : Set.range e' = (s'.val : Set (Fin n)) := by
    ext i; exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s' i
  have hk_lt : ∀ m : Fin q, e m < j ↔ m.castSucc < k := by
    intro m
    have hcard_lt : (Finset.univ.filter fun a : Fin q ↦ a < m).card = m.1 := by
      have hbi : (Finset.univ.filter fun a : Fin q ↦ a < m).card = (Finset.range m.1).card :=
        Finset.card_nbij (fun a ↦ a.1)
          (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans m.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
      simpa using hbi
    have hcard_s : (s.val.filter (· < j)).card =
        (Finset.univ.filter fun a : Fin q ↦ e a < j).card := by
      refine Finset.card_nbij' (fun x ↦ if hx : ∃ a, e a = x then hx.choose else m)
        (fun a ↦ e a) ?_ ?_ ?_ ?_
      · intro x hx
        have hxr : ∃ a, e a = x :=
          Set.mem_range.mp (hrange_e.symm ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true hxr)]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hxr.choose_spec.symm ▸ (Finset.mem_filter.mp hx).2⟩
      · intro a ha
        have has : e a ∈ (s.val : Set (Fin n)) := hrange_e ▸ Set.mem_range_self a
        exact Finset.mem_filter.mpr ⟨has, (Finset.mem_filter.mp ha).2⟩
      · intro x hx
        have hxr : ∃ a, e a = x :=
          Set.mem_range.mp (hrange_e.symm ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true hxr)]
        exact hxr.choose_spec
      · intro a _
        have hxr : ∃ b, e b = e a := ⟨a, rfl⟩
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true hxr)]
        exact e.injective hxr.choose_spec
    change e m < j ↔ m.1 < (s.val.filter (· < j)).card
    rw [hcard_s]
    constructor
    · intro hlt
      have hsub : (Finset.univ.filter fun a : Fin q ↦ a < m) ⊂
          (Finset.univ.filter fun a : Fin q ↦ e a < j) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩
        · intro a ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (e.strictMono (Finset.mem_filter.mp ha).2).trans hlt⟩
      rw [← hcard_lt]; exact Finset.card_lt_card hsub
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : (Finset.univ.filter fun a : Fin q ↦ e a < j) ⊆
          (Finset.univ.filter fun a : Fin q ↦ a < m) := by
        intro a ha
        have hea : e a < e m := (Finset.mem_filter.mp ha).2.trans_le hge
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.lt_iff_lt.mp hea⟩
      have hle := Finset.card_le_card hsub
      rw [hcard_lt] at hle; omega
  let f' : Fin (q + 1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (Fin.insertNth (α := fun _ ↦ Fin n) k j e) (by
      intro a b hab
      rcases eq_or_ne a k with rfl | ha <;> rcases eq_or_ne b k with rfl | hb
      · exact absurd hab (lt_irrefl _)
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hb
        rw [Fin.insertNth_apply_same (α := fun _ ↦ Fin n),
          Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n)]
        have hge : k ≤ m.castSucc := (Fin.lt_succAbove_iff_le_castSucc k m).mp hab
        have hnotlt : ¬ (e m < j) := by rw [hk_lt]; exact not_lt_of_ge hge
        have hne : e m ≠ j := fun heq ↦
          hj (Finset.mem_coe.mp (hrange_e ▸ Set.mem_range.mpr ⟨m, heq⟩))
        exact lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq ha
        rw [Fin.insertNth_apply_same (α := fun _ ↦ Fin n),
          Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n)]
        have hlt : m.castSucc < k := (Fin.succAbove_lt_iff_castSucc_lt k m).mp hab
        exact (hk_lt m).mpr hlt
      · obtain ⟨m₁, rfl⟩ := Fin.exists_succAbove_eq ha
        obtain ⟨m₂, rfl⟩ := Fin.exists_succAbove_eq hb
        rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n),
          Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n)]
        exact e.strictMono (Fin.succAbove_lt_succAbove_iff.mp hab))
  have he'_eq : e' = f' := by
    have hiff (g : Fin (q + 1) ↪o Fin n) (x : Fin n) :
        x ∈ (Set.powersetCard.ofFinEmbEquiv g).val ↔ x ∈ Set.range g := by
      have h := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        (Set.powersetCard.ofFinEmbEquiv g) x
      rw [Equiv.symm_apply_apply] at h; exact h.symm
    apply Set.powersetCard.ofFinEmbEquiv.injective
    apply Subtype.ext; ext x
    rw [hiff e' x, hiff f' x, hrange_e']
    simp only [s', Finset.mem_coe, Finset.mem_insert, Set.mem_range]
    constructor
    · rintro (rfl | hx)
      · exact ⟨k, Fin.insertNth_apply_same (α := fun _ ↦ Fin n) k x e⟩
      · obtain ⟨m, rfl⟩ : x ∈ Set.range e := hrange_e.symm ▸ hx
        exact ⟨k.succAbove m, Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n) k j e m⟩
    · rintro ⟨a, rfl⟩
      change Fin.insertNth (α := fun _ ↦ Fin n) k j e a = j ∨
        Fin.insertNth (α := fun _ ↦ Fin n) k j e a ∈ s.val
      rcases eq_or_ne a k with rfl | ha
      · rw [Fin.insertNth_apply_same (α := fun _ ↦ Fin n)]; exact Or.inl rfl
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq ha
        rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n)]
        exact Or.inr (Finset.mem_coe.mp (hrange_e ▸ Set.mem_range_self m))
  let u : Fin (q + 1) → M := Fin.cons (v j) (v ∘ e)
  have hL : ExteriorAlgebra.ι R (v j) * ExteriorAlgebra.ιMulti_family R q v s =
      ExteriorAlgebra.ιMulti R (q + 1) u := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]; rfl
  let σ : Equiv.Perm (Fin (q + 1)) := Fin.cycleRange k
  have hcomp : u ∘ σ = v ∘ e' := by
    funext a
    rw [he'_eq]
    change Fin.cons (α := fun _ ↦ M) (v j) (v ∘ e) (k.cycleRange a) =
      v (Fin.insertNth (α := fun _ ↦ Fin n) k j e a)
    rcases eq_or_ne a k with rfl | ha
    · rw [Fin.cycleRange_self, Fin.cons_zero, Fin.insertNth_apply_same (α := fun _ ↦ Fin n)]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq ha
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n)]
      by_cases hm : m.castSucc < k
      · have hlt : k.succAbove m < k := (Fin.succAbove_lt_iff_castSucc_lt k m).mpr hm
        have hsucc : m.castSucc + 1 = m.succ :=
          Fin.ext (by rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last m)]; rfl)
        rw [Fin.cycleRange_of_lt hlt, Fin.succAbove_of_castSucc_lt _ _ hm, hsucc, Fin.cons_succ]
        rfl
      · have hgt : k < k.succAbove m := (Fin.lt_succAbove_iff_le_castSucc k m).mpr (not_lt.mp hm)
        rw [Fin.cycleRange_of_gt hgt, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hm),
          Fin.cons_succ]
        rfl
  have hperm := (ExteriorAlgebra.ιMulti R (q + 1)).map_perm u σ
  rw [hcomp] at hperm
  have hsign : (Equiv.Perm.sign σ : ℤ) = insertSign j s.val := by
    rw [Fin.sign_cycleRange]; rfl
  have hmul : (Equiv.Perm.sign σ : ℤ) •
      ((Equiv.Perm.sign σ : ℤ) • ExteriorAlgebra.ιMulti R (q + 1) u) =
      ExteriorAlgebra.ιMulti R (q + 1) u := by
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
  rw [hL, ← hmul]
  conv_lhs => arg 2; rw [← Units.smul_def, ← hperm]
  rw [hsign]

omit hp [CharP k p] in
/-- Explicit differential of a basis vector `e(β, s) = X^β dX_s` in
`FrobMod p k P (⋀^• Ω[P⁄k])`. -/
private lemma extDeriv_polyBasisMonom_smul (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) q) :
    extDeriv k (PolyRing k n) q (polyBasisMonom p k n β • polyOmegaBasis k n q s) =
      ∑ j : Fin n,
        if hj : j ∉ s.val ∧ (β j).1 ≠ 0 then
          let β' : Fin n → Fin p := Function.update β j
            ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩
          let s' : Set.powersetCard (Fin n) (q + 1) :=
            ⟨insert j s.val, by
              change (insert j s.val).card = q + 1; rw [Finset.card_insert_of_notMem hj.1, s.2]⟩
          (insertSign j s.val) •
            (((β j).1 : k) • (polyBasisMonom p k n β' • polyOmegaBasis k n (q + 1) s'))
        else 0 := by
  apply Subtype.ext
  rw [extDeriv_coe, Submodule.coe_smul_of_tower, extDerivAlg_smul]
  have hd_s : extDerivAlg k (PolyRing k n) (polyOmegaBasis k n q s).1 = 0 := by
    rw [polyOmegaBasis_apply, exteriorPower.ιMulti_family_apply_coe,
      ExteriorAlgebra.ιMulti_family]
    have hD : ∀ (m : ℕ) (w : Fin m → Fin n),
        extDerivAlg k (PolyRing k n)
          (ExteriorAlgebra.ιMulti (PolyRing k n) m
            (fun r ↦ KaehlerDifferential.mvPolynomialBasis k (Fin n) (w r))) = 0 := by
      intro m w
      induction m with
      | zero =>
        simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]
        rw [show (1 : ExteriorAlgebra (PolyRing k n) _) = algebraMap (PolyRing k n) _ 1 from
          (map_one _).symm, extDerivAlg_algebraMap, Derivation.map_one_eq_zero, map_zero]
      | succ m ih =>
        rw [ExteriorAlgebra.ιMulti_succ_apply, extDerivAlg_mul,
          KaehlerDifferential.mvPolynomialBasis_apply, extDerivAlg_ι, extDerivOne_D,
          zero_mul, zero_add]
        have htail : extDerivAlg k (PolyRing k n)
            (ExteriorAlgebra.ιMulti (PolyRing k n) m
              (Matrix.vecTail fun r ↦
                KaehlerDifferential.mvPolynomialBasis k (Fin n) (w r))) = 0 :=
          ih (Matrix.vecTail w)
        rw [htail, mul_zero]
    exact hD q _
  rw [hd_s, smul_zero, add_zero]
  have hDmon : KaehlerDifferential.D k (PolyRing k n) (polyBasisMonom p k n β) =
      ∑ j : Fin n, MvPolynomial.pderiv j (polyBasisMonom p k n β) •
        KaehlerDifferential.mvPolynomialBasis k (Fin n) j := by
    conv_lhs => rw [← (KaehlerDifferential.mvPolynomialBasis k (Fin n)).sum_repr
      (KaehlerDifferential.D k (PolyRing k n) (polyBasisMonom p k n β))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [KaehlerDifferential.mvPolynomialBasis_repr_apply]
  rw [hDmon, map_sum, Finset.sum_mul, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul, smul_mul_assoc, polyOmegaBasis_apply,
    exteriorPower.ιMulti_family_apply_coe]
  by_cases hj : j ∉ s.val ∧ (β j).1 ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true hj)]
    have hpderiv : MvPolynomial.pderiv j (polyBasisMonom p k n β) =
        MvPolynomial.C ((β j).1 : k) *
          polyBasisMonom p k n (Function.update β j
            ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩) := by
      rw [polyBasisMonom, polyBasisMonom, MvPolynomial.pderiv_monomial]
      have hsub : expToFinsupp p n β - Finsupp.single j 1 =
          expToFinsupp p n (Function.update β j
            ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [expToFinsupp]
        · simp [expToFinsupp, hij]
      rw [hsub, MvPolynomial.C_mul_monomial, mul_one, one_mul, expToFinsupp_apply]
    rw [hpderiv, ι_mul_ιMulti_family_insert _ j s hj.1]
    simp only [Submodule.coe_smul_of_tower, polyOmegaBasis_apply,
      exteriorPower.ιMulti_family_apply_coe]
    rw [smul_comm, mul_smul, MvPolynomial.C_eq_algebraMap, algebraMap_smul, smul_comm]
  · rw [dite_eq_right_of_eq_false (eq_false hj), ZeroMemClass.coe_zero]
    by_cases hmem : j ∈ s.val
    · have hnotdisj : ¬ Disjoint ({j} : Finset (Fin n)) s.val := by
        rw [Finset.not_disjoint_iff]; exact ⟨j, Finset.mem_singleton_self j, hmem⟩
      let sj : Set.powersetCard (Fin n) 1 := ⟨{j}, Finset.card_singleton j⟩
      have hj_eq : ExteriorAlgebra.ι (PolyRing k n)
            (KaehlerDifferential.mvPolynomialBasis k (Fin n) j) =
          ExteriorAlgebra.ιMulti_family (PolyRing k n) 1
            (KaehlerDifferential.mvPolynomialBasis k (Fin n)) sj := by
        rw [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        congr 2
        have hmem0 : Set.powersetCard.ofFinEmbEquiv.symm sj 0 ∈ ({j} : Finset (Fin n)) :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sj _).mp (Set.mem_range_self 0)
        exact (Finset.mem_singleton.mp hmem0).symm
      rw [hj_eq, ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint _ _ sj s hnotdisj, smul_zero]
    · have hβ0 : (β j).1 = 0 := by tauto
      rw [polyBasisMonom, MvPolynomial.pderiv_monomial, expToFinsupp_apply, hβ0, Nat.cast_zero,
        mul_zero, MvPolynomial.monomial_zero, zero_smul]

/-- The Cartier residue exponent `β_s`: `p - 1` on `s`, `0` outside `s`. -/
private def cartierExp {n : ℕ} (s : Finset (Fin n)) : Fin n → Fin p :=
  fun r ↦ if r ∈ s then ⟨p - 1, Nat.sub_one_lt hp.out.ne_zero⟩ else ⟨0, hp.out.pos⟩

omit [CharP k p] in
private lemma polyBasisMonom_cartierExp (s : Finset (Fin n)) :
    polyBasisMonom p k n (cartierExp p s) =
      ∏ r ∈ s, (MvPolynomial.X r : PolyRing k n) ^ (p - 1) := by
  rw [polyBasisMonom, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  have hsupp : (expToFinsupp p n (cartierExp p s)).support ⊆ s := by
    intro r hr
    rw [Finsupp.mem_support_iff, expToFinsupp_apply] at hr
    by_contra hnot
    simp [cartierExp, hnot] at hr
  rw [Finset.prod_subset hsupp]
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp [expToFinsupp_apply, cartierExp, hr]
  · intro r _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]

/-- Predicate: `r` is bad for `(β, s)` if `r ∉ s ∧ β r ≠ 0` or `r ∈ s ∧ β r ≠ p - 1`. -/
private def isBadIndex {n : ℕ} (β : Fin n → Fin p) (s : Finset (Fin n)) (r : Fin n) : Prop :=
  (r ∉ s ∧ (β r).1 ≠ 0) ∨ (r ∈ s ∧ (β r).1 ≠ p - 1)

private instance {n : ℕ} (β : Fin n → Fin p) (s : Finset (Fin n)) :
    DecidablePred (isBadIndex p β s) := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma badSet_empty_iff {n : ℕ} (β : Fin n → Fin p) (s : Finset (Fin n)) :
    (Finset.univ.filter (isBadIndex p β s)) = ∅ ↔ β = cartierExp p s := by
  rw [Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext r
    have hr := h (Finset.mem_univ r)
    simp only [isBadIndex, not_or, not_and_or, not_not] at hr
    apply Fin.ext
    by_cases hrs : r ∈ s
    · simp only [cartierExp, hrs, ↓reduceIte]
      rcases hr.2 with h1 | h2
      · exact absurd hrs h1
      · exact h2
    · simp only [cartierExp, hrs, ↓reduceIte]
      rcases hr.1 with h1 | h2
      · exact absurd h1 hrs
      · exact h2
  · rintro rfl r _
    simp only [isBadIndex, cartierExp]
    by_cases hrs : r ∈ s <;> simp [hrs]

/-- The inverse Cartier map `C⁻¹ : ⋀[P]^q Ω[P⁄k] →ₗ[P] FrobMod p k P (⋀[P]^q Ω[P⁄k])`, sending
`dX_s ↦ (∏_{r ∈ s} X_r^{p-1}) dX_s`. -/
def cartierInvP (q : ℕ) :
    ⋀[PolyRing k n]^q Ω[PolyRing k n⁄k] →ₗ[PolyRing k n]
      FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k]) :=
  (polyOmegaBasis k n q).constr (PolyRing k n) fun s ↦
    frobPolyOmegaBasis p k hk n q (cartierExp p s.val, s)

lemma cartierInvP_basis (q : ℕ) (s : Set.powersetCard (Fin n) q) :
    (cartierInvP p k hk n q (polyOmegaBasis k n q s)).val =
      (∏ r ∈ s.val, (MvPolynomial.X r : PolyRing k n) ^ (p - 1)) • polyOmegaBasis k n q s := by
  rw [cartierInvP, Module.Basis.constr_basis, frobPolyOmegaBasis_apply,
    polyBasisMonom_cartierExp p k n s.val]

@[simp]
lemma frobExtDeriv_cartierInvP (q : ℕ) (ω : ⋀[PolyRing k n]^q Ω[PolyRing k n⁄k]) :
    frobExtDeriv p k (PolyRing k n) q (cartierInvP p k hk n q ω) = 0 := by
  refine LinearMap.congr_fun
    (f := frobExtDeriv p k (PolyRing k n) q ∘ₗ cartierInvP p k hk n q) (g := 0) ?_ ω
  refine (polyOmegaBasis k n q).ext fun s ↦ ?_
  apply FrobMod.ext
  rw [LinearMap.comp_apply, frobExtDeriv_val, LinearMap.zero_apply, FrobMod.zero_val]
  rw [cartierInvP, Module.Basis.constr_basis, frobPolyOmegaBasis_apply,
    extDeriv_polyBasisMonom_smul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : ¬ (j ∉ s.val ∧ (cartierExp p s.val j).1 ≠ 0) := by
    rintro ⟨hjs, hne⟩; simp [cartierExp, hjs] at hne
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- The Cartier projection `C : FrobMod p k P (⋀[P]^q Ω[P⁄k]) →ₗ[P] ⋀[P]^q Ω[P⁄k]`. -/
def cartierProjP (q : ℕ) :
    FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k]) →ₗ[PolyRing k n]
      ⋀[PolyRing k n]^q Ω[PolyRing k n⁄k] :=
  (frobPolyOmegaBasis p k hk n q).constr (PolyRing k n) fun βs ↦
    if βs.1 = cartierExp p βs.2.val then polyOmegaBasis k n q βs.2 else 0

@[simp]
lemma cartierProjP_comp_cartierInvP (q : ℕ) (ω : ⋀[PolyRing k n]^q Ω[PolyRing k n⁄k]) :
    cartierProjP p k hk n q (cartierInvP p k hk n q ω) = ω := by
  refine LinearMap.congr_fun
    (f := cartierProjP p k hk n q ∘ₗ cartierInvP p k hk n q) (g := LinearMap.id) ?_ ω
  refine (polyOmegaBasis k n q).ext fun s ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, cartierInvP, cartierProjP,
    Module.Basis.constr_basis, ↓reduceIte]

private lemma powersetCard_card {m q : ℕ} (s : Set.powersetCard (Fin m) q) : s.val.card = q := s.2

private def psInsert {m q : ℕ} (s : Set.powersetCard (Fin m) q) (j : Fin m) (hj : j ∉ s.val) :
    Set.powersetCard (Fin m) (q + 1) :=
  ⟨insert j s.val, by
    change (insert j s.val).card = q + 1
    rw [Finset.card_insert_of_notMem hj, powersetCard_card s]⟩

private def psErase {m q : ℕ} (s : Set.powersetCard (Fin m) (q + 1)) (r : Fin m)
    (hr : r ∈ s.val) : Set.powersetCard (Fin m) q :=
  ⟨s.val.erase r, by
    change (s.val.erase r).card = q
    have h1 := Finset.card_erase_add_one hr; have h2 := powersetCard_card s; omega⟩

private def cartierHomotopyPTerm (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) (q + 1)) (r : Fin n) :
    FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k]) :=
  if hr : r ∈ s.val ∧ (β r).1 < p - 1 then
    (insertSign r s.val) •
      ((MvPolynomial.C ((((β r).1 + 1 : ℕ) : k)⁻¹) : PolyRing k n) •
        frobPolyOmegaBasis p k hk n q
          (Function.update β r ⟨(β r).1 + 1, by omega⟩, psErase s r hr.1))
  else 0

/-- The explicit minimum-bad-index contracting homotopy
`h_q : F_* Ω^{q+1}_{P/k} →ₗ[P] F_* Ω^q_{P/k}`. -/
def cartierHomotopyP (q : ℕ) :
    FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^(q + 1) Ω[PolyRing k n⁄k]) →ₗ[PolyRing k n]
      FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k]) :=
  (frobPolyOmegaBasis p k hk n (q + 1)).constr (PolyRing k n) fun βs ↦
    let bad := Finset.univ.filter (isBadIndex p βs.1 βs.2.val)
    if hne : bad.Nonempty then cartierHomotopyPTerm p k hk n q βs.1 βs.2 (bad.min' hne) else 0

private lemma cartierHomotopyP_basis_pos (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) (q + 1)) (r₀ : Fin n)
    (hmin : ∃ hne : (Finset.univ.filter (isBadIndex p β s.val)).Nonempty,
      (Finset.univ.filter (isBadIndex p β s.val)).min' hne = r₀)
    (hr₀s : r₀ ∈ s.val) (hr₀_lt : (β r₀).1 < p - 1) :
    cartierHomotopyP p k hk n q (frobPolyOmegaBasis p k hk n (q + 1) (β, s)) =
      (insertSign r₀ s.val) •
        ((MvPolynomial.C ((((β r₀).1 + 1 : ℕ) : k)⁻¹) : PolyRing k n) •
          frobPolyOmegaBasis p k hk n q
            (Function.update β r₀ ⟨(β r₀).1 + 1, by omega⟩, psErase s r₀ hr₀s)) := by
  rcases hmin with ⟨hne, hmin⟩
  rw [cartierHomotopyP, Module.Basis.constr_basis, dite_eq_left hne]
  change cartierHomotopyPTerm p k hk n q β s
    ((Finset.univ.filter (isBadIndex p β s.val)).min' hne) = _
  rw [hmin, cartierHomotopyPTerm, dite_eq_left ⟨hr₀s, hr₀_lt⟩]

private lemma zsmul_csmul_comm {M : Type*} [AddCommGroup M] [Module (PolyRing k n) M]
    (z₁ z₂ : ℤ) (c₁ c₂ : k) (x : M) :
    z₁ • ((MvPolynomial.C c₁ : PolyRing k n) • (z₂ • ((MvPolynomial.C c₂ : PolyRing k n) • x))) =
      (z₁ * z₂) • ((MvPolynomial.C (c₁ * c₂) : PolyRing k n) • x) := by
  rw [smul_comm (MvPolynomial.C c₁), ← mul_zsmul, smul_smul, ← map_mul]

private lemma cartierHomotopyP_basis_zero_of_not_mem (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) (q + 1)) (r₀ : Fin n)
    (hmin : ∃ hne : (Finset.univ.filter (isBadIndex p β s.val)).Nonempty,
      (Finset.univ.filter (isBadIndex p β s.val)).min' hne = r₀)
    (hnot : r₀ ∉ s.val) :
    cartierHomotopyP p k hk n q (frobPolyOmegaBasis p k hk n (q + 1) (β, s)) = 0 := by
  rcases hmin with ⟨hne, hmin⟩
  rw [cartierHomotopyP, Module.Basis.constr_basis, dite_eq_left hne]
  change cartierHomotopyPTerm p k hk n q β s
    ((Finset.univ.filter (isBadIndex p β s.val)).min' hne) = 0
  rw [hmin, cartierHomotopyPTerm,
    dite_eq_right_of_eq_false (eq_false fun h ↦ hnot h.1)]

include hk in
private lemma C_inv_smul_frob (c : k) {q : ℕ}
    (x : FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k])) :
    ((MvPolynomial.C c : PolyRing k n) • x).val = c • x.val := by
  rw [FrobMod.smul_val, ← MvPolynomial.C_pow, hk c, MvPolynomial.C_eq_algebraMap, algebraMap_smul]

private lemma frobExtDeriv_basis_eq (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) q) :
    frobExtDeriv p k (PolyRing k n) q (frobPolyOmegaBasis p k hk n q (β, s)) =
      ∑ j : Fin n,
        if hj : j ∉ s.val ∧ (β j).1 ≠ 0 then
          let β' : Fin n → Fin p := Function.update β j
            ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩
          (insertSign j s.val) •
            ((MvPolynomial.C ((β j).1 : k) : PolyRing k n) •
              frobPolyOmegaBasis p k hk n (q + 1) (β', psInsert s j hj.1))
        else 0 := by
  apply FrobMod.ext
  rw [frobExtDeriv_val, frobPolyOmegaBasis_apply, extDeriv_polyBasisMonom_smul, FrobMod.sum_val]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∉ s.val ∧ (β j).1 ≠ 0
  · rw [dite_eq_left hj, dite_eq_left hj]
    change _ = (insertSign j s.val) • ((MvPolynomial.C ((β j).1 : k) : PolyRing k n) •
      frobPolyOmegaBasis p k hk n (q + 1) _).val
    rw [C_inv_smul_frob p k hk n, frobPolyOmegaBasis_apply]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false hj), dite_eq_right_of_eq_false (eq_false hj)]; rfl

lemma cartierProjP_comp_frobExtDeriv (q : ℕ)
    (ω : FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^q Ω[PolyRing k n⁄k])) :
    cartierProjP p k hk n (q + 1) (frobExtDeriv p k (PolyRing k n) q ω) = 0 := by
  refine LinearMap.congr_fun
    (f := cartierProjP p k hk n (q + 1) ∘ₗ frobExtDeriv p k (PolyRing k n) q) (g := 0) ?_ ω
  refine (frobPolyOmegaBasis p k hk n q).ext fun ⟨β, s⟩ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, frobExtDeriv_basis_eq, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j ∉ s.val ∧ (β j).1 ≠ 0
  · rw [dite_eq_left hj, map_zsmul, map_smul, cartierProjP, Module.Basis.constr_basis]
    have hne : Function.update β j
        ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩ ≠
        cartierExp p (insert j s.val) := by
      intro heq
      have hj_eq := congrArg (fun f : Fin n → Fin p ↦ (f j).1) heq
      simp only [Function.update_self, cartierExp, Finset.mem_insert_self, ↓reduceIte] at hj_eq
      have hlt := (β j).2; omega
    dsimp only
    rw [show (psInsert s j hj.1).val = insert j s.val from rfl,
      ite_eq_right (fun h ↦ absurd h hne), smul_zero, smul_zero]
  · rw [dite_eq_right_of_eq_false (eq_false hj), map_zero]

omit hp in
private lemma min_bad_preserved_of_gt {β : Fin n → Fin p} {s : Finset (Fin n)}
    {r₀ j : Fin n} (hr₀_min : ∀ i, isBadIndex p β s i → r₀ ≤ i)
    (hr₀_bad : isBadIndex p β s r₀) (hrj : r₀ < j) (hj : j ∉ s ∧ (β j).1 ≠ 0) :
    let β' : Fin n → Fin p := Function.update β j
      ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩
    let bad' := Finset.univ.filter (isBadIndex p β' (insert j s))
    ∃ hne' : bad'.Nonempty, bad'.min' hne' = r₀ := by
  intro β' bad'
  have hr₀_ne : r₀ ≠ j := ne_of_lt hrj
  have hbad_r₀ : isBadIndex p β' (insert j s) r₀ := by
    simp only [isBadIndex, β', Function.update_of_ne hr₀_ne, Finset.mem_insert, hr₀_ne,
      false_or]
    exact hr₀_bad
  have hne' : bad'.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_r₀⟩⟩
  refine ⟨hne', le_antisymm
    (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_r₀⟩))
    (Finset.le_min' _ _ _ fun i hi ↦ ?_)⟩
  have hibad := (Finset.mem_filter.mp hi).2
  by_cases hij : i = j
  · subst hij; exact hrj.le
  · apply hr₀_min i
    simpa only [isBadIndex, β', Function.update_of_ne hij, Finset.mem_insert, hij, false_or]
      using hibad

omit hp in
private lemma min_bad_preserved_at_self {β : Fin n → Fin p} {s : Finset (Fin n)}
    {r₀ : Fin n} (hr₀_min : ∀ i, isBadIndex p β s i → r₀ ≤ i)
    (hr₀_pos : (β r₀).1 ≠ 0) :
    let β' : Fin n → Fin p := Function.update β r₀
      ⟨(β r₀).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β r₀).2⟩
    let bad' := Finset.univ.filter (isBadIndex p β' (insert r₀ s))
    ∃ hne' : bad'.Nonempty, bad'.min' hne' = r₀ := by
  intro β' bad'
  have hbad' : isBadIndex p β' (insert r₀ s) r₀ := Or.inr
    ⟨Finset.mem_insert_self r₀ _, by
      simp only [β', Function.update_self]; have := (β r₀).2; omega⟩
  have hne' : bad'.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad'⟩⟩
  refine ⟨hne', le_antisymm
    (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad'⟩))
    (Finset.le_min' _ _ _ fun i hi ↦ ?_)⟩
  by_cases hir : i = r₀
  · exact hir ▸ le_rfl
  · apply hr₀_min i
    simpa only [isBadIndex, β', Function.update_of_ne hir, Finset.mem_insert, hir, false_or]
      using (Finset.mem_filter.mp hi).2

omit hp in
private lemma natCast_ne_zero_of_pos_lt (m : ℕ) (hm0 : 0 < m) (hmp : m < p) :
    (m : k) ≠ 0 := by
  intro h
  exact absurd (Nat.le_of_dvd hm0 ((CharP.cast_eq_zero_iff k p m).mp h)) (not_le_of_gt hmp)

private lemma insertSign_insert_self {n : ℕ} (r₀ : Fin n) (s : Finset (Fin n)) :
    insertSign r₀ (insert r₀ s) = insertSign r₀ s := by
  simp only [insertSign]; congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h1, hlt⟩ ↦ ⟨h1.resolve_left (ne_of_lt hlt), hlt⟩,
    fun ⟨hi, hlt⟩ ↦ ⟨Or.inr hi, hlt⟩⟩

/-- Shared calculation: when `r₀ = min bad ∉ s`, `h_q (d e(β, s)) = e(β, s)`. -/
private lemma cartierHomotopyP_frobExtDeriv_of_not_mem (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) q) (r₀ : Fin n)
    (hr₀_bad : isBadIndex p β s.val r₀)
    (hr₀_min : ∀ i, isBadIndex p β s.val i → r₀ ≤ i)
    (hr₀s : r₀ ∉ s.val) :
    cartierHomotopyP p k hk n q
        (frobExtDeriv p k (PolyRing k n) q (frobPolyOmegaBasis p k hk n q (β, s))) =
      frobPolyOmegaBasis p k hk n q (β, s) := by
  have hr₀_pos : (β r₀).1 ≠ 0 := hr₀_bad.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hr₀s)
  rw [frobExtDeriv_basis_eq, map_sum, Finset.sum_eq_single r₀]
  · have hj : r₀ ∉ s.val ∧ (β r₀).1 ≠ 0 := ⟨hr₀s, hr₀_pos⟩
    rw [dite_eq_left hj, map_zsmul, map_smul]
    let β' : Fin n → Fin p := Function.update β r₀
      ⟨(β r₀).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β r₀).2⟩
    let s' : Set.powersetCard (Fin n) (q + 1) := psInsert s r₀ hj.1
    have hmin' := min_bad_preserved_at_self p n hr₀_min hr₀_pos
    have hlt' : (β' r₀).1 < p - 1 := by
      simp only [β', Function.update_self]; have := (β r₀).2; omega
    have hpos := cartierHomotopyP_basis_pos p k hk n q β' s' r₀ hmin'
      (Finset.mem_insert_self r₀ _) hlt'
    change insertSign r₀ s.val • (MvPolynomial.C ((β r₀).1 : k) : PolyRing k n) •
      cartierHomotopyP p k hk n q (frobPolyOmegaBasis p k hk n (q + 1) (β', s')) = _
    rw [hpos]
    have hβ'' : Function.update β' r₀ ⟨(β' r₀).1 + 1, by omega⟩ = β := by
      funext i
      by_cases hir : i = r₀
      · subst hir; apply Fin.ext; simp only [β', Function.update_self]; omega
      · simp only [β', Function.update_of_ne hir]
    have hs'' : psErase s' r₀ (Finset.mem_insert_self r₀ _) = s :=
      Subtype.ext (Finset.erase_insert hr₀s)
    have hval : (β' r₀).1 + 1 = (β r₀).1 := by
      simp only [β', Function.update_self]; omega
    have hnz := natCast_ne_zero_of_pos_lt p k (β r₀).1 (Nat.pos_of_ne_zero hr₀_pos) (β r₀).2
    rw [show s'.val = insert r₀ s.val from rfl, insertSign_insert_self, hβ'', hs'', hval,
      zsmul_csmul_comm k n, insertSign_mul_self, one_zsmul, mul_inv_cancel₀ hnz, map_one, one_smul]
  · intro j _ hne_j
    by_cases hj : j ∉ s.val ∧ (β j).1 ≠ 0
    · rw [dite_eq_left hj, map_zsmul, map_smul]
      let β' : Fin n → Fin p := Function.update β j
        ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩
      let s' : Set.powersetCard (Fin n) (q + 1) := psInsert s j hj.1
      have hlt : r₀ < j := lt_of_le_of_ne (hr₀_min j (Or.inl hj)) (Ne.symm hne_j)
      have hmin' := min_bad_preserved_of_gt p n hr₀_min hr₀_bad hlt hj
      have hnot : r₀ ∉ s'.val := by
        change r₀ ∉ insert j s.val
        rw [Finset.mem_insert]; push Not; exact ⟨hne_j.symm, hr₀s⟩
      have hzero := cartierHomotopyP_basis_zero_of_not_mem p k hk n q β' s' r₀ hmin' hnot
      change insertSign j s.val • (MvPolynomial.C ((β j).1 : k) : PolyRing k n) •
        cartierHomotopyP p k hk n q (frobPolyOmegaBasis p k hk n (q + 1) (β', s')) = 0
      rw [hzero, smul_zero, smul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hj), map_zero]
  · intro h; exact absurd (Finset.mem_univ r₀) h

/-- The Cartier homotopy identity in degree `0`: `h_0 (d ω) = ω - C⁻¹ (C ω)`. -/
theorem cartier_homotopy_zero
    (ω : FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^0 Ω[PolyRing k n⁄k])) :
    cartierHomotopyP p k hk n 0 (frobExtDeriv p k (PolyRing k n) 0 ω) =
      ω - cartierInvP p k hk n 0 (cartierProjP p k hk n 0 ω) := by
  refine LinearMap.congr_fun
    (f := cartierHomotopyP p k hk n 0 ∘ₗ frobExtDeriv p k (PolyRing k n) 0)
    (g := LinearMap.id - cartierInvP p k hk n 0 ∘ₗ cartierProjP p k hk n 0) ?_ ω
  refine (frobPolyOmegaBasis p k hk n 0).ext fun ⟨β, s⟩ ↦ ?_
  have hs_empty : s.val = ∅ := Finset.card_eq_zero.mp (powersetCard_card s)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  let bad := Finset.univ.filter (isBadIndex p β s.val)
  by_cases hne : bad.Nonempty
  · have hβ_ne : β ≠ cartierExp p s.val := fun heq ↦
      hne.ne_empty ((badSet_empty_iff p β s.val).mpr heq)
    have hproj : cartierProjP p k hk n 0 (frobPolyOmegaBasis p k hk n 0 (β, s)) = 0 := by
      rw [cartierProjP, Module.Basis.constr_basis, ite_eq_right (fun h ↦ absurd h hβ_ne)]
    rw [hproj, map_zero, sub_zero]
    let r₀ := bad.min' hne
    have hr₀_bad : isBadIndex p β s.val r₀ := (Finset.mem_filter.mp (Finset.min'_mem bad hne)).2
    have hr₀_min : ∀ i, isBadIndex p β s.val i → r₀ ≤ i := fun i hi ↦
      Finset.min'_le bad i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    have hr₀_not_s : r₀ ∉ s.val := by rw [hs_empty]; exact Finset.notMem_empty r₀
    exact cartierHomotopyP_frobExtDeriv_of_not_mem p k hk n 0 β s r₀ hr₀_bad hr₀_min hr₀_not_s
  · have hβ_eq : β = cartierExp p s.val :=
      (badSet_empty_iff p β s.val).mp (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [hβ_eq, cartierProjP, Module.Basis.constr_basis]
    dsimp only; simp only [↓reduceIte]
    rw [cartierInvP, Module.Basis.constr_basis, sub_self, frobExtDeriv_basis_eq, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ (j ∉ s.val ∧ (cartierExp p s.val j).1 ≠ 0) := by
      rintro ⟨hjs, h0⟩; simp [cartierExp, hjs] at h0
    rw [dite_eq_right_of_eq_false (eq_false hnot), map_zero]

private lemma zsmul_add_zsmul_eq_zero {M : Type*} [AddCommGroup M] {a b : ℤ}
    (h : a + b = 0) (x : M) : a • x + b • x = 0 := by rw [← add_zsmul, h, zero_zsmul]

private lemma frobExtDeriv_cartierHomotopyP_self (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) (q + 1)) (r₀ : Fin n)
    (hr₀s : r₀ ∈ s.val) (hr₀_lt : (β r₀).1 < p - 1) :
    let β' : Fin n → Fin p := Function.update β r₀ ⟨(β r₀).1 + 1, by omega⟩
    let s' : Set.powersetCard (Fin n) q := psErase s r₀ hr₀s
    insertSign r₀ s.val • ((MvPolynomial.C ((((β r₀).1 + 1 : ℕ) : k)⁻¹) : PolyRing k n) •
      (if hj : r₀ ∉ s'.val ∧ (β' r₀).1 ≠ 0 then
        insertSign r₀ s'.val • ((MvPolynomial.C ((β' r₀).1 : k) : PolyRing k n) •
          frobPolyOmegaBasis p k hk n (q + 1)
            (Function.update β' r₀ ⟨(β' r₀).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β' r₀).2⟩,
              psInsert s' r₀ hj.1))
      else 0)) = frobPolyOmegaBasis p k hk n (q + 1) (β, s) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  intro β' s'
  have hjr : r₀ ∉ s'.val ∧ (β' r₀).1 ≠ 0 := ⟨Finset.notMem_erase r₀ s.val, by simp [β']⟩
  have hsign_eq : insertSign r₀ s'.val = insertSign r₀ s.val := by
    simp only [insertSign, s', psErase]; congr 2; ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hi⟩, hlt⟩ ↦ ⟨hi, hlt⟩, fun ⟨hi, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hi⟩, hlt⟩⟩
  have hβ_back : Function.update β' r₀
      ⟨(β' r₀).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β' r₀).2⟩ = β := by
    funext i
    by_cases hir : i = r₀
    · subst hir; apply Fin.ext; simp only [β', Function.update_self]; omega
    · simp only [β', Function.update_of_ne hir]
  have hs_back : psInsert s' r₀ hjr.1 = s := Subtype.ext (Finset.insert_erase hr₀s)
  have hval : (β' r₀).1 = (β r₀).1 + 1 := by simp only [β', Function.update_self]
  have hnz := natCast_ne_zero_of_pos_lt p k ((β r₀).1 + 1) (Nat.succ_pos _) (by omega)
  refine (congrArg (fun x ↦ insertSign r₀ s.val •
    ((MvPolynomial.C ((((β r₀).1 + 1 : ℕ) : k)⁻¹) : PolyRing k n) • x)) (dite_eq_left hjr)).trans ?_
  refine (zsmul_csmul_comm k n _ _ _ _ _).trans ?_
  have hz1 : insertSign r₀ s.val * insertSign r₀ s'.val = 1 := by
    rw [hsign_eq, insertSign_mul_self]
  have hc1 : ((((β r₀).1 + 1 : ℕ) : k)⁻¹ * ((β' r₀).1 : k)) = 1 := by
    rw [hval, inv_mul_cancel₀ hnz]
  rw [hz1, one_zsmul, hc1, map_one, one_smul]
  exact congrArg (frobPolyOmegaBasis p k hk n (q + 1)) (Prod.ext hβ_back hs_back)

private lemma frobExtDeriv_cartierHomotopyP_other (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) (q + 1)) (r₀ j : Fin n)
    (hr₀s : r₀ ∈ s.val) (hr₀_lt : (β r₀).1 < p - 1) (hne_jr : j ≠ r₀) :
    let β' : Fin n → Fin p := Function.update β r₀ ⟨(β r₀).1 + 1, by omega⟩
    let s' : Set.powersetCard (Fin n) q := psErase s r₀ hr₀s
    insertSign r₀ s.val • ((MvPolynomial.C ((((β r₀).1 + 1 : ℕ) : k)⁻¹) : PolyRing k n) •
      (if hj' : j ∉ s'.val ∧ (β' j).1 ≠ 0 then
        insertSign j s'.val • ((MvPolynomial.C ((β' j).1 : k) : PolyRing k n) •
          frobPolyOmegaBasis p k hk n (q + 1)
            (Function.update β' j ⟨(β' j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β' j).2⟩,
              psInsert s' j hj'.1))
      else 0)) =
      if hj : j ∉ s.val ∧ (β j).1 ≠ 0 then
        (insertSign r₀ s.val * insertSign j (s.val.erase r₀)) •
          ((MvPolynomial.C ((((β r₀).1 + 1 : ℕ) : k)⁻¹ * ((β j).1 : k)) : PolyRing k n) •
            frobPolyOmegaBasis p k hk n (q + 1)
              (Function.update β' j ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩,
                psInsert s' j (fun h ↦ hj.1 (Finset.mem_of_mem_erase h))))
      else 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  intro β' s'
  have hβj : β' j = β j := Function.update_of_ne hne_jr _ _
  have hcond : (j ∉ s'.val ∧ (β' j).1 ≠ 0) ↔ (j ∉ s.val ∧ (β j).1 ≠ 0) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (Finset.mem_erase.mpr ⟨hne_jr, h⟩), hβj ▸ h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (Finset.mem_of_mem_erase h), hβj.symm ▸ h2⟩⟩
  by_cases hj : j ∉ s.val ∧ (β j).1 ≠ 0
  · have hj' := hcond.mpr hj
    refine (congrArg (fun x ↦ insertSign r₀ s.val •
      ((MvPolynomial.C ((((β r₀).1 + 1 : ℕ) : k)⁻¹) : PolyRing k n) • x))
        (dite_eq_left hj')).trans ?_
    refine (zsmul_csmul_comm k n _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (dite_eq_left hj).symm
    have hβ_eq : Function.update β' j
        ⟨(β' j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β' j).2⟩ =
        Function.update β' j ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩ := by
      congr 1; exact Fin.ext (by simp only [hβj])
    exact congrArg₂ (· • ·) rfl (congrArg₂ (· • ·) (by rw [hβj])
      (congrArg (frobPolyOmegaBasis p k hk n (q + 1)) (Prod.ext hβ_eq (Subtype.ext rfl))))
  · have hj' : ¬ (j ∉ s'.val ∧ (β' j).1 ≠ 0) := fun h ↦ hj (hcond.mp h)
    refine (congrArg (fun x ↦ insertSign r₀ s.val •
      ((MvPolynomial.C ((((β r₀).1 + 1 : ℕ) : k)⁻¹) : PolyRing k n) • x))
        (dite_eq_right_of_eq_false (eq_false hj'))).trans ?_
    rw [smul_zero, smul_zero, dite_eq_right_of_eq_false (eq_false hj)]

private lemma frobExtDeriv_cartierHomotopyP_of_mem (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) (q + 1)) (r₀ : Fin n)
    (hmin : ∃ hne : (Finset.univ.filter (isBadIndex p β s.val)).Nonempty,
      (Finset.univ.filter (isBadIndex p β s.val)).min' hne = r₀)
    (hr₀s : r₀ ∈ s.val) (hr₀_lt : (β r₀).1 < p - 1) :
    frobExtDeriv p k (PolyRing k n) q
        (cartierHomotopyP p k hk n q (frobPolyOmegaBasis p k hk n (q + 1) (β, s))) =
      frobPolyOmegaBasis p k hk n (q + 1) (β, s) +
      ∑ j ∈ Finset.univ.erase r₀,
        if hj : j ∉ s.val ∧ (β j).1 ≠ 0 then
          let β₁ : Fin n → Fin p :=
            Function.update (Function.update β r₀ ⟨(β r₀).1 + 1, by omega⟩)
              j ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩
          let s₁ : Set.powersetCard (Fin n) (q + 1) :=
            psInsert (psErase s r₀ hr₀s) j (fun h ↦ hj.1 (Finset.mem_of_mem_erase h))
          (insertSign r₀ s.val * insertSign j (s.val.erase r₀)) •
            ((MvPolynomial.C ((((β r₀).1 + 1 : ℕ) : k)⁻¹ * ((β j).1 : k)) : PolyRing k n) •
              frobPolyOmegaBasis p k hk n (q + 1) (β₁, s₁))
        else 0 := by
  rw [cartierHomotopyP_basis_pos p k hk n q β s r₀ hmin hr₀s hr₀_lt,
    map_zsmul, map_smul, frobExtDeriv_basis_eq, Finset.smul_sum, Finset.smul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  exact congrArg₂ (· + ·)
    (frobExtDeriv_cartierHomotopyP_self p k hk n q β s r₀ hr₀s hr₀_lt)
    (Finset.sum_congr rfl fun j hj_er ↦
      frobExtDeriv_cartierHomotopyP_other p k hk n q β s r₀ j hr₀s hr₀_lt
        (Finset.mem_erase.mp hj_er).1)

private lemma cartierHomotopyP_frobExtDeriv_term (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) (q + 1)) (r₀ j : Fin n)
    (hr₀_bad : isBadIndex p β s.val r₀)
    (hr₀_min : ∀ i, isBadIndex p β s.val i → r₀ ≤ i)
    (hr₀s : r₀ ∈ s.val) (hr₀_lt : (β r₀).1 < p - 1) (hne_jr : j ≠ r₀) :
    cartierHomotopyP p k hk n (q + 1)
      (if hj : j ∉ s.val ∧ (β j).1 ≠ 0 then
        insertSign j s.val • ((MvPolynomial.C ((β j).1 : k) : PolyRing k n) •
          frobPolyOmegaBasis p k hk n (q + 2)
            (Function.update β j ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩,
              psInsert s j hj.1))
      else 0) =
      if hj : j ∉ s.val ∧ (β j).1 ≠ 0 then
        (insertSign j s.val * insertSign r₀ (insert j s.val)) •
          ((MvPolynomial.C ((((β r₀).1 + 1 : ℕ) : k)⁻¹ * ((β j).1 : k)) : PolyRing k n) •
            frobPolyOmegaBasis p k hk n (q + 1)
              (Function.update (Function.update β r₀ ⟨(β r₀).1 + 1, by omega⟩)
                j ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩,
                psInsert (psErase s r₀ hr₀s) j (fun h ↦ hj.1 (Finset.mem_of_mem_erase h))))
      else 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases hj : j ∉ s.val ∧ (β j).1 ≠ 0
  · let β' : Fin n → Fin p := Function.update β j
      ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩
    let s' : Set.powersetCard (Fin n) (q + 2) := psInsert s j hj.1
    have hrj : r₀ < j := lt_of_le_of_ne (hr₀_min j (Or.inl hj)) (Ne.symm hne_jr)
    have hmin' := min_bad_preserved_of_gt p n hr₀_min hr₀_bad hrj hj
    have hlt' : (β' r₀).1 < p - 1 := by
      rw [show β' r₀ = β r₀ from Function.update_of_ne (ne_of_lt hrj) _ _]; exact hr₀_lt
    have hpos := cartierHomotopyP_basis_pos p k hk n (q + 1) β' s' r₀ hmin'
      (Finset.mem_insert_of_mem hr₀s) hlt'
    have hβ_comm : Function.update β' r₀ ⟨(β' r₀).1 + 1, by omega⟩ =
        Function.update (Function.update β r₀ ⟨(β r₀).1 + 1, by omega⟩)
          j ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩ := by
      funext i
      by_cases hir : i = r₀
      · subst hir; simp only [β', Function.update_self, Function.update_of_ne (ne_of_lt hrj)]
      · by_cases hij : i = j
        · subst hij; simp only [β', Function.update_of_ne (Ne.symm (ne_of_lt hrj)),
            Function.update_self]
        · simp only [β', Function.update_of_ne hir, Function.update_of_ne hij]
    have hs_comm : psErase s' r₀ (Finset.mem_insert_of_mem hr₀s) =
        psInsert (psErase s r₀ hr₀s) j (fun h ↦ hj.1 (Finset.mem_of_mem_erase h)) :=
      Subtype.ext (Finset.erase_insert_of_ne hne_jr)
    have hval : (β' r₀).1 = (β r₀).1 := by simp only [β', Function.update_of_ne (ne_of_lt hrj)]
    refine (congrArg (cartierHomotopyP p k hk n (q + 1)) (dite_eq_left hj)).trans ?_
    refine ((map_zsmul _ _ _).trans (congrArg _ (map_smul _ _ _))).trans ?_
    refine (congrArg (fun x ↦ insertSign j s.val •
      ((MvPolynomial.C ((β j).1 : k) : PolyRing k n) • x)) hpos).trans ?_
    refine (zsmul_csmul_comm k n _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (dite_eq_left hj).symm
    exact congrArg₂ (· • ·) rfl (congrArg₂ (· • ·) (by rw [hval, mul_comm])
      (congrArg (frobPolyOmegaBasis p k hk n (q + 1)) (Prod.ext hβ_comm hs_comm)))
  · refine (congrArg (cartierHomotopyP p k hk n (q + 1))
      (dite_eq_right_of_eq_false (eq_false hj))).trans ?_
    rw [map_zero, dite_eq_right_of_eq_false (eq_false hj)]

private lemma cartierHomotopyP_frobExtDeriv_of_mem (q : ℕ) (β : Fin n → Fin p)
    (s : Set.powersetCard (Fin n) (q + 1)) (r₀ : Fin n)
    (hr₀_bad : isBadIndex p β s.val r₀)
    (hr₀_min : ∀ i, isBadIndex p β s.val i → r₀ ≤ i)
    (hr₀s : r₀ ∈ s.val) (hr₀_lt : (β r₀).1 < p - 1) :
    cartierHomotopyP p k hk n (q + 1)
        (frobExtDeriv p k (PolyRing k n) (q + 1)
          (frobPolyOmegaBasis p k hk n (q + 1) (β, s))) =
      ∑ j ∈ Finset.univ.erase r₀,
        if hj : j ∉ s.val ∧ (β j).1 ≠ 0 then
          let β₁ : Fin n → Fin p :=
            Function.update (Function.update β r₀ ⟨(β r₀).1 + 1, by omega⟩)
              j ⟨(β j).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β j).2⟩
          let s₁ : Set.powersetCard (Fin n) (q + 1) :=
            psInsert (psErase s r₀ hr₀s) j (fun h ↦ hj.1 (Finset.mem_of_mem_erase h))
          (insertSign j s.val * insertSign r₀ (insert j s.val)) •
            ((MvPolynomial.C ((((β r₀).1 + 1 : ℕ) : k)⁻¹ * ((β j).1 : k)) : PolyRing k n) •
              frobPolyOmegaBasis p k hk n (q + 1) (β₁, s₁))
        else 0 := by
  rw [frobExtDeriv_basis_eq, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
    dite_eq_right_of_eq_false (eq_false fun h ↦ h.1 hr₀s), map_zero, zero_add]
  exact Finset.sum_congr rfl fun j hj_er ↦
    cartierHomotopyP_frobExtDeriv_term p k hk n q β s r₀ j hr₀_bad hr₀_min hr₀s hr₀_lt
      (Finset.mem_erase.mp hj_er).1

private lemma cartier_homotopy_succ_good (q : ℕ) (s : Set.powersetCard (Fin n) (q + 1)) :
    let β := cartierExp p s.val
    frobExtDeriv p k (PolyRing k n) q
        (cartierHomotopyP p k hk n q (frobPolyOmegaBasis p k hk n (q + 1) (β, s))) +
      cartierHomotopyP p k hk n (q + 1)
        (frobExtDeriv p k (PolyRing k n) (q + 1) (frobPolyOmegaBasis p k hk n (q + 1) (β, s))) =
      frobPolyOmegaBasis p k hk n (q + 1) (β, s) -
        cartierInvP p k hk n (q + 1)
          (cartierProjP p k hk n (q + 1) (frobPolyOmegaBasis p k hk n (q + 1) (β, s))) := by
  intro β
  have hne : ¬ (Finset.univ.filter (isBadIndex p β s.val)).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty]; exact (badSet_empty_iff p β s.val).mpr rfl
  have hh : cartierHomotopyP p k hk n q (frobPolyOmegaBasis p k hk n (q + 1) (β, s)) = 0 := by
    rw [cartierHomotopyP, Module.Basis.constr_basis, dite_eq_right_of_eq_false (eq_false hne)]
  have hhd : frobExtDeriv p k (PolyRing k n) (q + 1)
      (frobPolyOmegaBasis p k hk n (q + 1) (β, s)) = 0 := by
    rw [frobExtDeriv_basis_eq]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ (j ∉ s.val ∧ (β j).1 ≠ 0) := by rintro ⟨hjs, h0⟩; simp [β, cartierExp, hjs] at h0
    exact dite_eq_right_of_eq_false (eq_false hnot)
  have hproj : cartierProjP p k hk n (q + 1) (frobPolyOmegaBasis p k hk n (q + 1) (β, s)) =
      polyOmegaBasis k n (q + 1) s := by
    rw [cartierProjP, Module.Basis.constr_basis]; simp only [β, ↓reduceIte]
  have hinv : cartierInvP p k hk n (q + 1) (polyOmegaBasis k n (q + 1) s) =
      frobPolyOmegaBasis p k hk n (q + 1) (β, s) := by
    rw [cartierInvP, Module.Basis.constr_basis]
  have hL : frobExtDeriv p k (PolyRing k n) q
      (cartierHomotopyP p k hk n q (frobPolyOmegaBasis p k hk n (q + 1) (β, s))) +
      cartierHomotopyP p k hk n (q + 1)
        (frobExtDeriv p k (PolyRing k n) (q + 1) (frobPolyOmegaBasis p k hk n (q + 1) (β, s))) =
      0 := by
    rw [hh, hhd, map_zero, map_zero, add_zero]
  have hR : frobPolyOmegaBasis p k hk n (q + 1) (β, s) -
      cartierInvP p k hk n (q + 1)
        (cartierProjP p k hk n (q + 1) (frobPolyOmegaBasis p k hk n (q + 1) (β, s))) = 0 := by
    rw [hproj, hinv, sub_self]
  exact hL.trans hR.symm

/-- The Cartier homotopy identity in positive degree `q + 1`:
`d (h_q ω) + h_{q+1} (d ω) = ω - C⁻¹ (C ω)`. -/
theorem cartier_homotopy_succ (q : ℕ)
    (ω : FrobMod p k (PolyRing k n) (⋀[PolyRing k n]^(q + 1) Ω[PolyRing k n⁄k])) :
    frobExtDeriv p k (PolyRing k n) q (cartierHomotopyP p k hk n q ω) +
      cartierHomotopyP p k hk n (q + 1) (frobExtDeriv p k (PolyRing k n) (q + 1) ω) =
      ω - cartierInvP p k hk n (q + 1) (cartierProjP p k hk n (q + 1) ω) := by
  refine LinearMap.congr_fun
    (f := frobExtDeriv p k (PolyRing k n) q ∘ₗ cartierHomotopyP p k hk n q +
      cartierHomotopyP p k hk n (q + 1) ∘ₗ frobExtDeriv p k (PolyRing k n) (q + 1))
    (g := LinearMap.id - cartierInvP p k hk n (q + 1) ∘ₗ cartierProjP p k hk n (q + 1)) ?_ ω
  refine (frobPolyOmegaBasis p k hk n (q + 1)).ext fun ⟨β, s⟩ ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  let bad := Finset.univ.filter (isBadIndex p β s.val)
  by_cases hne : bad.Nonempty
  · have hβ_ne : β ≠ cartierExp p s.val := fun heq ↦
      hne.ne_empty ((badSet_empty_iff p β s.val).mpr heq)
    have hproj :
        cartierProjP p k hk n (q + 1) (frobPolyOmegaBasis p k hk n (q + 1) (β, s)) = 0 := by
      rw [cartierProjP, Module.Basis.constr_basis, ite_eq_right (fun h ↦ absurd h hβ_ne)]
    have hR : frobPolyOmegaBasis p k hk n (q + 1) (β, s) -
        cartierInvP p k hk n (q + 1)
          (cartierProjP p k hk n (q + 1) (frobPolyOmegaBasis p k hk n (q + 1) (β, s))) =
        frobPolyOmegaBasis p k hk n (q + 1) (β, s) := by rw [hproj, map_zero, sub_zero]
    refine Eq.trans ?_ hR.symm
    let r₀ := bad.min' hne
    have hr₀_bad : isBadIndex p β s.val r₀ := (Finset.mem_filter.mp (Finset.min'_mem bad hne)).2
    have hr₀_min : ∀ i, isBadIndex p β s.val i → r₀ ≤ i := fun i hi ↦
      Finset.min'_le bad i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    by_cases hr₀s : r₀ ∈ s.val
    · have hr₀_lt : (β r₀).1 < p - 1 := by
        rcases hr₀_bad with ⟨hns, _⟩ | ⟨_, hne1⟩
        · exact absurd hr₀s hns
        · have := (β r₀).2; omega
      refine (congrArg₂ (· + ·)
        (frobExtDeriv_cartierHomotopyP_of_mem p k hk n q β s r₀ ⟨hne, rfl⟩ hr₀s hr₀_lt)
        (cartierHomotopyP_frobExtDeriv_of_mem p k hk n q β s r₀ hr₀_bad hr₀_min hr₀s hr₀_lt)).trans
        ?_
      rw [add_assoc, ← Finset.sum_add_distrib]
      refine add_eq_left.mpr (Finset.sum_eq_zero fun j hj_er ↦ ?_)
      have hne_jr : j ≠ r₀ := (Finset.mem_erase.mp hj_er).1
      by_cases hj : j ∉ s.val ∧ (β j).1 ≠ 0
      · have hrj : r₀ < j := lt_of_le_of_ne (hr₀_min j (Or.inl hj)) (Ne.symm hne_jr)
        exact (congrArg₂ (· + ·) (dite_eq_left hj) (dite_eq_left hj)).trans
          (zsmul_add_zsmul_eq_zero (insertSign_erase_comm hrj hr₀s) _)
      · exact (congrArg₂ (· + ·) (dite_eq_right_of_eq_false (eq_false hj))
          (dite_eq_right_of_eq_false (eq_false hj))).trans (add_zero 0)
    · have h0 := cartierHomotopyP_basis_zero_of_not_mem p k hk n q β s r₀ ⟨hne, rfl⟩ hr₀s
      refine (congrArg (· + _) ((congrArg _ h0).trans (map_zero _))).trans ?_
      exact (zero_add _).trans
        (cartierHomotopyP_frobExtDeriv_of_not_mem p k hk n (q + 1) β s r₀ hr₀_bad hr₀_min hr₀s)
  · have hβ_eq : β = cartierExp p s.val :=
      (badSet_empty_iff p β s.val).mp (Finset.not_nonempty_iff_eq_empty.mp hne)
    subst hβ_eq
    exact cartier_homotopy_succ_good p k hk n q s

end CartierPoly

end

end AlgebraicGeometry
