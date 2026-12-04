/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Infinitary.PositiveHierarchy
public import TauCeti.ModelTheory.Scott.Sentence

import TauCeti.ModelTheory.Scott.Isomorphism

/-!
# $\Sigma_\alpha$ Tuple Equivalence, Scott Sentences, and $\Sigma_\alpha$ Orbit Definability

This module develops $\Sigma_\alpha$ and $\Pi_\alpha$ tuple equivalence, Scott sentences over
countable signatures, Karp's tuple back-and-forth isomorphism theorem over arbitrary first-order
signatures (allowing function symbols, constants, and empty carriers), and the four-way equivalence
between $\Sigma_\alpha$-definability of automorphism orbits and $\Sigma_\alpha$ isolation of
nonempty $\Pi_\alpha$-definable subsets on countable structures. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `FirstOrder.Language.SigmaEquiv`, `FirstOrder.Language.PiEquiv`: $\Sigma_\alpha$ and
  $\Pi_\alpha$ tuple equivalence across $\mathcal{L}$-structures in arbitrary universes.
* `FirstOrder.Language.IsScottSentence`: predicate asserting that an $\mathcal{L}_{\omega_1\omega}$
  sentence characterizes a structure $M$ up to isomorphism among countable structures in universe
  $w'$.
* `FirstOrder.Language.natConstScottSentence`: explicit Scott sentence for $\mathbb{N}$ over
  `FirstOrder.Language.constantsOn ℕ`.
* `FirstOrder.Language.HasSigmaDefinableOrbits`,
  `FirstOrder.Language.HasSigmaFormulaIsolation`, `FirstOrder.Language.HasSigmaPiIsolation`,
  `FirstOrder.Language.HasSigmaEquivOrbits`: $\Sigma_\alpha$-definable automorphism orbits,
  $\Sigma_\alpha$ isolation of nonempty $\mathcal{L}_{\omega_1\omega}$- and $\Pi_\alpha$-definable
  sets, and $\Sigma_\alpha$-definable $\Sigma_\alpha$-equivalence classes coinciding with
  automorphism orbits.

## Main results

* `FirstOrder.Language.sigmaEquiv_iff_piEquiv`, `FirstOrder.Language.SigmaEquiv.of_equiv`:
  equivalence between $\Sigma_\alpha$ and $\Pi_\alpha$ tuple equivalence via De Morgan negation
  duality, and isomorphism invariance of $\Sigma_\alpha$ and $\Pi_\alpha$ tuple equivalence.
* `FirstOrder.Language.exists_equiv_comp_eq_of_tupleBackAndForth`: Karp's tuple back-and-forth
  extension theorem over arbitrary first-order signatures and countable (possibly empty) carriers.
* `FirstOrder.Language.exists_isScottSentence`,
  `FirstOrder.Language.isScottSentence_scottSentenceAt`,
  `FirstOrder.Language.isScottSentence_scottSentence`,
  `FirstOrder.Language.realize_natConstScottSentence_iff`,
  `FirstOrder.Language.isScottSentence_natConstScottSentence`,
  `FirstOrder.Language.not_isScottSentence_top_constantsOn_nat`: Scott sentence existence and
  bridges to `TauCeti.scottSentenceAt` and `TauCeti.scottSentence`, plus the explicit witness for
  $\mathbb{N}$ over `FirstOrder.Language.constantsOn ℕ`.
* `FirstOrder.Language.hasSigmaDefinableOrbits_tfae`,
  `FirstOrder.Language.HasSigmaDefinableOrbits.exists_isSigma_realize_iff_of_autInvariant`:
  four-way `List.TFAE` equivalence between $\Sigma_\alpha$ orbit definability and $\Sigma_\alpha$
  set isolation on countable structures ($1 \le \alpha$), $\Sigma_\alpha$-definability of all
  automorphism-invariant subsets of $M^n$, and positive/negative witnesses on $\mathbb{N}$ at
  $\alpha = 1$.

## References

* C. R. Karp, *Finite-quantifier equivalence*, in *The Theory of Models* (1965), North-Holland,
  Amsterdam, pp. 407–412.
* D. S. Scott, *Logic with denumerably long formulas and finite strings of quantifiers*, in
  *The Theory of Models* (1965), North-Holland, Amsterdam, pp. 329–341.
* H. J. Keisler, *Model Theory for Infinitary Logic* (1971), Studies in Logic and the Foundations
  of Mathematics 62, North-Holland, Amsterdam, ISBN 0-7204-2258-2.
* W. Hodges, *Model Theory* (1993), Cambridge University Press, Ch. 3,
  doi:10.1017/CBO9780511551574, ISBN 978-0-521-30442-9.
* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Springer-Verlag, New
  York, Section 16.C, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9, MR1321597.
* D. Marker, *Lectures on Infinitary Model Theory* (2016), Lecture Notes in Logic 46, Cambridge
  University Press.

## Tags

infinitary logic, Scott sentence, Karp back-and-forth, automorphism orbit, positive hierarchy
-/

public section
open scoped Ordinal FirstOrder

namespace FirstOrder.Language

/-! ### 1. $\Sigma_\alpha$ and $\Pi_\alpha$ tuple equivalence -/

section SigmaPiEquiv
universe u v w w' w''
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- Two $n$-tuples $a \in M^n$ and $b \in N^n$ are $\Sigma_\alpha$-equivalent when they satisfy the
same parameter-free $n$-ary $\Sigma_\alpha$ formulas of $\mathcal{L}_{\omega_1\omega}$. -/
@[expose] def SigmaEquiv (α : Ordinal.{0}) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.BoundedFormulaω Empty n, φ.IsSigma α →
    (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)

/-- Definitional unfolding of `SigmaEquiv`. -/
theorem sigmaEquiv_def (α : Ordinal.{0}) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    SigmaEquiv (L := L) α a b = ∀ φ : L.BoundedFormulaω Empty n, φ.IsSigma α →
      (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := rfl

/-- Characterization of $\Sigma_\alpha$-equivalence of $n$-tuples via realization of all
parameter-free $\Sigma_\alpha$ formulas. -/
@[grind =]
theorem sigmaEquiv_iff {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    SigmaEquiv (L := L) α a b ↔ ∀ φ : L.BoundedFormulaω Empty n, φ.IsSigma α →
      (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := Iff.rfl

/-- Two $n$-tuples $a \in M^n$ and $b \in N^n$ are $\Pi_\alpha$-equivalent when they satisfy the
same parameter-free $n$-ary $\Pi_\alpha$ formulas of $\mathcal{L}_{\omega_1\omega}$. -/
@[expose] def PiEquiv (α : Ordinal.{0}) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.BoundedFormulaω Empty n, φ.IsPi α →
    (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)

/-- Definitional unfolding of `PiEquiv`. -/
theorem piEquiv_def (α : Ordinal.{0}) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    PiEquiv (L := L) α a b = ∀ φ : L.BoundedFormulaω Empty n, φ.IsPi α →
      (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := rfl

/-- Characterization of $\Pi_\alpha$-equivalence of $n$-tuples via realization of all
parameter-free $\Pi_\alpha$ formulas. -/
@[grind =]
theorem piEquiv_iff {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    PiEquiv (L := L) α a b ↔ ∀ φ : L.BoundedFormulaω Empty n, φ.IsPi α →
      (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := Iff.rfl

/-- Every pair of $n$-tuples is vacuously $\Sigma_0$-equivalent since no formula is in
$\Sigma_0$. -/
theorem sigmaEquiv_zero {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    SigmaEquiv (L := L) 0 a b :=
  fun _ hφ ↦ absurd hφ BoundedFormulaInf.not_isSigma_zero

/-- Every pair of $n$-tuples is vacuously $\Pi_0$-equivalent since no formula is in $\Pi_0$. -/
theorem piEquiv_zero {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    PiEquiv (L := L) 0 a b :=
  fun _ hφ ↦ absurd hφ BoundedFormulaInf.not_isPi_zero

/-- Reflexivity of $\Sigma_\alpha$ tuple equivalence. -/
@[refl]
protected theorem SigmaEquiv.refl (α : Ordinal.{0}) {n : ℕ} (a : Fin n → M) :
    SigmaEquiv (L := L) α a a := fun _ _ ↦ Iff.rfl

/-- Symmetry of $\Sigma_\alpha$ tuple equivalence. -/
@[symm]
protected theorem SigmaEquiv.symm {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : SigmaEquiv (L := L) α a b) : SigmaEquiv (L := L) α b a :=
  fun φ hφ ↦ (h φ hφ).symm

/-- Transitivity of $\Sigma_\alpha$ tuple equivalence. -/
@[trans]
protected theorem SigmaEquiv.trans {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M}
    {b : Fin n → N} {c : Fin n → P} (hab : SigmaEquiv (L := L) α a b)
    (hbc : SigmaEquiv (L := L) α b c) : SigmaEquiv (L := L) α a c :=
  fun φ hφ ↦ (hab φ hφ).trans (hbc φ hφ)

/-- Reflexivity of $\Pi_\alpha$ tuple equivalence. -/
@[refl]
protected theorem PiEquiv.refl (α : Ordinal.{0}) {n : ℕ} (a : Fin n → M) :
    PiEquiv (L := L) α a a := fun _ _ ↦ Iff.rfl

/-- Symmetry of $\Pi_\alpha$ tuple equivalence. -/
@[symm]
protected theorem PiEquiv.symm {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : PiEquiv (L := L) α a b) : PiEquiv (L := L) α b a :=
  fun φ hφ ↦ (h φ hφ).symm

/-- Transitivity of $\Pi_\alpha$ tuple equivalence. -/
@[trans]
protected theorem PiEquiv.trans {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    {c : Fin n → P} (hab : PiEquiv (L := L) α a b) (hbc : PiEquiv (L := L) α b c) :
    PiEquiv (L := L) α a c :=
  fun φ hφ ↦ (hab φ hφ).trans (hbc φ hφ)

/-- $\Sigma_\beta$-equivalence implies $\Sigma_\alpha$-equivalence whenever $\alpha \le \beta$. -/
theorem SigmaEquiv.anti {α β : Ordinal.{0}} (hαβ : α ≤ β) {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : SigmaEquiv (L := L) β a b) : SigmaEquiv (L := L) α a b :=
  fun φ hφ ↦ h φ (.mono hαβ hφ)

/-- $\Pi_\beta$-equivalence implies $\Pi_\alpha$-equivalence whenever $\alpha \le \beta$. -/
theorem PiEquiv.anti {α β : Ordinal.{0}} (hαβ : α ≤ β) {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : PiEquiv (L := L) β a b) : PiEquiv (L := L) α a b :=
  fun φ hφ ↦ h φ (.mono hαβ hφ)

/-- $\Sigma_\alpha$-equivalence is preserved under relabeling of bound tuple coordinates. -/
theorem SigmaEquiv.comp {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : SigmaEquiv (L := L) α a b) {k : ℕ} (ρ : Fin k → Fin n) :
    SigmaEquiv (L := L) α (a ∘ ρ) (b ∘ ρ) := by
  intro φ hφ
  simpa only [BoundedFormulaInf.realize_mapBound] using h (φ.mapBound ρ) (hφ.mapBound ρ)

/-- $\Pi_\alpha$-equivalence is preserved under relabeling of bound tuple coordinates. -/
theorem PiEquiv.comp {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : PiEquiv (L := L) α a b) {k : ℕ} (ρ : Fin k → Fin n) :
    PiEquiv (L := L) α (a ∘ ρ) (b ∘ ρ) := by
  intro φ hφ
  simpa only [BoundedFormulaInf.realize_mapBound] using h (φ.mapBound ρ) (hφ.mapBound ρ)

/-- Every $\mathcal{L}$-isomorphism $g : M \simeq_{\mathcal{L}} N$ carries each tuple $a$ to a
$\Sigma_\alpha$-equivalent tuple $g \circ a$. -/
theorem SigmaEquiv.of_equiv (g : M ≃[L] N) (α : Ordinal.{0}) {n : ℕ} (a : Fin n → M) :
    SigmaEquiv (L := L) α a (g ∘ a) := by
  intro φ _
  have hg := StrongHomClass.realize_boundedFormulaInf g φ (v := Empty.elim) (xs := a)
  simpa only [Subsingleton.elim (g ∘ (Empty.elim : Empty → M)) Empty.elim] using hg.symm

/-- Every $\mathcal{L}$-isomorphism $g : M \simeq_{\mathcal{L}} N$ carries each tuple $a$ to a
$\Pi_\alpha$-equivalent tuple $g \circ a$. -/
theorem PiEquiv.of_equiv (g : M ≃[L] N) (α : Ordinal.{0}) {n : ℕ} (a : Fin n → M) :
    PiEquiv (L := L) α a (g ∘ a) := by
  intro φ _
  have hg := StrongHomClass.realize_boundedFormulaInf g φ (v := Empty.elim) (xs := a)
  simpa only [Subsingleton.elim (g ∘ (Empty.elim : Empty → M)) Empty.elim] using hg.symm

private theorem realize_not_of_forall_ulift {Q : Type w} [L.Structure Q] {n : ℕ}
    {ψ φ : L.BoundedFormulaω Empty n}
    (hnot : ∀ (R : Type (max w w')) [L.Structure R] (v : Empty → R) (xs : Fin n → R),
      ψ.Realize v xs ↔ ¬ φ.Realize v xs)
    (xs : Fin n → Q) :
    ψ.Realize Empty.elim xs ↔ ¬ φ.Realize Empty.elim xs := by
  let _ : L.Structure (ULift.{w'} Q) := _root_.Equiv.inducedStructure _root_.Equiv.ulift.symm
  let e : Q ≃[L] ULift.{w'} Q := _root_.Equiv.inducedStructureEquiv _root_.Equiv.ulift.symm
  have hψ := StrongHomClass.realize_boundedFormulaInf e ψ (v := Empty.elim) (xs := xs)
  have hφ := StrongHomClass.realize_boundedFormulaInf e φ (v := Empty.elim) (xs := xs)
  rw [Subsingleton.elim (e ∘ (Empty.elim : Empty → Q)) Empty.elim] at hψ hφ
  exact hψ.symm.trans ((hnot (ULift.{w'} Q) Empty.elim (e ∘ xs)).trans (not_iff_not.mpr hφ))

/-- **Equivalence of $\Sigma_\alpha$ and $\Pi_\alpha$ tuple equivalence.** Across any two
$\mathcal{L}$-structures in arbitrary universes and at every ordinal $\alpha$, two tuples are
$\Sigma_\alpha$-equivalent if and only if they are $\Pi_\alpha$-equivalent. -/
theorem sigmaEquiv_iff_piEquiv {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    SigmaEquiv (L := L) α a b ↔ PiEquiv (L := L) α a b := by
  refine ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · obtain ⟨ψ, hψ, hnot⟩ :=
      BoundedFormulaInf.IsPi.exists_isSigma_realize_not_iff.{u, v, 0, max w w'} hφ
    have ha := realize_not_of_forall_ulift.{u, v, w, w'} hnot a
    have hb := realize_not_of_forall_ulift.{u, v, w', w} hnot b
    exact not_iff_not.mp (ha.symm.trans ((h ψ hψ).trans hb))
  · have hnot := h φ.not (.negSigma hφ)
    simp only [BoundedFormulaInf.realize_not] at hnot
    exact not_iff_not.mp hnot

end SigmaPiEquiv

/-! ### 2. Tuple back-and-forth isomorphism over arbitrary signatures and Scott sentences -/

section TupleBackAndForth
universe u v w w'
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

private def prefixCast {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : Fin (n + k₁) → Fin (n + k₂) :=
  fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_left h n)⟩

/-- **Karp's tuple back-and-forth isomorphism theorem over arbitrary signatures.** Let $M$ and $N$
be countable $\mathcal{L}$-structures (allowing function symbols, constants, and empty carriers),
and let $(R_m)_{m \in \mathbb{N}}$ be an arity-graded family of relations on finite tuples closed
under coordinate relabeling, preserving equality, flat function graphs, and atomic relations, and
satisfying one-element forth and back extension. Then every related tuple pair $(a, b) \in R_n$
extends to an $\mathcal{L}$-isomorphism $g : M \simeq_{\mathcal{L}} N$ with $g \circ a = b$. -/
theorem exists_equiv_comp_eq_of_tupleBackAndForth [Countable M] [Countable N]
    (R : ∀ m : ℕ, (Fin m → M) → (Fin m → N) → Prop)
    (hrelab : ∀ {m : ℕ} {u : Fin m → M} {v : Fin m → N}, R m u v →
      ∀ {k : ℕ} (ρ : Fin k → Fin m), R k (u ∘ ρ) (v ∘ ρ))
    (heq : ∀ {m : ℕ} {u : Fin m → M} {v : Fin m → N}, R m u v →
      ∀ i j : Fin m, u i = u j ↔ v i = v j)
    (hfun : ∀ {m : ℕ} {u : Fin m → M} {v : Fin m → N}, R m u v →
      ∀ {l : ℕ} (f : L.Functions l) (idx : Fin l → Fin m) (j : Fin m),
        Structure.funMap f (u ∘ idx) = u j ↔ Structure.funMap f (v ∘ idx) = v j)
    (hrel : ∀ {m : ℕ} {u : Fin m → M} {v : Fin m → N}, R m u v →
      ∀ {l : ℕ} (r : L.Relations l) (idx : Fin l → Fin m),
        Structure.RelMap r (u ∘ idx) ↔ Structure.RelMap r (v ∘ idx))
    (hforth : ∀ {m : ℕ} {u : Fin m → M} {v : Fin m → N}, R m u v →
      ∀ c : M, ∃ d : N, R (m + 1) (Fin.snoc u c) (Fin.snoc v d))
    (hback : ∀ {m : ℕ} {u : Fin m → M} {v : Fin m → N}, R m u v →
      ∀ d : N, ∃ c : M, R (m + 1) (Fin.snoc u c) (Fin.snoc v d))
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} (hab : R n a b) :
    ∃ g : M ≃[L] N, g ∘ a = b := by
  classical
  -- Step 1: Handle the empty carrier case by vacuity and 0-ary relation preservation.
  by_cases hM : IsEmpty M
  · have hN : IsEmpty N := ⟨fun d ↦ let ⟨c, _⟩ := hback hab d; isEmptyElim c⟩
    have h0 : R 0 (a ∘ Fin.elim0) (b ∘ Fin.elim0) := hrelab hab Fin.elim0
    let g : M ≃[L] N :=
      { toEquiv := _root_.Equiv.equivOfIsEmpty M N
        map_fun' := fun {_} f x ↦ isEmptyElim (Structure.funMap f x)
        map_rel' := fun {l} r x ↦ by
          cases l with
          | zero =>
            have hr := (hrel h0 r id).symm
            have hb0 : (b ∘ Fin.elim0) ∘ id = (_root_.Equiv.equivOfIsEmpty M N) ∘ x :=
              Subsingleton.elim _ _
            have ha0 : (a ∘ Fin.elim0) ∘ id = x := Subsingleton.elim _ _
            rwa [hb0, ha0] at hr
          | succ _ => exact isEmptyElim (x 0) }
    exact ⟨g, funext fun i ↦ isEmptyElim (a i)⟩
  · -- Step 2: Enumerate M and N and build an alternating back-and-forth tuple chain.
    rw [not_isEmpty_iff] at hM
    have hN : Nonempty N := let ⟨c⟩ := hM; let ⟨d, _⟩ := hforth hab c; ⟨d⟩
    obtain ⟨eM, heM⟩ := exists_surjective_nat M
    obtain ⟨eN, heN⟩ := exists_surjective_nat N
    let step : ∀ k : ℕ,
        { p : (Fin (n + k) → M) × (Fin (n + k) → N) // R (n + k) p.1 p.2 } →
        { p : (Fin (n + (k + 1)) → M) × (Fin (n + (k + 1)) → N) // R (n + (k + 1)) p.1 p.2 } :=
      fun k ih ↦
        if k % 2 = 0 then
          let h := hforth ih.2 (eM (k / 2))
          ⟨(Fin.snoc ih.1.1 (eM (k / 2)), Fin.snoc ih.1.2 h.choose), h.choose_spec⟩
        else
          let h := hback ih.2 (eN (k / 2))
          ⟨(Fin.snoc ih.1.1 h.choose, Fin.snoc ih.1.2 (eN (k / 2))), h.choose_spec⟩
    let chain : ∀ k : ℕ, { p : (Fin (n + k) → M) × (Fin (n + k) → N) // R (n + k) p.1 p.2 } :=
      Nat.rec ⟨(a, b), hab⟩ step
    let u : ∀ k : ℕ, Fin (n + k) → M := fun k ↦ (chain k).1.1
    let v : ∀ k : ℕ, Fin (n + k) → N := fun k ↦ (chain k).1.2
    have hR : ∀ k : ℕ, R (n + k) (u k) (v k) := fun k ↦ (chain k).2
    -- Step 3: Establish prefix coherence, cross-stage equality, and surjectivity on M and N.
    have u_step : ∀ (k : ℕ) (i : Fin (n + k)), u (k + 1) i.castSucc = u k i := by
      intro k i; change (step k (chain k)).1.1 i.castSucc = (chain k).1.1 i
      dsimp only [step]; split_ifs <;> · dsimp only; rw [Fin.snoc_castSucc]
    have v_step : ∀ (k : ℕ) (i : Fin (n + k)), v (k + 1) i.castSucc = v k i := by
      intro k i; change (step k (chain k)).1.2 i.castSucc = (chain k).1.2 i
      dsimp only [step]; split_ifs <;> · dsimp only; rw [Fin.snoc_castSucc]
    have u_le : ∀ {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (i : Fin (n + k₁)),
        u k₂ (prefixCast h i) = u k₁ i := by
      intro k₁ k₂ h; induction h with
      | refl => intro i; rfl
      | @step m hm ih =>
        intro i
        have hcast : prefixCast (Nat.le_succ_of_le hm) i = (prefixCast hm i).castSucc := rfl
        rw [hcast, u_step, ih]
    have v_le : ∀ {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (i : Fin (n + k₁)),
        v k₂ (prefixCast h i) = v k₁ i := by
      intro k₁ k₂ h; induction h with
      | refl => intro i; rfl
      | @step m hm ih =>
        intro i
        have hcast : prefixCast (Nat.le_succ_of_le hm) i = (prefixCast hm i).castSucc := rfl
        rw [hcast, v_step, ih]
    have cross_eq : ∀ {k₁ k₂ : ℕ} (i₁ : Fin (n + k₁)) (i₂ : Fin (n + k₂)),
        u k₁ i₁ = u k₂ i₂ ↔ v k₁ i₁ = v k₂ i₂ := by
      intro k₁ k₂ i₁ i₂
      let K := max k₁ k₂
      have h1 : k₁ ≤ K := le_max_left k₁ k₂
      have h2 : k₂ ≤ K := le_max_right k₁ k₂
      rw [← u_le h1 i₁, ← u_le h2 i₂, ← v_le h1 i₁, ← v_le h2 i₂]
      exact heq (hR K) (prefixCast h1 i₁) (prefixCast h2 i₂)
    have hsurjM : ∀ x : M, ∃ p : Σ k : ℕ, Fin (n + k), u p.1 p.2 = x := by
      intro x; obtain ⟨t, rfl⟩ := heM x
      refine ⟨⟨2 * t + 1, Fin.last (n + 2 * t)⟩, ?_⟩
      change (step (2 * t) (chain (2 * t))).1.1 (Fin.last (n + 2 * t)) = eM t
      dsimp only [step]; split_ifs with hmod
      · exact (Fin.snoc_last (α := fun _ ↦ M) _ _).trans (congrArg eM (by omega))
      · omega
    have hsurjN : ∀ y : N, ∃ p : Σ k : ℕ, Fin (n + k), v p.1 p.2 = y := by
      intro y; obtain ⟨t, rfl⟩ := heN y
      refine ⟨⟨2 * t + 2, Fin.last (n + (2 * t + 1))⟩, ?_⟩
      change (step (2 * t + 1) (chain (2 * t + 1))).1.2 (Fin.last (n + (2 * t + 1))) = eN t
      dsimp only [step]; split_ifs with hmod
      · omega
      · exact (Fin.snoc_last (α := fun _ ↦ N) _ _).trans (congrArg eN (by omega))
    -- Step 4: Assemble the isomorphism M ≃[L] N and verify g ∘ a = b.
    let toFun : M → N := fun x ↦ v (hsurjM x).choose.1 (hsurjM x).choose.2
    let invFun : N → M := fun y ↦ u (hsurjN y).choose.1 (hsurjN y).choose.2
    have toFun_u : ∀ (k : ℕ) (i : Fin (n + k)), toFun (u k i) = v k i :=
      fun k i ↦ (cross_eq _ _).mp (hsurjM (u k i)).choose_spec
    have invFun_v : ∀ (k : ℕ) (i : Fin (n + k)), invFun (v k i) = u k i :=
      fun k i ↦ (cross_eq _ _).mpr (hsurjN (v k i)).choose_spec
    have htuple : ∀ {l : ℕ} (x : Fin l → M),
        ∃ (K : ℕ) (idx : Fin l → Fin (n + K)), u K ∘ idx = x := by
      intro l; induction l with
      | zero => exact fun x ↦ ⟨0, Fin.elim0, funext fun i ↦ Fin.elim0 i⟩
      | succ l ih =>
        intro x
        obtain ⟨K₁, idx₁, h₁⟩ := ih (Fin.init x)
        obtain ⟨⟨K₂, i₂⟩, h₂⟩ := hsurjM (x (Fin.last l))
        let K := max K₁ K₂
        have hle₁ : K₁ ≤ K := le_max_left K₁ K₂
        have hle₂ : K₂ ≤ K := le_max_right K₁ K₂
        refine ⟨K, Fin.snoc (prefixCast hle₁ ∘ idx₁) (prefixCast hle₂ i₂), ?_⟩
        funext j; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · simp only [Function.comp_apply, Fin.snoc_last, u_le hle₂ i₂, h₂]
        · simp only [Function.comp_apply, Fin.snoc_castSucc, u_le hle₁ (idx₁ j₀)]
          exact congrFun h₁ j₀
    have toFun_comp : ∀ {l : ℕ} {K : ℕ} {idx : Fin l → Fin (n + K)},
        toFun ∘ (u K ∘ idx) = v K ∘ idx :=
      funext fun j ↦ toFun_u _ _
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by obtain ⟨⟨k, i⟩, rfl⟩ := hsurjM x; rw [toFun_u, invFun_v]
      right_inv := fun y ↦ by obtain ⟨⟨k, i⟩, rfl⟩ := hsurjN y; rw [invFun_v, toFun_u]
      map_fun' := fun {l} f x ↦ by
        obtain ⟨K₁, idx₁, rfl⟩ := htuple x
        obtain ⟨⟨K₂, j₂⟩, hj₂⟩ := hsurjM (Structure.funMap f (u K₁ ∘ idx₁))
        let K := max K₁ K₂
        have hle₁ : K₁ ≤ K := le_max_left K₁ K₂
        have hle₂ : K₂ ≤ K := le_max_right K₁ K₂
        let idx : Fin l → Fin (n + K) := prefixCast hle₁ ∘ idx₁
        let j : Fin (n + K) := prefixCast hle₂ j₂
        have hux : u K ∘ idx = u K₁ ∘ idx₁ := funext fun r ↦ u_le hle₁ (idx₁ r)
        have huj : Structure.funMap f (u K ∘ idx) = u K j := by rw [hux, u_le hle₂ j₂, hj₂]
        have hvj := (hfun (hR K) f idx j).mp huj
        change toFun (Structure.funMap f (u K₁ ∘ idx₁)) =
          Structure.funMap f (toFun ∘ (u K₁ ∘ idx₁))
        rw [← hux, huj, toFun_u, toFun_comp, hvj]
      map_rel' := fun {l} r x ↦ by
        obtain ⟨K, idx, rfl⟩ := htuple x
        rw [toFun_comp]
        exact (hrel (hR K) r idx).symm }, funext fun i ↦ toFun_u 0 i⟩

end TupleBackAndForth

section ScottSentence

/-- An $\mathcal{L}_{\omega_1\omega}$ sentence $\sigma$ is a **Scott sentence** for $M$ (with
respect to countable models in universe $w'$) when $M \models \sigma$ and the countable models of
$\sigma$ in universe $w'$ are precisely the isomorphic copies of $M$. -/
@[expose] def IsScottSentence.{u, v, w, w'} {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (σ : L.Sentenceω) : Prop :=
  SentenceInf.Realize σ M ∧
    ∀ (N : Type w') [L.Structure N] [Countable N],
      SentenceInf.Realize σ N ↔ Nonempty (M ≃[L] N)

/-- Definitional unfolding of `IsScottSentence`. -/
theorem isScottSentence_def.{u, v, w, w'} {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (σ : L.Sentenceω) :
    IsScottSentence.{u, v, w, w'} M σ =
      (SentenceInf.Realize σ M ∧
        ∀ (N : Type w') [L.Structure N] [Countable N],
          SentenceInf.Realize σ N ↔ Nonempty (M ≃[L] N)) := rfl

/-- Characterization of when $\sigma$ is a Scott sentence for $M$ among countable models in
universe $w'$. -/
@[grind =]
theorem isScottSentence_iff.{u, v, w, w'} {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ : L.Sentenceω} :
    IsScottSentence.{u, v, w, w'} M σ ↔
      SentenceInf.Realize σ M ∧
        ∀ (N : Type w') [L.Structure N] [Countable N],
          SentenceInf.Realize σ N ↔ Nonempty (M ≃[L] N) := Iff.rfl

/-- **Scott sentence existence over countable signatures.** Every countable structure over a
countable signature admits an $\mathcal{L}_{\omega_1\omega}$ Scott sentence characterizing it up
to isomorphism among countable structures in any target universe $w'$. -/
theorem exists_isScottSentence.{u, v, w, w'} {L : Language.{u, v}}
    [Countable (Σ k, L.Functions k)] [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] :
    ∃ σ : L.Sentenceω, IsScottSentence.{u, v, w, w'} M σ :=
  TauCeti.scott_isomorphism M

/-- Over a countable relational signature, `TauCeti.scottSentenceAt M α` at any countable
internally stabilizing level $\alpha < \omega_1$ is a Scott sentence for countable $M$. -/
theorem isScottSentence_scottSentenceAt.{u, v, w, w', o} {L : Language.{u, v}}
    [L.IsRelational] [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] {α : Ordinal.{o}} (hα : α < ω₁)
    (hs : TauCeti.SelfStabilizesCompletely (L := L) M α) :
    IsScottSentence.{u, v, w, w'} M (TauCeti.scottSentenceAt (L := L) M α) :=
  ⟨TauCeti.realize_scottSentenceAt_self M hα hs,
    fun N _ _ ↦ TauCeti.realize_scottSentenceAt_iff M hα hs N⟩

/-- Over a countable relational signature, `TauCeti.scottSentence M` is a canonical Scott sentence
for countable $M$. -/
theorem isScottSentence_scottSentence.{u, v, w, w'} {L : Language.{u, v}}
    [L.IsRelational] [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] :
    IsScottSentence.{u, v, w, w'} M (TauCeti.scottSentence (L := L) M) :=
  ⟨TauCeti.realize_scottSentence_self M, fun N _ _ ↦ TauCeti.realize_scottSentence_iff M N⟩

/-- Explicit Scott sentence $\sigma_{\mathbb{N}}$ for $\mathbb{N}$ over the countable constant
signature `FirstOrder.Language.constantsOn ℕ` ($\mathcal{L}_{\mathbb{N}} = \{c_i : i \in
\mathbb{N}\}$ with $c_i^{\mathbb{N}} = i$). -/
@[expose] def natConstScottSentence : (Language.constantsOn ℕ).Sentenceω :=
  (BoundedFormulaInf.iInf fun i : ℕ ↦ BoundedFormulaInf.iInf fun j : ℕ ↦
      if i = j then (⊤ : (Language.constantsOn ℕ).Sentenceω)
      else
        (BoundedFormulaInf.equal
          (Constants.term (cast constantsOn_constants.symm i))
          (Constants.term (cast constantsOn_constants.symm j))).not) ⊓
    (BoundedFormulaInf.iSup fun i : ℕ ↦
      BoundedFormulaInf.equal (.var (.inr (Fin.last 0)))
        (Constants.term (cast constantsOn_constants.symm i) :
          (Language.constantsOn ℕ).Term (Empty ⊕ Fin 1))).all

/-- Definitional unfolding of `natConstScottSentence`. -/
theorem natConstScottSentence_def :
    natConstScottSentence =
      ((BoundedFormulaInf.iInf fun i : ℕ ↦ BoundedFormulaInf.iInf fun j : ℕ ↦
          if i = j then (⊤ : (Language.constantsOn ℕ).Sentenceω)
          else
            (BoundedFormulaInf.equal
              (Constants.term (cast constantsOn_constants.symm i))
              (Constants.term (cast constantsOn_constants.symm j))).not) ⊓
        (BoundedFormulaInf.iSup fun i : ℕ ↦
          BoundedFormulaInf.equal (.var (.inr (Fin.last 0)))
            (Constants.term (cast constantsOn_constants.symm i) :
              (Language.constantsOn ℕ).Term (Empty ⊕ Fin 1))).all) := rfl

/-- On any structure $N$ over `Language.constantsOn ℕ` (of any cardinality), `natConstScottSentence`
holds if and only if $N$ is isomorphic to $\mathbb{N}$. -/
@[simp, grind =]
theorem realize_natConstScottSentence_iff.{w'} (N : Type w')
    [(Language.constantsOn ℕ).Structure N] :
    SentenceInf.Realize natConstScottSentence N ↔
      Nonempty (ℕ ≃[Language.constantsOn ℕ] N) := by
  let cSym : ℕ → (Language.constantsOn ℕ).Constants := cast constantsOn_constants.symm
  let cMap : ℕ → N := fun i ↦ (cSym i : N)
  have hcNat : ∀ i : ℕ, (cSym i : ℕ) = i := fun _ ↦ rfl
  refine ⟨fun h ↦ ?_, fun ⟨g⟩ ↦ ?_⟩
  · rw [natConstScottSentence_def, SentenceInf.realize_inf, SentenceInf.realize_iInf] at h
    obtain ⟨hinj_raw, hsurj_raw⟩ := h
    have hinj : Function.Injective cMap := by
      intro i j hij
      by_contra hne
      have hij_s := hinj_raw i
      rw [SentenceInf.realize_iInf] at hij_s
      have hij_ss := hij_s j
      split_ifs at hij_ss
      rw [SentenceInf.realize_not, SentenceInf.realize_def, FormulaInf.realize_def,
        BoundedFormulaInf.realize_equal, Term.realize_constants, Term.realize_constants] at hij_ss
      exact hij_ss hij
    rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_all] at hsurj_raw
    have hsurj : Function.Surjective cMap := by
      intro y
      have hy := hsurj_raw y
      rw [BoundedFormulaInf.realize_iSup] at hy
      obtain ⟨i, hi⟩ := hy
      rw [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr,
        Fin.snoc_last (α := fun _ ↦ N), Term.realize_constants] at hi
      exact ⟨i, hi.symm⟩
    refine ⟨{
      toEquiv := _root_.Equiv.ofBijective cMap ⟨hinj, hsurj⟩
      map_fun' := fun {l} f x ↦ by
        cases l with
        | zero =>
          change cMap (Structure.funMap (L := Language.constantsOn ℕ) (M := ℕ) (n := 0) f x) =
            Structure.funMap (L := Language.constantsOn ℕ) (M := N) (n := 0) f (cMap ∘ x)
          rw [Subsingleton.elim (cMap ∘ x) default, Subsingleton.elim x default]
          rfl
        | succ _ => exact isEmptyElim f
      map_rel' := fun {_} r _ ↦ Empty.elim r }⟩
  · have hself : SentenceInf.Realize natConstScottSentence ℕ := by
      rw [natConstScottSentence_def, SentenceInf.realize_inf]
      refine ⟨SentenceInf.realize_iInf.mpr fun i ↦ SentenceInf.realize_iInf.mpr fun j ↦ ?_, ?_⟩
      · split_ifs with hij
        · simp only [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_top]
        · rw [SentenceInf.realize_not, SentenceInf.realize_def, FormulaInf.realize_def,
            BoundedFormulaInf.realize_equal, Term.realize_constants, Term.realize_constants]
          exact hij
      · rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_all]
        intro y
        rw [BoundedFormulaInf.realize_iSup]
        exact ⟨y, by rw [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr,
          Fin.snoc_last (α := fun _ ↦ ℕ), Term.realize_constants]; exact (hcNat y).symm⟩
    exact (StrongHomClass.realize_sentenceInf g natConstScottSentence).mp hself

/-- `natConstScottSentence` is a Scott sentence for $\mathbb{N}$ over `Language.constantsOn ℕ`
with respect to countable structures in every universe $w'$. -/
theorem isScottSentence_natConstScottSentence.{w'} :
    IsScottSentence.{0, 0, 0, w'} ℕ natConstScottSentence :=
  ⟨(realize_natConstScottSentence_iff ℕ).mpr ⟨Equiv.refl _ ℕ⟩,
    fun N _ _ ↦ realize_natConstScottSentence_iff N⟩

/-- The tautological sentence $\top$ is not a Scott sentence for $\mathbb{N}$ over
`Language.constantsOn ℕ` in any target universe $w'$. -/
theorem not_isScottSentence_top_constantsOn_nat.{w'} :
    ¬ IsScottSentence.{0, 0, 0, w'} ℕ (⊤ : (Language.constantsOn ℕ).Sentenceω) := by
  intro h
  let _ : (Language.constantsOn ℕ).Structure (ULift.{w'} ℕ) :=
    Language.constantsOn.structure fun _ ↦ ULift.up 0
  have htop : SentenceInf.Realize (⊤ : (Language.constantsOn ℕ).Sentenceω) (ULift.{w'} ℕ) := by
    simp only [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_top]
  obtain ⟨g⟩ := (h.2 (ULift.{w'} ℕ)).mp htop
  have h0 : g 0 = ULift.up 0 := g.map_fun' (n := 0) (0 : ℕ) default
  have h1 : g 1 = ULift.up 0 := g.map_fun' (n := 0) (1 : ℕ) default
  exact Nat.zero_ne_one (g.injective (h0.trans h1.symm))

end ScottSentence

/-! ### 3. Four-way equivalence of $\Sigma_\alpha$ orbit definability and $\Pi_\alpha$ isolation -/

section SigmaOrbits
universe u v w
variable {L : Language.{u, v}}

/-- A structure $M$ has **$\Sigma_\alpha$-definable automorphism orbits** when for every $n \in
\mathbb{N}$ and every $a \in M^n$, the $\mathrm{Aut}_{\mathcal{L}}(M)$-orbit of $a$ is defined in
$M$ by a parameter-free $n$-ary $\Sigma_\alpha$ formula of $\mathcal{L}_{\omega_1\omega}$. -/
@[expose] def HasSigmaDefinableOrbits (α : Ordinal.{0}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormulaω Empty n, φ.IsSigma α ∧
    ∀ b : Fin n → M, φ.Realize Empty.elim b ↔ ∃ g : M ≃[L] M, g ∘ a = b

/-- Definitional unfolding of `HasSigmaDefinableOrbits`. -/
theorem hasSigmaDefinableOrbits_def (α : Ordinal.{0}) (M : Type w) [L.Structure M] :
    HasSigmaDefinableOrbits (L := L) α M =
      ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormulaω Empty n, φ.IsSigma α ∧
        ∀ b : Fin n → M, φ.Realize Empty.elim b ↔ ∃ g : M ≃[L] M, g ∘ a = b := rfl

/-- Characterization of `HasSigmaDefinableOrbits` via $\Sigma_\alpha$-defining formulas for tuple
automorphism orbits. -/
@[grind =]
theorem hasSigmaDefinableOrbits_iff {α : Ordinal.{0}} {M : Type w} [L.Structure M] :
    HasSigmaDefinableOrbits (L := L) α M ↔
      ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormulaω Empty n, φ.IsSigma α ∧
        ∀ b : Fin n → M, φ.Realize Empty.elim b ↔ ∃ g : M ≃[L] M, g ∘ a = b := Iff.rfl

/-- A structure $M$ satisfies **$\Sigma_\alpha$ isolation of nonempty
$\mathcal{L}_{\omega_1\omega}$-definable subsets** when every nonempty parameter-free
$\mathcal{L}_{\omega_1\omega}$-definable subset of $M^n$ contains a nonempty $\Sigma_\alpha$-
definable subset. -/
@[expose] def HasSigmaFormulaIsolation (α : Ordinal.{0}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (ψ : L.BoundedFormulaω Empty n), (∃ b : Fin n → M, ψ.Realize Empty.elim b) →
    ∃ θ : L.BoundedFormulaω Empty n, θ.IsSigma α ∧
      (∃ b : Fin n → M, θ.Realize Empty.elim b) ∧
      ∀ b : Fin n → M, θ.Realize Empty.elim b → ψ.Realize Empty.elim b

/-- Definitional unfolding of `HasSigmaFormulaIsolation`. -/
theorem hasSigmaFormulaIsolation_def (α : Ordinal.{0}) (M : Type w) [L.Structure M] :
    HasSigmaFormulaIsolation (L := L) α M =
      ∀ (n : ℕ) (ψ : L.BoundedFormulaω Empty n), (∃ b : Fin n → M, ψ.Realize Empty.elim b) →
        ∃ θ : L.BoundedFormulaω Empty n, θ.IsSigma α ∧
          (∃ b : Fin n → M, θ.Realize Empty.elim b) ∧
          ∀ b : Fin n → M, θ.Realize Empty.elim b → ψ.Realize Empty.elim b := rfl

/-- Characterization of `HasSigmaFormulaIsolation` via $\Sigma_\alpha$ isolation of nonempty
$\mathcal{L}_{\omega_1\omega}$-definable sets. -/
@[grind =]
theorem hasSigmaFormulaIsolation_iff {α : Ordinal.{0}} {M : Type w} [L.Structure M] :
    HasSigmaFormulaIsolation (L := L) α M ↔
      ∀ (n : ℕ) (ψ : L.BoundedFormulaω Empty n), (∃ b : Fin n → M, ψ.Realize Empty.elim b) →
        ∃ θ : L.BoundedFormulaω Empty n, θ.IsSigma α ∧
          (∃ b : Fin n → M, θ.Realize Empty.elim b) ∧
          ∀ b : Fin n → M, θ.Realize Empty.elim b → ψ.Realize Empty.elim b := Iff.rfl

/-- A structure $M$ satisfies **$\Sigma_\alpha$ isolation of nonempty $\Pi_\alpha$-definable
subsets** when every nonempty parameter-free $\Pi_\alpha$-definable subset of $M^n$ contains a
nonempty $\Sigma_\alpha$-definable subset. -/
@[expose] def HasSigmaPiIsolation (α : Ordinal.{0}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (ψ : L.BoundedFormulaω Empty n), ψ.IsPi α →
    (∃ b : Fin n → M, ψ.Realize Empty.elim b) →
      ∃ θ : L.BoundedFormulaω Empty n, θ.IsSigma α ∧
        (∃ b : Fin n → M, θ.Realize Empty.elim b) ∧
        ∀ b : Fin n → M, θ.Realize Empty.elim b → ψ.Realize Empty.elim b

/-- Definitional unfolding of `HasSigmaPiIsolation`. -/
theorem hasSigmaPiIsolation_def (α : Ordinal.{0}) (M : Type w) [L.Structure M] :
    HasSigmaPiIsolation (L := L) α M =
      ∀ (n : ℕ) (ψ : L.BoundedFormulaω Empty n), ψ.IsPi α →
        (∃ b : Fin n → M, ψ.Realize Empty.elim b) →
          ∃ θ : L.BoundedFormulaω Empty n, θ.IsSigma α ∧
            (∃ b : Fin n → M, θ.Realize Empty.elim b) ∧
            ∀ b : Fin n → M, θ.Realize Empty.elim b → ψ.Realize Empty.elim b := rfl

/-- Characterization of `HasSigmaPiIsolation` via $\Sigma_\alpha$ isolation of nonempty
$\Pi_\alpha$-definable sets. -/
@[grind =]
theorem hasSigmaPiIsolation_iff {α : Ordinal.{0}} {M : Type w} [L.Structure M] :
    HasSigmaPiIsolation (L := L) α M ↔
      ∀ (n : ℕ) (ψ : L.BoundedFormulaω Empty n), ψ.IsPi α →
        (∃ b : Fin n → M, ψ.Realize Empty.elim b) →
          ∃ θ : L.BoundedFormulaω Empty n, θ.IsSigma α ∧
            (∃ b : Fin n → M, θ.Realize Empty.elim b) ∧
            ∀ b : Fin n → M, θ.Realize Empty.elim b → ψ.Realize Empty.elim b := Iff.rfl

/-- A structure $M$ has **$\Sigma_\alpha$-equivalence orbits** when for every $n \in \mathbb{N}$
and every $a \in M^n$, the $\Sigma_\alpha$-equivalence class
$\{b \in M^n \mid (M, a) \equiv_{\Sigma_\alpha} (M, b)\}$ is $\Sigma_\alpha$-definable in $M$ and
coincides with the automorphism orbit $\{g \circ a \mid g \in \mathrm{Aut}_{\mathcal{L}}(M)\}$. -/
@[expose] def HasSigmaEquivOrbits (α : Ordinal.{0}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (a : Fin n → M),
    (∃ φ : L.BoundedFormulaω Empty n, φ.IsSigma α ∧
      ∀ b : Fin n → M, φ.Realize Empty.elim b ↔ SigmaEquiv (L := L) α a b) ∧
    {b : Fin n → M | SigmaEquiv (L := L) α a b} =
      {b : Fin n → M | ∃ g : M ≃[L] M, g ∘ a = b}

/-- Definitional unfolding of `HasSigmaEquivOrbits`. -/
theorem hasSigmaEquivOrbits_def (α : Ordinal.{0}) (M : Type w) [L.Structure M] :
    HasSigmaEquivOrbits (L := L) α M =
      ∀ (n : ℕ) (a : Fin n → M),
        (∃ φ : L.BoundedFormulaω Empty n, φ.IsSigma α ∧
          ∀ b : Fin n → M, φ.Realize Empty.elim b ↔ SigmaEquiv (L := L) α a b) ∧
        {b : Fin n → M | SigmaEquiv (L := L) α a b} =
          {b : Fin n → M | ∃ g : M ≃[L] M, g ∘ a = b} := rfl

/-- Characterization of `HasSigmaEquivOrbits` via $\Sigma_\alpha$-definable $\Sigma_\alpha$-
equivalence classes coinciding with automorphism orbits. -/
@[grind =]
theorem hasSigmaEquivOrbits_iff {α : Ordinal.{0}} {M : Type w} [L.Structure M] :
    HasSigmaEquivOrbits (L := L) α M ↔
      ∀ (n : ℕ) (a : Fin n → M),
        (∃ φ : L.BoundedFormulaω Empty n, φ.IsSigma α ∧
          ∀ b : Fin n → M, φ.Realize Empty.elim b ↔ SigmaEquiv (L := L) α a b) ∧
        {b : Fin n → M | SigmaEquiv (L := L) α a b} =
          {b : Fin n → M | ∃ g : M ≃[L] M, g ∘ a = b} := Iff.rfl

/-- $\Sigma_\alpha$-definable automorphism orbits imply $\Sigma_\alpha$ isolation of all nonempty
$\mathcal{L}_{\omega_1\omega}$-definable subsets (over arbitrary structures and ordinals). -/
theorem HasSigmaDefinableOrbits.hasSigmaFormulaIsolation {α : Ordinal.{0}} {M : Type w}
    [L.Structure M] (h : HasSigmaDefinableOrbits (L := L) α M) :
    HasSigmaFormulaIsolation (L := L) α M := by
  intro n ψ ⟨a, ha⟩
  obtain ⟨φ, hφ_sig, hφ_orb⟩ := h n a
  refine ⟨φ, hφ_sig, ⟨a, (hφ_orb a).mpr ⟨Equiv.refl L M, rfl⟩⟩, fun b hb ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (hφ_orb b).mp hb
  have hg := StrongHomClass.realize_boundedFormulaInf g ψ (v := Empty.elim) (xs := a)
  simpa only [Subsingleton.elim (g ∘ (Empty.elim : Empty → M)) Empty.elim] using hg.mpr ha

/-- $\Sigma_\alpha$ isolation of all nonempty $\mathcal{L}_{\omega_1\omega}$-definable subsets
implies $\Sigma_\alpha$ isolation of all nonempty $\Pi_\alpha$-definable subsets. -/
theorem HasSigmaFormulaIsolation.hasSigmaPiIsolation {α : Ordinal.{0}} {M : Type w}
    [L.Structure M] (h : HasSigmaFormulaIsolation (L := L) α M) :
    HasSigmaPiIsolation (L := L) α M :=
  fun n ψ _ hne ↦ h n ψ hne

/-- If $\Sigma_\alpha$-equivalence classes are $\Sigma_\alpha$-definable and coincide with
automorphism orbits, then all automorphism orbits are $\Sigma_\alpha$-definable. -/
theorem HasSigmaEquivOrbits.hasSigmaDefinableOrbits {α : Ordinal.{0}} {M : Type w}
    [L.Structure M] (h : HasSigmaEquivOrbits (L := L) α M) :
    HasSigmaDefinableOrbits (L := L) α M := by
  intro n a
  obtain ⟨⟨φ, hφ_sig, hφ_iff⟩, hset⟩ := h n a
  exact ⟨φ, hφ_sig, fun b ↦ (hφ_iff b).trans (Set.ext_iff.mp hset b)⟩

private theorem hasSigmaEquivOrbits_of_hasSigmaPiIsolation {α : Ordinal.{0}} (hα : 1 ≤ α)
    {M : Type w} [L.Structure M] [Countable M]
    (h : HasSigmaPiIsolation (L := L) α M) : HasSigmaEquivOrbits (L := L) α M := by
  classical
  -- Step 1: Express the Π_α consequence preorder P x y as a single Π_α formula ψ_x.
  let P : ∀ {m : ℕ}, (Fin m → M) → (Fin m → M) → Prop :=
    fun x y ↦ ∀ χ : L.BoundedFormulaω Empty _, χ.IsPi α →
      χ.Realize Empty.elim x → χ.Realize Empty.elim y
  have hP_def : ∀ {m : ℕ} (x : Fin m → M), ∃ ψ : L.BoundedFormulaω Empty m, ψ.IsPi α ∧
      ∀ z : Fin m → M, ψ.Realize Empty.elim z ↔ P x z := by
    intro m x
    let Bad := { y : Fin m → M // ¬ P x y }
    have hsep : ∀ y : Bad, ∃ χ : L.BoundedFormulaω Empty m,
        χ.IsPi α ∧ χ.Realize Empty.elim x ∧ ¬ χ.Realize Empty.elim y.1 := by
      intro y; have hy := y.2; dsimp only [P] at hy; push Not at hy; exact hy
    choose χ hχ_pi hχ_x hχ_ny using hsep
    let c : TauCeti.IndexCoding Bad ℕ :=
      TauCeti.IndexCoding.ofEncodableWith (Encodable.ofCountable Bad)
    refine ⟨BoundedFormulaInf.iInfAlong c χ, .iInfAlong c hα hχ_pi, fun z ↦ ?_⟩
    rw [BoundedFormulaInf.realize_iInfAlong]
    refine ⟨fun hz ↦ ?_, fun hPz y ↦ hPz (χ y) (hχ_pi y) (hχ_x y)⟩
    by_contra hnz
    exact hχ_ny ⟨z, hnz⟩ (hz ⟨z, hnz⟩)
  -- Step 2: Isolate each P x by a Σ_α formula θ x containing x itself.
  have hθ_ex : ∀ {m : ℕ} (x : Fin m → M), ∃ θ : L.BoundedFormulaω Empty m,
      θ.IsSigma α ∧ θ.Realize Empty.elim x ∧
      ∀ z : Fin m → M, θ.Realize Empty.elim z → P x z := by
    intro m x
    obtain ⟨ψ, hψ_pi, hψ_iff⟩ := hP_def x
    have hxP : P x x := fun _ _ hx ↦ hx
    obtain ⟨θ, hθ_sig, ⟨b₀, hb₀⟩, hθ_sub⟩ := h m ψ hψ_pi ⟨x, (hψ_iff x).mpr hxP⟩
    have hθ_P : ∀ z, θ.Realize Empty.elim z → P x z := fun z hz ↦ (hψ_iff z).mp (hθ_sub z hz)
    refine ⟨θ, hθ_sig, ?_, hθ_P⟩
    by_contra hnx
    have hnot_pi : θ.not.IsPi α := .negSigma hθ_sig
    have hnot_x : θ.not.Realize Empty.elim x := BoundedFormulaInf.realize_not.mpr hnx
    exact BoundedFormulaInf.realize_not.mp (hθ_P b₀ hb₀ θ.not hnot_pi hnot_x) hb₀
  choose θ hθ_sig hθ_self hθ_P using @hθ_ex
  -- Step 3: Show θ x defines the Σ_α-equivalence class of x.
  have hθ_char : ∀ {m : ℕ} (x b : Fin m → M),
      (θ x).Realize Empty.elim b ↔ SigmaEquiv (L := L) α x b := by
    intro m x b
    refine ⟨fun hb ↦ ?_, fun hxb ↦ (hxb (θ x) (hθ_sig x)).mp (hθ_self x)⟩
    have hPxb : P x b := hθ_P x b hb
    have hθb_x : (θ b).Realize Empty.elim x := by
      by_contra hnx
      have hnot_pi : (θ b).not.IsPi α := .negSigma (hθ_sig b)
      have hnot_x : (θ b).not.Realize Empty.elim x := BoundedFormulaInf.realize_not.mpr hnx
      exact BoundedFormulaInf.realize_not.mp (hPxb (θ b).not hnot_pi hnot_x) (hθ_self b)
    have hPbx : P b x := hθ_P b x hθb_x
    exact sigmaEquiv_iff_piEquiv.mpr fun χ hχ ↦ ⟨hPxb χ hχ, hPbx χ hχ⟩
  -- Step 4: Establish back-and-forth extension and conclude orbit equality via Karp's theorem.
  have hforth : ∀ {m : ℕ} {u v : Fin m → M}, SigmaEquiv (L := L) α u v →
      ∀ c : M, ∃ d : M, SigmaEquiv (L := L) α (Fin.snoc u c) (Fin.snoc v d) := by
    intro m u v huv c
    let φ : L.BoundedFormulaω Empty m := (θ (Fin.snoc u c)).ex
    have hφ_sig : φ.IsSigma α := .ex (hθ_sig (Fin.snoc u c))
    have hφ_u : φ.Realize Empty.elim u :=
      BoundedFormulaInf.realize_ex.mpr ⟨c, hθ_self (Fin.snoc u c)⟩
    obtain ⟨d, hd⟩ := BoundedFormulaInf.realize_ex.mp ((huv φ hφ_sig).mp hφ_u)
    exact ⟨d, (hθ_char (Fin.snoc u c) (Fin.snoc v d)).mp hd⟩
  have hbf : ∀ {m : ℕ} {u v : Fin m → M}, SigmaEquiv (L := L) α u v →
      ∃ g : M ≃[L] M, g ∘ u = v := by
    intro m u v huv
    refine exists_equiv_comp_eq_of_tupleBackAndForth
      (fun k x y ↦ SigmaEquiv (L := L) α x y)
      (fun hxy _ ρ ↦ hxy.comp ρ)
      (fun {k x y} hxy i j ↦ by
        simpa only [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr] using
          hxy (.equal (.var (.inr i)) (.var (.inr j))) (.equal hα _ _))
      (fun {k x y} hxy {l} f idx j ↦ by
        have hf := hxy (.equal (.func f fun r ↦ .var (.inr (idx r))) (.var (.inr j)))
          (.equal hα _ _)
        simpa only [BoundedFormulaInf.realize_equal, Term.realize_func, Term.realize_var,
          Sum.elim_inr, Function.comp_def] using hf)
      (fun {k x y} hxy {l} r idx ↦ by
        have hr := hxy (.rel r fun s ↦ .var (.inr (idx s))) (.rel hα _ _)
        simpa only [BoundedFormulaInf.realize_rel, Term.realize_var, Sum.elim_inr,
          Function.comp_def] using hr)
      (fun hxy c ↦ hforth hxy c)
      (fun hxy d ↦ let ⟨c, hc⟩ := hforth hxy.symm d; ⟨c, hc.symm⟩)
      huv
  intro n a
  refine ⟨⟨θ a, hθ_sig a, fun b ↦ hθ_char a b⟩, Set.ext fun b ↦ ?_⟩
  exact ⟨fun hab ↦ hbf hab, fun ⟨g, hg⟩ ↦ hg ▸ SigmaEquiv.of_equiv g α a⟩

/-- **Four-way equivalence (`TFAE`) of $\Sigma_\alpha$ orbit definability and $\Pi_\alpha$ set
isolation.** On any countable $\mathcal{L}$-structure $M$ (over an arbitrary, not necessarily
countable signature $\mathcal{L}$) and any countable ordinal $\alpha \ge 1$, $\Sigma_\alpha$ orbit
definability, $\Sigma_\alpha$ isolation of nonempty $\mathcal{L}_{\omega_1\omega}$-definable sets,
$\Sigma_\alpha$ isolation of nonempty $\Pi_\alpha$-definable sets, and $\Sigma_\alpha$
definability of $\Sigma_\alpha$-equivalence classes coinciding with automorphism orbits are all
equivalent. -/
theorem hasSigmaDefinableOrbits_tfae {α : Ordinal.{0}} (hα : 1 ≤ α)
    (M : Type w) [L.Structure M] [Countable M] :
    List.TFAE
      [HasSigmaDefinableOrbits (L := L) α M,
        HasSigmaFormulaIsolation (L := L) α M,
        HasSigmaPiIsolation (L := L) α M,
        HasSigmaEquivOrbits (L := L) α M] := by
  have hab : HasSigmaDefinableOrbits (L := L) α M → HasSigmaFormulaIsolation (L := L) α M :=
    HasSigmaDefinableOrbits.hasSigmaFormulaIsolation
  have hbc : HasSigmaFormulaIsolation (L := L) α M → HasSigmaPiIsolation (L := L) α M :=
    HasSigmaFormulaIsolation.hasSigmaPiIsolation
  have hcd : HasSigmaPiIsolation (L := L) α M → HasSigmaEquivOrbits (L := L) α M :=
    hasSigmaEquivOrbits_of_hasSigmaPiIsolation hα
  have hda : HasSigmaEquivOrbits (L := L) α M → HasSigmaDefinableOrbits (L := L) α M :=
    HasSigmaEquivOrbits.hasSigmaDefinableOrbits
  refine List.tfae_of_forall (b := HasSigmaDefinableOrbits (L := L) α M) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ hda (hcd (hbc h)), hab⟩
  · exact ⟨fun h ↦ hda (hcd h), fun h ↦ hbc (hab h)⟩
  · exact ⟨hda, fun h ↦ hcd (hbc (hab h))⟩

/-- On any countable structure $M$ and ordinal $\alpha \ge 1$, $\Sigma_\alpha$ orbit definability
is equivalent to $\Sigma_\alpha$ isolation of all nonempty
$\mathcal{L}_{\omega_1\omega}$-definable subsets. -/
theorem hasSigmaDefinableOrbits_iff_hasSigmaFormulaIsolation {α : Ordinal.{0}} (hα : 1 ≤ α)
    {M : Type w} [L.Structure M] [Countable M] :
    HasSigmaDefinableOrbits (L := L) α M ↔ HasSigmaFormulaIsolation (L := L) α M :=
  (hasSigmaDefinableOrbits_tfae hα M).out 1 2

/-- On any countable structure $M$ and ordinal $\alpha \ge 1$, $\Sigma_\alpha$ orbit definability
is equivalent to $\Sigma_\alpha$ isolation of all nonempty $\Pi_\alpha$-definable subsets. -/
theorem hasSigmaDefinableOrbits_iff_hasSigmaPiIsolation {α : Ordinal.{0}} (hα : 1 ≤ α)
    {M : Type w} [L.Structure M] [Countable M] :
    HasSigmaDefinableOrbits (L := L) α M ↔ HasSigmaPiIsolation (L := L) α M :=
  (hasSigmaDefinableOrbits_tfae hα M).out 1 3

/-- On any countable structure $M$ and ordinal $\alpha \ge 1$, $\Sigma_\alpha$ orbit definability
is equivalent to $\Sigma_\alpha$-definability of $\Sigma_\alpha$-equivalence classes coinciding
with automorphism orbits. -/
theorem hasSigmaDefinableOrbits_iff_hasSigmaEquivOrbits {α : Ordinal.{0}} (hα : 1 ≤ α)
    {M : Type w} [L.Structure M] [Countable M] :
    HasSigmaDefinableOrbits (L := L) α M ↔ HasSigmaEquivOrbits (L := L) α M :=
  (hasSigmaDefinableOrbits_tfae hα M).out 1 4

/-- **$\Sigma_\alpha$-definability of all automorphism-invariant subsets.** On a countable
structure $M$ with $\Sigma_\alpha$-definable automorphism orbits ($\alpha \ge 1$), every
$\mathrm{Aut}_{\mathcal{L}}(M)$-invariant subset $S \subseteq M^n$ is defined in $M$ by a
parameter-free $n$-ary $\Sigma_\alpha$ formula of $\mathcal{L}_{\omega_1\omega}$. -/
theorem HasSigmaDefinableOrbits.exists_isSigma_realize_iff_of_autInvariant
    {α : Ordinal.{0}} (hα : 1 ≤ α) {M : Type w} [L.Structure M] [Countable M]
    (horb : HasSigmaDefinableOrbits (L := L) α M) {n : ℕ} (S : Set (Fin n → M))
    (hS : ∀ (g : M ≃[L] M), ∀ a ∈ S, (g ∘ a) ∈ S) :
    ∃ Φ : L.BoundedFormulaω Empty n, Φ.IsSigma α ∧
      ∀ b : Fin n → M, Φ.Realize Empty.elim b ↔ b ∈ S := by
  classical
  choose φ hφ_sig hφ_orb using fun a : ↥S ↦ horb n a.1
  let c : TauCeti.IndexCoding ↥S ℕ :=
    TauCeti.IndexCoding.ofEncodableWith (Encodable.ofCountable ↥S)
  refine ⟨BoundedFormulaInf.iSupAlong c φ, .iSupAlong c hα hφ_sig, fun b ↦ ?_⟩
  rw [BoundedFormulaInf.realize_iSupAlong]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hb ↦ ⟨⟨b, hb⟩, (hφ_orb ⟨b, hb⟩ b).mpr ⟨Equiv.refl L M, rfl⟩⟩⟩
  obtain ⟨g, rfl⟩ := (hφ_orb a b).mp ha
  exact hS g a.1 a.2

end SigmaOrbits

/-! ### 4. Concrete separation witnesses on $\mathbb{N}$ at $\alpha = 1$ -/

section SeparationWitnesses
universe w

private theorem foldr_inf_isSigma1 {n : ℕ} {L' : Language}
    (l : List (L'.BoundedFormulaω Empty n))
    (hl : ∀ ψ ∈ l, ψ.IsSigma 1) : (l.foldr (· ⊓ ·) ⊤).IsSigma 1 := by
  induction l with
  | nil => exact .top le_rfl
  | cons ψ l ih =>
    exact .inf (hl ψ List.mem_cons_self) (ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ))

/-- On $\mathbb{N}$ over the constant signature `Language.constantsOn ℕ` ($c_i^{\mathbb{N}} = i$),
all automorphism orbits (and hence all four equivalent conditions of
`hasSigmaDefinableOrbits_tfae`) are $\Sigma_1$-definable. -/
theorem hasSigmaDefinableOrbits_one_constantsOn_nat :
    HasSigmaDefinableOrbits (L := Language.constantsOn ℕ) 1 ℕ := by
  intro n a
  let cSym : ℕ → (Language.constantsOn ℕ).Constants := cast constantsOn_constants.symm
  let l : List ((Language.constantsOn ℕ).BoundedFormulaω Empty n) :=
    List.ofFn fun r : Fin n ↦ BoundedFormulaInf.equal (.var (.inr r)) (Constants.term (cSym (a r)))
  refine ⟨l.foldr (· ⊓ ·) ⊤, foldr_inf_isSigma1 l fun ψ hψ ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hψ
    exact .equal le_rfl _ _
  · rw [BoundedFormulaInf.realize_foldr_inf]
    refine ⟨fun hb ↦ ⟨Equiv.refl _ ℕ, funext fun r ↦ ?_⟩, fun ⟨g, hg⟩ ψ hψ ↦ ?_⟩
    · have hr := hb _ (List.mem_ofFn.mpr ⟨r, rfl⟩)
      rw [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr,
        Term.realize_constants] at hr
      exact hr.symm
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hψ
      subst hg
      have hg_id : ∀ i : ℕ, g i = i := fun i ↦ HomClass.map_constants g (cSym i)
      rw [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr,
        Term.realize_constants, Function.comp_apply, hg_id]
      rfl

/-- Over the empty signature `Language.empty`, any pair $(x, y)$ and its transpose $(y, x)$ in
$M^2$ are $\Sigma_\alpha$-equivalent via the transposition swapping $x$ and $y$. -/
theorem sigmaEquiv_empty_swap {M : Type w} [Language.empty.Structure M] (α : Ordinal.{0})
    (x y : M) : SigmaEquiv (L := Language.empty) α ![x, y] ![y, x] := by
  classical
  let g : M ≃[Language.empty] M :=
    { toEquiv := _root_.Equiv.swap x y
      map_fun' := fun {_} f _ ↦ Empty.elim f
      map_rel' := fun {_} r _ ↦ Empty.elim r }
  have hg : g ∘ ![x, y] = ![y, x] := by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact _root_.Equiv.swap_apply_left x y
    | 1, _ => exact _root_.Equiv.swap_apply_right x y
  exact hg ▸ SigmaEquiv.of_equiv g α ![x, y]

/-- Over the empty signature `Language.empty`, $(x, y)$ and $(x, x)$ in $M^2$ are not
$\Sigma_\alpha$-equivalent for $\alpha \ge 1$ whenever $x \ne y$, separated by $x_0 = x_1$. -/
theorem not_sigmaEquiv_empty_of_ne {M : Type w} [Language.empty.Structure M] {α : Ordinal.{0}}
    (hα : 1 ≤ α) {x y : M} (hxy : x ≠ y) :
    ¬ SigmaEquiv (L := Language.empty) α ![x, y] ![x, x] := by
  intro h
  have heq := h (.equal (.var (.inr 0)) (.var (.inr 1))) (.equal hα _ _)
  simp only [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at heq
  exact hxy (heq.mpr trivial)

/-- Over `Language.empty`, every nontrivial structure $M$ fails $\Sigma_1$ isolation of nonempty
$\Pi_1$-definable subsets because a constant homomorphism maps every nonempty $\Sigma_1$-definable
subset of $M^2$ into the diagonal, outside $\{(x_0, x_1) \mid x_0 \ne x_1\}$. -/
theorem not_hasSigmaPiIsolation_one_empty (M : Type w) [Language.empty.Structure M]
    [Nontrivial M] : ¬ HasSigmaPiIsolation (L := Language.empty) 1 M := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  intro hiso
  let ψ : Language.empty.BoundedFormulaω Empty 2 :=
    (BoundedFormulaInf.equal (.var (.inr 0)) (.var (.inr 1))).not
  have hψ_pi : ψ.IsPi 1 := .negSigma (.equal le_rfl _ _)
  have hψ_ne : ∃ b : Fin 2 → M, ψ.Realize Empty.elim b := by
    refine ⟨![x, y], ?_⟩
    simp only [ψ, BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_equal,
      Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact hxy
  obtain ⟨θ, hθ_sig, ⟨b, hb⟩, hθ_sub⟩ := hiso 2 ψ hψ_pi hψ_ne
  have hθ_s1 : θ.IsSigma1 := BoundedFormulaInf.isSigma_one_iff.mp hθ_sig
  let hom : M →[Language.empty] M := Function.emptyHom fun _ ↦ x
  have hconst := hθ_s1.realize_hom hom hb
  have hcomp_v : hom ∘ (Empty.elim : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have hcomp_b : hom ∘ b = ![x, x] := by
    funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  rw [hcomp_v, hcomp_b] at hconst
  have hfalse := hθ_sub ![x, x] hconst
  simp only [ψ, BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_equal,
    Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, not_true_eq_false] at hfalse

/-- Over `Language.empty`, every countable nontrivial structure $M$ fails to have
$\Sigma_1$-definable automorphism orbits. -/
theorem not_hasSigmaDefinableOrbits_one_empty (M : Type w) [Language.empty.Structure M]
    [Countable M] [Nontrivial M] : ¬ HasSigmaDefinableOrbits (L := Language.empty) 1 M :=
  fun h ↦ not_hasSigmaPiIsolation_one_empty M
    ((hasSigmaDefinableOrbits_iff_hasSigmaPiIsolation (le_rfl : (1 : Ordinal.{0}) ≤ 1)).mp h)

section NatEmpty
attribute [local instance] Language.emptyStructure

/-- Over the empty signature `Language.empty`, $(0, 1)$ and $(1, 0)$ in $\mathbb{N}^2$ are
$\Sigma_1$-equivalent via the transposition swapping $0$ and $1$. -/
theorem sigmaEquiv_empty_swap_zero_one :
    SigmaEquiv (L := Language.empty) 1 (![0, 1] : Fin 2 → ℕ) ![1, 0] :=
  sigmaEquiv_empty_swap 1 0 1

/-- Over the empty signature `Language.empty`, $(0, 1)$ and $(0, 0)$ in $\mathbb{N}^2$ are not
$\Sigma_1$-equivalent, separated by $x_0 = x_1 \in \Sigma_1$. -/
theorem not_sigmaEquiv_empty_zero_one_zero_zero :
    ¬ SigmaEquiv (L := Language.empty) 1 (![0, 1] : Fin 2 → ℕ) ![0, 0] :=
  not_sigmaEquiv_empty_of_ne le_rfl Nat.zero_ne_one

/-- Over `Language.empty`, $\mathbb{N}$ fails $\Sigma_1$ isolation of nonempty $\Pi_1$-definable
subsets. -/
theorem not_hasSigmaPiIsolation_one_nat_empty :
    ¬ HasSigmaPiIsolation (L := Language.empty) 1 ℕ :=
  not_hasSigmaPiIsolation_one_empty ℕ

/-- Over `Language.empty`, $\mathbb{N}$ does not have $\Sigma_1$-definable automorphism orbits. -/
theorem not_hasSigmaDefinableOrbits_one_nat_empty :
    ¬ HasSigmaDefinableOrbits (L := Language.empty) 1 ℕ :=
  not_hasSigmaDefinableOrbits_one_empty ℕ

end NatEmpty

end SeparationWitnesses

end FirstOrder.Language
