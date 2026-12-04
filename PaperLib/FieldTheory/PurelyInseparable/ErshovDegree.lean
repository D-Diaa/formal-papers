module

public import PaperLib.FieldTheory.PurelyInseparable.PBasis

import Mathlib.FieldTheory.Finite.Basic

/-!
# Ershov Degree of a Field

This module defines the Ershov degree (imperfection invariant) `Field.ershovDegree` of a field $F$
of exponential characteristic $p$ in $\mathbb{N}_\infty$, records the nonemptiness of its index set
of $p$-independent tuple lengths and its agreement with `sSup`, establishes its characterizations in
terms of tuple $p$-bases and arbitrary-length $p$-independent tuples across all exponential
characteristics, proves invariance under identifying $p$ with `ringExpChar F`, and evaluates
$e(\mathbb{F}_p) = 0$ and $e(\mathbb{F}_p(X)) = 1$ for every prime $p$.

In the model theory of fields of prime characteristic $p$, the Ershov degree
$e(F) \in \mathbb{N} \cup \{\infty\}$ is the complete elementary invariant classifying separably
closed fields up to elementary equivalence ($\mathrm{SCF}_{p,e}$) and governing separably closed
valued fields ($\mathrm{SCVF}_{p,e}$).

## Main declarations

- `Field.ershovDegree`, `Field.ershovDegree_def`, `Field.nonempty_setOf_exists_isPIndependent`,
  `Field.ershovDegree_eq_sSup`, `Field.ershovDegree_le_iff`,
  `Field.le_ershovDegree_of_isPIndependent`: the Ershov degree $e(F) \in \mathbb{N}_\infty$ of a
  field $F$ of exponential characteristic $p$, nonemptiness of its index set $S_p(F)$, agreement
  with `sSup`, and universal order bounds.
- `Field.ershovDegree_eq_coe_of_isTuplePBasis`, `Field.ershovDegree_eq_coe_iff`,
  `Field.ershovDegree_eq_top_iff`: characterization of finite Ershov degree $e(F) = n$ via
  $n$-tuple $p$-bases and infinite Ershov degree $e(F) = \infty$ via $p$-independent tuples of
  every finite length.
- `Field.ershovDegree_ringExpChar`, `Field.ershovDegree_eq_zero_of_surjective_frobenius`,
  `Field.ershovDegree_one`, `Field.ershovDegree_zmod`, `Field.ershovDegree_ratFunc_zmod`:
  invariance under `ringExpChar F`, vanishing of the Ershov degree when Frobenius is surjective
  (including characteristic zero and $\mathbb{F}_p$), and $e(\mathbb{F}_p(X)) = 1$ for prime $p$.
-/

public section

open PaperLib.Field

section ErshovDegree

namespace Field

variable (F : Type*) [Field F] (p : ℕ) [ExpChar F p]

/-- The Ershov degree (or imperfection invariant) $e(F) \in \mathbb{N} \cup \{\infty\}$ of a field
$F$ of exponential characteristic $p$, defined as the supremum of all $n \in \mathbb{N}$ such that
$F$ possesses a $p$-independent $n$-tuple. -/
@[expose]
noncomputable def ershovDegree : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ b : Fin n → F, IsPIndependent F p b), (n : ℕ∞)

/-- Definitional unfolding of `Field.ershovDegree F p`. -/
theorem ershovDegree_def :
    ershovDegree F p = ⨆ (n : ℕ) (_ : ∃ b : Fin n → F, IsPIndependent F p b), (n : ℕ∞) :=
  rfl

/-- The set $S_p(F) = \{n \in \mathbb{N} \mid \exists b : \mathrm{Fin}\;n \to F,\; b\text{ is }
p\text{-independent in }F\}$ of $p$-independent tuple lengths in $F$ is nonempty, witnessed by
$0 \in S_p(F)$ via the empty $0$-tuple. -/
theorem nonempty_setOf_exists_isPIndependent :
    {n : ℕ | ∃ b : Fin n → F, IsPIndependent F p b}.Nonempty :=
  ⟨0, Fin.elim0, isPIndependent_empty _⟩

/-- The Ershov degree `Field.ershovDegree F p` agrees with the set supremum `sSup` in the complete
lattice $\mathbb{N}_\infty$ of the nonempty image of $S_p(F)$ under `Nat.cast : ℕ → ℕ∞`. -/
theorem ershovDegree_eq_sSup :
    ershovDegree F p =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | ∃ b : Fin n → F, IsPIndependent F p b}) := by
  rw [sSup_image]
  rfl

variable {F p}

/-- The Ershov degree `Field.ershovDegree F p` is bounded above by $m \in \mathbb{N}_\infty$ if and
only if every $n \in \mathbb{N}$ admitting a $p$-independent $n$-tuple in $F$ satisfies
$(n : \mathbb{N}_\infty) \le m$. -/
@[grind =]
theorem ershovDegree_le_iff {m : ℕ∞} :
    ershovDegree F p ≤ m ↔ ∀ n : ℕ, (∃ b : Fin n → F, IsPIndependent F p b) → (n : ℕ∞) ≤ m :=
  iSup₂_le_iff

/-- Every $p$-independent $n$-tuple $b : \mathrm{Fin}\;n \to F$ bounds the Ershov degree below by
$(n : \mathbb{N}_\infty) \le e(F)$. -/
theorem le_ershovDegree_of_isPIndependent {n : ℕ} {b : Fin n → F}
    (hb : IsPIndependent F p b) :
    (n : ℕ∞) ≤ ershovDegree F p :=
  le_iSup₂_of_le n ⟨b, hb⟩ le_rfl

/-- If $b : \mathrm{Fin}\;e \to F$ is a tuple $p$-basis of $F$, then the Ershov degree of $F$ is
$e(F) = (e : \mathbb{N}_\infty)$. -/
theorem ershovDegree_eq_coe_of_isTuplePBasis {e : ℕ} {b : Fin e → F}
    (hb : IsTuplePBasis F p b) :
    ershovDegree F p = (e : ℕ∞) := by
  rcases isTuplePBasis_iff.mp hb with ⟨hb_ind, _⟩
  apply le_antisymm
  · rw [ershovDegree_le_iff]
    rintro n ⟨c, hc⟩
    norm_cast
    rcases ‹ExpChar F p› with _ | ⟨hp⟩
    · have he0 : e = 0 := (isPIndependent_iff.mp hb_ind).1.resolve_left (by omega)
      have hn0 : n = 0 := (isPIndependent_iff.mp hc).1.resolve_left (by omega)
      omega
    · have : Fact p.Prime := ⟨hp⟩
      have : Module.Finite (frobeniusSubfield F p) F :=
        finite_frobeniusSubfield_of_isTuplePBasis hb
      have hfin := finrank_frobeniusSubfield_eq_pow_of_isTuplePBasis hb
      have hle : p ^ n ≤ p ^ e := by
        rw [← hfin, ← isPIndependent_iff_finrank_eq_pow.mp hc]
        exact Submodule.finrank_le (frobeniusAdjoin F p (Set.range c)).toSubalgebra.toSubmodule
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  · exact le_ershovDegree_of_isPIndependent hb_ind

/-- If the Frobenius endomorphism of $F$ is surjective, then the Ershov degree of $F$ is $0$. -/
theorem ershovDegree_eq_zero_of_surjective_frobenius
    (hsurj : Function.Surjective (frobenius F p)) :
    ershovDegree F p = 0 :=
  ershovDegree_eq_coe_of_isTuplePBasis
    (isTuplePBasis_empty_of_surjective_frobenius (b := Fin.elim0) hsurj)

/-- For any field $F$ of exponential characteristic $p$, the Ershov degree $e(F)$ equals
$(n : \mathbb{N}_\infty)$ if and only if $F$ admits an $n$-tuple $p$-basis
$b : \mathrm{Fin}\;n \to F$. -/
@[grind =]
theorem ershovDegree_eq_coe_iff (n : ℕ) :
    ershovDegree F p = (n : ℕ∞) ↔ ∃ b : Fin n → F, IsTuplePBasis F p b := by
  refine ⟨fun he ↦ ?_, fun ⟨b, hb⟩ ↦ ershovDegree_eq_coe_of_isTuplePBasis hb⟩
  rcases ‹ExpChar F p› with _ | ⟨hp⟩
  · have he0 : ershovDegree F 1 = 0 :=
      ershovDegree_eq_zero_of_surjective_frobenius fun x ↦ ⟨x, by rw [frobenius_def, pow_one]⟩
    rw [he0] at he
    have hn0 : n = 0 := by exact_mod_cast he.symm
    subst hn0
    exact ⟨Fin.elim0,
      isTuplePBasis_empty_of_surjective_frobenius fun x ↦ ⟨x, by rw [frobenius_def, pow_one]⟩⟩
  · have : Fact p.Prime := ⟨hp⟩
    have hex_ind : ∃ b : Fin n → F, IsPIndependent F p b := by
      cases n with
      | zero => exact ⟨Fin.elim0, isPIndependent_empty Fin.elim0⟩
      | succ k =>
        by_contra! hnot
        have hle : ershovDegree F p ≤ (k : ℕ∞) := by
          rw [ershovDegree_le_iff]
          rintro m ⟨c, hc⟩
          norm_cast
          by_contra! hkm
          exact hnot _ (hc.comp_castLE hkm)
        rw [he] at hle
        norm_cast at hle
        omega
    rcases hex_ind with ⟨b, hb⟩
    refine ⟨b, isTuplePBasis_iff.mpr ⟨hb, ?_⟩⟩
    ext a
    refine ⟨fun _ ↦ Subfield.mem_top a, fun _ ↦ ?_⟩
    by_contra ha
    have hsnoc : IsPIndependent F p (Fin.snoc b a) := isPIndependent_snoc_iff.mpr ⟨hb, ha⟩
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ ershovDegree F p :=
      le_ershovDegree_of_isPIndependent hsnoc
    rw [he] at hle
    norm_cast at hle
    omega

/-- The Ershov degree $e(F)$ equals $\infty$ (`⊤ : ℕ∞`) if and only if for every
$n \in \mathbb{N}$ there exists a $p$-independent $n$-tuple in $F$. -/
@[grind =]
theorem ershovDegree_eq_top_iff :
    ershovDegree F p = ⊤ ↔ ∀ n : ℕ, ∃ b : Fin n → F, IsPIndependent F p b := by
  constructor
  · intro H n
    by_contra! hnot
    have hle : ershovDegree F p ≤ (n : ℕ∞) := by
      rw [ershovDegree_le_iff]
      rintro m ⟨b, hb⟩
      norm_cast
      by_contra! hnm
      exact hnot _ (hb.comp_castLE hnm.le)
    rw [H] at hle
    exact WithTop.top_le_iff.mp hle |> WithTop.coe_ne_top
  · intro H
    rw [eq_top_iff]
    by_contra! hlt
    cases h : ershovDegree F p with
    | top => exact hlt.ne h
    | coe m =>
      obtain ⟨b, hb⟩ := H (m + 1)
      have hle : ((m + 1 : ℕ) : ℕ∞) ≤ ershovDegree F p :=
        le_ershovDegree_of_isPIndependent hb
      rw [h] at hle
      norm_cast at hle
      omega

end Field

end ErshovDegree

section RingExpChar

namespace Field

/-- Invariance of `Field.ershovDegree` under identifying the exponential characteristic $p$ with
`ringExpChar F`. -/
theorem ershovDegree_ringExpChar (F : Type*) [Field F] (p : ℕ) [ExpChar F p] :
    ershovDegree F (ringExpChar F) = ershovDegree F p := by
  have heq : ringExpChar F = p := ringExpChar.eq F p
  have hexp : ringExpChar.expChar F = heq ▸ ‹ExpChar F p› := Subsingleton.elim _ _
  cases heq
  cases hexp
  rfl

end Field

end RingExpChar

section CharZero

namespace Field

/-- In characteristic zero (`ExpChar K 1`), the Ershov degree of $K$ is $0$. -/
@[simp, grind =]
theorem ershovDegree_one (K : Type*) [Field K] [ExpChar K 1] :
    ershovDegree K 1 = 0 :=
  ershovDegree_eq_zero_of_surjective_frobenius fun x ↦ ⟨x, by rw [frobenius_def, pow_one]⟩

end Field

end CharZero

section RatFunc

namespace Field

/-- For every prime $p$, the finite prime field $\mathbb{F}_p$ has Ershov degree $0$. -/
@[simp, grind =]
theorem ershovDegree_zmod (p : ℕ) [Fact p.Prime] :
    ershovDegree (ZMod p) p = 0 :=
  ershovDegree_eq_zero_of_surjective_frobenius fun x ↦ ⟨x, by rw [frobenius_def, ZMod.pow_card]⟩

/-- For every prime $p$, the rational function field $\mathbb{F}_p(X)$ has Ershov degree $1$. -/
@[simp, grind =]
theorem ershovDegree_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    ershovDegree (RatFunc (ZMod p)) p = 1 :=
  ershovDegree_eq_coe_of_isTuplePBasis (isTuplePBasis_X_ratFunc_zmod p)

end Field

end RatFunc
