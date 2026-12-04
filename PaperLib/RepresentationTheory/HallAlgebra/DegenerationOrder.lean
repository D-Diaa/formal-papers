/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.HallAlgebra.EulerForm

/-!
# Riedtmann--Bongartz Hom-Degeneration Posets and Bongartz Exact Sequences

This module develops Riedtmann's Hom-degeneration order on isomorphism classes of representations,
its upgrade from a `Preorder` to a `PartialOrder` under Auslander--Bongartz Hom-separation,
endomorphism-dimension and Euler--extension symmetry bridges, covariant Hom--extension exactness of
Bongartz virtual short exact sequences $0 \to Z \to Z \oplus M \to N \to 0$, and the explicit
Kostant-partition Hom-order and Bongartz cancelling-module realization for the $A_2$ quiver
$1 \to 2$ on $\mathbb{N} \times \mathbb{N} \times \mathbb{N}$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `HallAlgebra.HomDegenerates`, `HallAlgebra.StrictHomDegenerates`: Riedtmann's weak and strict
  Hom-degeneration relations $M \le_{\mathrm{hom}} N$ and $M <_{\mathrm{hom}} N$ with respect to
  a dimension-vector map `d : I → Γ` and morphism-dimension function `h₀ : I → I → ℕ`.
- `HallAlgebra.IsHomSeparated`: Auslander--Bongartz Hom-separation predicate on `(d, h₀)`.
- `HallAlgebra.homDegenerationPreorder`, `HallAlgebra.homDegenerationPartialOrder`: bundled
  `Preorder` and (under `IsHomSeparated`) `PartialOrder` structures on `I` for $\le_{\mathrm{hom}}$.
- `HallAlgebra.IsBongartzExactSeq`: covariant Hom--extension exactness predicate modeling a
  Bongartz virtual short exact sequence $0 \to Z \to Z \oplus M \to N \to 0$.
- `HallAlgebra.a2KostantDimVec`, `HallAlgebra.a2KostantExtDim`: explicit dimension-vector map
  and graded extension-dimension function on the $A_2$ Kostant-partition monoid
  $\mathbb{N} \times \mathbb{N} \times \mathbb{N}$.

## Main results

- `HallAlgebra.homDegenerates_refl`, `HallAlgebra.homDegenerates_trans`,
  `HallAlgebra.homDegenerates_antisymm`, `HallAlgebra.strictHomDegenerates_iff_le_and_not_le`,
  `HallAlgebra.strictHomDegenerates_trans`: preorder and partial-order properties of
  $\le_{\mathrm{hom}}$ and $<_{\mathrm{hom}}$.
- `HallAlgebra.hom_self_le_of_homDegenerates`, `HallAlgebra.hom_self_lt_of_homDegenerates`,
  `HallAlgebra.hom_le_of_eulerChar_eq_of_ext1_le`,
  `HallAlgebra.hom_eq_of_eulerChar_eq_of_ext1_eq`,
  `HallAlgebra.hom_eq_of_eulerChar_eq_of_ext1_eq_zero`: endomorphism-dimension growth and
  Euler--extension comparison bridges.
- `HallAlgebra.IsBongartzExactSeq.hom_le_add_ext1`,
  `HallAlgebra.IsBongartzExactSeq.homDegenerates`: connecting-morphism extension bound and the
  Riedtmann--Bongartz Hom-order implication $M \le_{\mathrm{hom}} N$.
- `HallAlgebra.isHereditaryExtDim_a2KostantExtDim`, `HallAlgebra.isHomSeparated_a2Kostant`,
  `HallAlgebra.homDegenerates_a2Kostant_iff`, `HallAlgebra.strictHomDegenerates_a2_m12_s1_add_s2`,
  `HallAlgebra.isBongartzExactSeq_a2_s2`, `HallAlgebra.not_isBongartzExactSeq_a2_m12`:
  hereditariness, global Hom-separation, coordinate criterion, strict degeneration, and positive
  versus negative Bongartz cancelling-module realizations for $A_2$.

## References

- C. Riedtmann, *Degenerations for representations of quivers with relations*, Annales
  scientifiques de l'École Normale Supérieure **19** (1986), 275--301,
  `doi:10.24033/asens.1508`.
- K. Bongartz, *On degenerations and extensions of finite dimensional modules*, Advances in
  Mathematics **121** (1996), 245--287, `doi:10.1006/aima.1996.0053`.
- M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics, vol. 36, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511623608`, ISBN 978-0-521-41134-9.
- I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Cambridge University Press, 2006, `doi:10.1017/cbo9780511614309`.

## Tags

Hall algebra, Riedtmann Hom-order, degeneration order, Bongartz exact sequence,
Hom-separation, quiver representation, Kostant partition
-/

public section

namespace HallAlgebra

/-! ### Riedtmann's Hom-degeneration preorder and Auslander--Bongartz Hom-separation -/

section HomDegenerationPoset

variable {I Γ : Type*}

/-- Riedtmann's Hom-degeneration relation $M \le_{\mathrm{hom}} N$ with respect to a
dimension-vector map $d : I \to \Gamma$ and a morphism-dimension function
$h_0 : I \to I \to \mathbb{N}$: $d(M) = d(N)$ and $h_0(X, M) \le h_0(X, N)$ for every test class
$X \in I$. -/
@[expose]
def HomDegenerates (d : I → Γ) (h₀ : I → I → ℕ) (M N : I) : Prop :=
  d M = d N ∧ ∀ X : I, h₀ X M ≤ h₀ X N

/-- Unfolded characterization of `HallAlgebra.HomDegenerates`. -/
@[simp, grind =]
theorem homDegenerates_iff (d : I → Γ) (h₀ : I → I → ℕ) (M N : I) :
    HomDegenerates d h₀ M N ↔ d M = d N ∧ ∀ X : I, h₀ X M ≤ h₀ X N :=
  Iff.rfl

/-- Dimension-vector equality extracted from `HallAlgebra.HomDegenerates`. -/
theorem HomDegenerates.dim_eq {d : I → Γ} {h₀ : I → I → ℕ} {M N : I}
    (h : HomDegenerates d h₀ M N) :
    d M = d N :=
  h.1

/-- Pointwise morphism-dimension inequality extracted from `HallAlgebra.HomDegenerates`. -/
theorem HomDegenerates.hom_le {d : I → Γ} {h₀ : I → I → ℕ} {M N : I}
    (h : HomDegenerates d h₀ M N) (X : I) :
    h₀ X M ≤ h₀ X N :=
  h.2 X

/-- Reflexivity of Riedtmann's Hom-degeneration relation $M \le_{\mathrm{hom}} M$. -/
theorem homDegenerates_refl (d : I → Γ) (h₀ : I → I → ℕ) (M : I) :
    HomDegenerates d h₀ M M :=
  ⟨rfl, fun _ ↦ le_rfl⟩

/-- Equal classes satisfy Riedtmann's Hom-degeneration relation. -/
theorem homDegenerates_of_eq (d : I → Γ) (h₀ : I → I → ℕ) {M N : I} (h : M = N) :
    HomDegenerates d h₀ M N :=
  h ▸ homDegenerates_refl d h₀ M

/-- Transitivity of Riedtmann's Hom-degeneration relation $\le_{\mathrm{hom}}$. -/
theorem homDegenerates_trans {d : I → Γ} {h₀ : I → I → ℕ} {L M N : I}
    (hLM : HomDegenerates d h₀ L M) (hMN : HomDegenerates d h₀ M N) :
    HomDegenerates d h₀ L N :=
  ⟨hLM.dim_eq.trans hMN.dim_eq, fun X ↦ (hLM.hom_le X).trans (hMN.hom_le X)⟩

/-- Bundled `Preorder` on $I$ whose `≤` relation is `HallAlgebra.HomDegenerates d h₀`. -/
@[expose, instance_reducible]
def homDegenerationPreorder (d : I → Γ) (h₀ : I → I → ℕ) : Preorder I where
  le := HomDegenerates d h₀
  le_refl := homDegenerates_refl d h₀
  le_trans _ _ _ := homDegenerates_trans

/-- Unfolded definition of `HallAlgebra.homDegenerationPreorder`. -/
theorem homDegenerationPreorder_def (d : I → Γ) (h₀ : I → I → ℕ) :
    (homDegenerationPreorder d h₀).le = HomDegenerates d h₀ :=
  rfl

/-- The `≤` relation of `HallAlgebra.homDegenerationPreorder` coincides with
`HallAlgebra.HomDegenerates`. -/
@[simp]
theorem homDegenerationPreorder_le_iff (d : I → Γ) (h₀ : I → I → ℕ) (M N : I) :
    (homDegenerationPreorder d h₀).le M N ↔ HomDegenerates d h₀ M N :=
  Iff.rfl

/-- Strict preorder relation of `HallAlgebra.homDegenerationPreorder`. -/
theorem homDegenerationPreorder_lt_iff (d : I → Γ) (h₀ : I → I → ℕ) (M N : I) :
    (homDegenerationPreorder d h₀).lt M N ↔
      HomDegenerates d h₀ M N ∧ ¬ HomDegenerates d h₀ N M :=
  Iff.rfl

/-- Strict Hom-degeneration $M <_{\mathrm{hom}} N$: $M \le_{\mathrm{hom}} N$ and $M \neq N$. -/
@[expose]
def StrictHomDegenerates (d : I → Γ) (h₀ : I → I → ℕ) (M N : I) : Prop :=
  HomDegenerates d h₀ M N ∧ M ≠ N

/-- Unfolded characterization of `HallAlgebra.StrictHomDegenerates`. -/
@[simp, grind =]
theorem strictHomDegenerates_iff (d : I → Γ) (h₀ : I → I → ℕ) (M N : I) :
    StrictHomDegenerates d h₀ M N ↔ HomDegenerates d h₀ M N ∧ M ≠ N :=
  Iff.rfl

/-- Underlying weak Hom-degeneration from `HallAlgebra.StrictHomDegenerates`. -/
theorem StrictHomDegenerates.homDegenerates {d : I → Γ} {h₀ : I → I → ℕ} {M N : I}
    (h : StrictHomDegenerates d h₀ M N) :
    HomDegenerates d h₀ M N :=
  h.1

/-- Non-equality $M \neq N$ extracted from `HallAlgebra.StrictHomDegenerates`. -/
theorem StrictHomDegenerates.ne {d : I → Γ} {h₀ : I → I → ℕ} {M N : I}
    (h : StrictHomDegenerates d h₀ M N) :
    M ≠ N :=
  h.2

/-- Irreflexivity of strict Hom-degeneration $<_{\mathrm{hom}}$. -/
theorem strictHomDegenerates_irrefl (d : I → Γ) (h₀ : I → I → ℕ) (M : I) :
    ¬ StrictHomDegenerates d h₀ M M :=
  fun h ↦ h.ne rfl

/-- If $M \le_{\mathrm{hom}} N$ and $h_0(X, M) < h_0(X, N)$ for some test class $X \in I$, then
$M <_{\mathrm{hom}} N$. -/
theorem strictHomDegenerates_of_hom_lt {d : I → Γ} {h₀ : I → I → ℕ} {M N : I}
    (hMN : HomDegenerates d h₀ M N) {X : I} (hX : h₀ X M < h₀ X N) :
    StrictHomDegenerates d h₀ M N :=
  ⟨hMN, fun h ↦ lt_irrefl _ (h ▸ hX)⟩

/-- Auslander--Bongartz Hom-separation property for $(d, h_0)$: any two classes $M, N \in I$ with
$d(M) = d(N)$ and $h_0(X, M) = h_0(X, N)$ for all $X \in I$ are equal. -/
@[expose]
def IsHomSeparated (d : I → Γ) (h₀ : I → I → ℕ) : Prop :=
  ∀ ⦃M N : I⦄, d M = d N → (∀ X : I, h₀ X M = h₀ X N) → M = N

/-- Unfolded characterization of `HallAlgebra.IsHomSeparated`. -/
@[simp, grind =]
theorem isHomSeparated_iff (d : I → Γ) (h₀ : I → I → ℕ) :
    IsHomSeparated d h₀ ↔ ∀ ⦃M N : I⦄, d M = d N → (∀ X : I, h₀ X M = h₀ X N) → M = N :=
  Iff.rfl

/-- Antisymmetry of Riedtmann's Hom-degeneration relation $\le_{\mathrm{hom}}$ under
`HallAlgebra.IsHomSeparated`. -/
theorem homDegenerates_antisymm {d : I → Γ} {h₀ : I → I → ℕ} (hsep : IsHomSeparated d h₀)
    {M N : I} (hMN : HomDegenerates d h₀ M N) (hNM : HomDegenerates d h₀ N M) :
    M = N :=
  hsep hMN.dim_eq (fun X ↦ le_antisymm (hMN.hom_le X) (hNM.hom_le X))

/-- Bundled `PartialOrder` on $I$ induced by a Hom-separated pair `(d, h₀)`. -/
@[expose, instance_reducible]
def homDegenerationPartialOrder {d : I → Γ} {h₀ : I → I → ℕ}
    (hsep : IsHomSeparated d h₀) : PartialOrder I where
  toPreorder := homDegenerationPreorder d h₀
  le_antisymm _ _ := homDegenerates_antisymm hsep

/-- Unfolded definition of `HallAlgebra.homDegenerationPartialOrder`. -/
theorem homDegenerationPartialOrder_def {d : I → Γ} {h₀ : I → I → ℕ}
    (hsep : IsHomSeparated d h₀) :
    (homDegenerationPartialOrder hsep).le = HomDegenerates d h₀ :=
  rfl

/-- The `≤` relation of `HallAlgebra.homDegenerationPartialOrder` coincides with
`HallAlgebra.HomDegenerates`. -/
theorem homDegenerationPartialOrder_le_iff {d : I → Γ} {h₀ : I → I → ℕ}
    (hsep : IsHomSeparated d h₀) (M N : I) :
    (homDegenerationPartialOrder hsep).le M N ↔ HomDegenerates d h₀ M N :=
  Iff.rfl

/-- Under `HallAlgebra.IsHomSeparated`, strict Hom-degeneration $M <_{\mathrm{hom}} N$ is
equivalent to $M \le_{\mathrm{hom}} N \land \neg(N \le_{\mathrm{hom}} M)$. -/
theorem strictHomDegenerates_iff_le_and_not_le {d : I → Γ} {h₀ : I → I → ℕ}
    (hsep : IsHomSeparated d h₀) (M N : I) :
    StrictHomDegenerates d h₀ M N ↔
      HomDegenerates d h₀ M N ∧ ¬ HomDegenerates d h₀ N M :=
  ⟨fun h ↦
      ⟨h.homDegenerates, fun hNM ↦ h.ne (homDegenerates_antisymm hsep h.homDegenerates hNM)⟩,
    fun ⟨hMN, hnNM⟩ ↦ ⟨hMN, fun h ↦ hnNM (h ▸ hMN)⟩⟩

/-- Under `HallAlgebra.IsHomSeparated`, the strict order of `homDegenerationPartialOrder` agrees
with `HallAlgebra.StrictHomDegenerates`. -/
@[simp]
theorem homDegenerationPartialOrder_lt_iff {d : I → Γ} {h₀ : I → I → ℕ}
    (hsep : IsHomSeparated d h₀) (M N : I) :
    (homDegenerationPartialOrder hsep).lt M N ↔ StrictHomDegenerates d h₀ M N :=
  (strictHomDegenerates_iff_le_and_not_le hsep M N).symm

/-- Transitivity of strict Hom-degeneration $<_{\mathrm{hom}}$ under
`HallAlgebra.IsHomSeparated`. -/
theorem strictHomDegenerates_trans {d : I → Γ} {h₀ : I → I → ℕ} (hsep : IsHomSeparated d h₀)
    {L M N : I} (hLM : StrictHomDegenerates d h₀ L M) (hMN : StrictHomDegenerates d h₀ M N) :
    StrictHomDegenerates d h₀ L N :=
  ⟨homDegenerates_trans hLM.homDegenerates hMN.homDegenerates, fun hLN ↦
    hLM.ne (homDegenerates_antisymm hsep hLM.homDegenerates (hLN ▸ hMN.homDegenerates))⟩

/-- Under `HallAlgebra.IsHomSeparated`, two classes $M, N \in I$ with equal dimension vectors
satisfy $\forall X,\; h_0(X, M) = h_0(X, N)$ if and only if $M = N$. -/
theorem hom_eq_forall_iff_eq {d : I → Γ} {h₀ : I → I → ℕ} (hsep : IsHomSeparated d h₀)
    {M N : I} (hdim : d M = d N) :
    (∀ X : I, h₀ X M = h₀ X N) ↔ M = N :=
  ⟨fun h ↦ hsep hdim h, fun h _ ↦ h ▸ rfl⟩

/-- Under `HallAlgebra.IsHomSeparated`, mutual Hom-degeneration
$M \le_{\mathrm{hom}} N \land N \le_{\mathrm{hom}} M$ holds if and only if $M = N$. -/
theorem homDegenerates_and_symm_iff_eq {d : I → Γ} {h₀ : I → I → ℕ}
    (hsep : IsHomSeparated d h₀) (M N : I) :
    (HomDegenerates d h₀ M N ∧ HomDegenerates d h₀ N M) ↔ M = N :=
  ⟨fun ⟨hMN, hNM⟩ ↦ homDegenerates_antisymm hsep hMN hNM,
    fun h ↦ ⟨homDegenerates_of_eq d h₀ h, homDegenerates_of_eq d h₀ h.symm⟩⟩

/-! ### Endomorphism-dimension and Euler--extension comparisons -/

/-- Evaluating $M \le_{\mathrm{hom}} N$ at the test class $X = M$ gives
$h_0(M, M) \le h_0(M, N)$. -/
theorem hom_self_le_of_homDegenerates {d : I → Γ} {h₀ : I → I → ℕ} {M N : I}
    (hMN : HomDegenerates d h₀ M N) :
    h₀ M M ≤ h₀ M N :=
  hMN.hom_le M

/-- Strict endomorphism-dimension growth along a degeneration: if $M \le_{\mathrm{hom}} N$,
$h_0(M, N) \le h_0(N, M)$, and $h_0(N, M) < h_0(N, N)$, then $h_0(M, M) < h_0(N, N)$. -/
theorem hom_self_lt_of_homDegenerates {d : I → Γ} {h₀ : I → I → ℕ} {M N : I}
    (hMN : HomDegenerates d h₀ M N) (hSymm : h₀ M N ≤ h₀ N M) (hProper : h₀ N M < h₀ N N) :
    h₀ M M < h₀ N N :=
  ((hom_self_le_of_homDegenerates hMN).trans hSymm).trans_lt hProper

/-- Euler--extension morphism inequality: if $\langle M, N \rangle_h = \langle N, M \rangle_h$ and
$h^1(M, N) \le h^1(N, M)$, then $h^0(M, N) \le h^0(N, M)$. -/
theorem hom_le_of_eulerChar_eq_of_ext1_le {h : ℕ → I → I → ℕ} {M N : I}
    (hEuler : eulerChar h M N = eulerChar h N M) (hExt : h 1 M N ≤ h 1 N M) :
    h 0 M N ≤ h 0 N M := by
  rw [eulerChar_apply, eulerChar_apply] at hEuler
  omega

/-- Euler--extension morphism equality: if $\langle M, N \rangle_h = \langle N, M \rangle_h$ and
$h^1(M, N) = h^1(N, M)$, then $h^0(M, N) = h^0(N, M)$. -/
theorem hom_eq_of_eulerChar_eq_of_ext1_eq {h : ℕ → I → I → ℕ} {M N : I}
    (hEuler : eulerChar h M N = eulerChar h N M) (hExt : h 1 M N = h 1 N M) :
    h 0 M N = h 0 N M :=
  le_antisymm
    (hom_le_of_eulerChar_eq_of_ext1_le hEuler hExt.le)
    (hom_le_of_eulerChar_eq_of_ext1_le hEuler.symm hExt.ge)

/-- Special case of `HallAlgebra.hom_eq_of_eulerChar_eq_of_ext1_eq` when both first-extension
dimensions $h^1(M, N)$ and $h^1(N, M)$ vanish. -/
theorem hom_eq_of_eulerChar_eq_of_ext1_eq_zero {h : ℕ → I → I → ℕ} {M N : I}
    (hEuler : eulerChar h M N = eulerChar h N M)
    (hExtMN : h 1 M N = 0) (hExtNM : h 1 N M = 0) :
    h 0 M N = h 0 N M :=
  hom_eq_of_eulerChar_eq_of_ext1_eq hEuler (hExtMN.trans hExtNM.symm)

end HomDegenerationPoset

/-! ### Bongartz Hom--extension exactness -/

section BongartzExactSequences

variable {I Γ : Type*} [Add I] [Add Γ]

/-- Covariant Hom--extension exactness predicate for a Bongartz virtual degeneration short exact
sequence $0 \to Z \to Z \oplus M \to N \to 0$: dimension-vector additivity
$d(Z + M) = d(Z) + d(N)$ holds, and for every test class $X \in I$,
$h^0(X, Z) \le h^0(X, Z + M) \le h^0(X, Z) + h^0(X, N)$ and
$h^0(X, Z) + h^0(X, N) \le h^0(X, Z + M) + h^1(X, Z)$. -/
@[expose]
def IsBongartzExactSeq (h : ℕ → I → I → ℕ) (d : I → Γ) (M N Z : I) : Prop :=
  d (Z + M) = d Z + d N ∧
    ∀ X : I, h 0 X Z ≤ h 0 X (Z + M) ∧
      h 0 X (Z + M) ≤ h 0 X Z + h 0 X N ∧
      h 0 X Z + h 0 X N ≤ h 0 X (Z + M) + h 1 X Z

/-- Unfolded characterization of `HallAlgebra.IsBongartzExactSeq`. -/
@[simp, grind =]
theorem isBongartzExactSeq_iff (h : ℕ → I → I → ℕ) (d : I → Γ) (M N Z : I) :
    IsBongartzExactSeq h d M N Z ↔
      d (Z + M) = d Z + d N ∧
        ∀ X : I, h 0 X Z ≤ h 0 X (Z + M) ∧
          h 0 X (Z + M) ≤ h 0 X Z + h 0 X N ∧
          h 0 X Z + h 0 X N ≤ h 0 X (Z + M) + h 1 X Z :=
  Iff.rfl

/-- Dimension-vector identity $d(Z + M) = d(Z) + d(N)$ of a Bongartz exact sequence. -/
theorem IsBongartzExactSeq.dim_add_eq {h : ℕ → I → I → ℕ} {d : I → Γ} {M N Z : I}
    (hB : IsBongartzExactSeq h d M N Z) :
    d (Z + M) = d Z + d N :=
  hB.1

/-- Connecting-morphism extension bound $h^0(X, N) \le h^0(X, M) + h^1(X, Z)$ deduced from
`HallAlgebra.IsBongartzExactSeq` when $h^0(X, Z + M) = h^0(X, Z) + h^0(X, M)$. -/
theorem IsBongartzExactSeq.hom_le_add_ext1 {h : ℕ → I → I → ℕ} {d : I → Γ} {M N Z : I}
    (hB : IsBongartzExactSeq h d M N Z)
    (hhom : ∀ X : I, h 0 X (Z + M) = h 0 X Z + h 0 X M) (X : I) :
    h 0 X N ≤ h 0 X M + h 1 X Z := by
  have hbd := (hB.2 X).2.2
  rw [hhom X] at hbd
  omega

/-- Riedtmann--Bongartz Hom-order theorem: if $Z \in I$ satisfies Bongartz Hom--extension exactness
from $M$ to $N$ with $d(Z + M) = d(Z) + d(M)$ in a left-cancellative additive carrier $\Gamma$ and
$h^0(X, Z + M) = h^0(X, Z) + h^0(X, M)$ for all $X \in I$, then $M \le_{\mathrm{hom}} N$. -/
theorem IsBongartzExactSeq.homDegenerates [IsLeftCancelAdd Γ] {h : ℕ → I → I → ℕ} {d : I → Γ}
    {M N Z : I} (hB : IsBongartzExactSeq h d M N Z)
    (hdim : d (Z + M) = d Z + d M)
    (hhom : ∀ X : I, h 0 X (Z + M) = h 0 X Z + h 0 X M) :
    HomDegenerates d (h 0) M N := by
  refine ⟨add_left_cancel (hdim.symm.trans hB.dim_add_eq), fun X ↦ ?_⟩
  have hle := (hB.2 X).2.1
  rw [hhom X] at hle
  omega

end BongartzExactSequences

/-! ### $A_2$ Kostant-partition Hom-order and Bongartz cancelling-module model -/

section A2KostantModel

/-- Dimension-vector map $(a, b, c) \mapsto (a + b, b + c) \in \mathbb{N} \times \mathbb{N}$ on the
Kostant partition monoid $\mathbb{N} \times \mathbb{N} \times \mathbb{N}$ of representations
$S_1^{\oplus a} \oplus M_{12}^{\oplus b} \oplus S_2^{\oplus c}$ of the $A_2$ quiver $1 \to 2$. -/
@[expose]
def a2KostantDimVec (p : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + p.2.1, p.2.1 + p.2.2)

/-- Unfolded definition of `HallAlgebra.a2KostantDimVec`. -/
theorem a2KostantDimVec_def (p : ℕ × ℕ × ℕ) :
    a2KostantDimVec p = (p.1 + p.2.1, p.2.1 + p.2.2) :=
  rfl

/-- Evaluation of `HallAlgebra.a2KostantDimVec` on an explicit triple `(a, b, c)`. -/
@[simp, grind =]
theorem a2KostantDimVec_apply (a b c : ℕ) :
    a2KostantDimVec (a, b, c) = (a + b, b + c) :=
  rfl

/-- `HallAlgebra.a2KostantDimVec` maps the zero Kostant partition to `(0, 0)`. -/
@[simp, grind =]
theorem a2KostantDimVec_zero :
    a2KostantDimVec (0 : ℕ × ℕ × ℕ) = 0 :=
  rfl

/-- Additivity of `HallAlgebra.a2KostantDimVec` on direct sums in
$\mathbb{N} \times \mathbb{N} \times \mathbb{N}$. -/
theorem a2KostantDimVec_add (p q : ℕ × ℕ × ℕ) :
    a2KostantDimVec (p + q) = a2KostantDimVec p + a2KostantDimVec q := by
  rcases p with ⟨a₁, b₁, c₁⟩
  rcases q with ⟨a₂, b₂, c₂⟩
  ext <;> dsimp [a2KostantDimVec] <;> omega

/-- Exact graded extension-dimension function of $\mathrm{mod}(k A_2)$ ($1 \to 2$) on the Kostant
partition monoid $\mathbb{N} \times \mathbb{N} \times \mathbb{N}$
($S_1^{\oplus a} \oplus M_{12}^{\oplus b} \oplus S_2^{\oplus c}$), given by
$h^0((a_1, b_1, c_1), (a_2, b_2, c_2)) = a_1 a_2 + b_1(a_2 + b_2) + c_1(b_2 + c_2)$,
$h^1((a_1, b_1, c_1), (a_2, b_2, c_2)) = a_1 c_2$, and $h^{n + 2} = 0$. -/
@[expose]
def a2KostantExtDim : ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℕ
  | 0, p, q => p.1 * q.1 + p.2.1 * (q.1 + q.2.1) + p.2.2 * (q.2.1 + q.2.2)
  | 1, p, q => p.1 * q.2.2
  | _ + 2, _, _ => 0

/-- Unfolded definition of `HallAlgebra.a2KostantExtDim`. -/
theorem a2KostantExtDim_def (n : ℕ) (p q : ℕ × ℕ × ℕ) :
    a2KostantExtDim n p q =
      match n with
      | 0 => p.1 * q.1 + p.2.1 * (q.1 + q.2.1) + p.2.2 * (q.2.1 + q.2.2)
      | 1 => p.1 * q.2.2
      | _ + 2 => 0 :=
  match n with
  | 0 | 1 | _ + 2 => rfl

/-- Degree-$0$ evaluation of `HallAlgebra.a2KostantExtDim`. -/
@[simp, grind =]
theorem a2KostantExtDim_zero (p q : ℕ × ℕ × ℕ) :
    a2KostantExtDim 0 p q = p.1 * q.1 + p.2.1 * (q.1 + q.2.1) + p.2.2 * (q.2.1 + q.2.2) :=
  rfl

/-- Degree-$1$ evaluation of `HallAlgebra.a2KostantExtDim`. -/
@[simp, grind =]
theorem a2KostantExtDim_one (p q : ℕ × ℕ × ℕ) :
    a2KostantExtDim 1 p q = p.1 * q.2.2 :=
  rfl

/-- Vanishing of `HallAlgebra.a2KostantExtDim` in all degrees $n + 2 \ge 2$. -/
@[simp, grind =]
theorem a2KostantExtDim_add_two (n : ℕ) (p q : ℕ × ℕ × ℕ) :
    a2KostantExtDim (n + 2) p q = 0 :=
  rfl

/-- Right additivity of `a2KostantExtDim 0` on direct sums in
$\mathbb{N} \times \mathbb{N} \times \mathbb{N}$. -/
theorem a2KostantExtDim_zero_add_right (X p q : ℕ × ℕ × ℕ) :
    a2KostantExtDim 0 X (p + q) = a2KostantExtDim 0 X p + a2KostantExtDim 0 X q := by
  rcases X with ⟨x, y, z⟩
  rcases p with ⟨a₁, b₁, c₁⟩
  rcases q with ⟨a₂, b₂, c₂⟩
  change x * (a₁ + a₂) + y * (a₁ + a₂ + (b₁ + b₂)) + z * (b₁ + b₂ + (c₁ + c₂)) =
    (x * a₁ + y * (a₁ + b₁) + z * (b₁ + c₁)) + (x * a₂ + y * (a₂ + b₂) + z * (b₂ + c₂))
  ring

/-- The $A_2$ Kostant graded extension-dimension function `HallAlgebra.a2KostantExtDim` is
hereditary (`HallAlgebra.IsHereditaryExtDim`). -/
theorem isHereditaryExtDim_a2KostantExtDim :
    IsHereditaryExtDim a2KostantExtDim := by
  intro i hi p q
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 k]
  rfl

/-- Auslander--Bongartz Hom-separation holds globally for `(a2KostantDimVec, a2KostantExtDim 0)` on
$\mathbb{N} \times \mathbb{N} \times \mathbb{N}$. -/
theorem isHomSeparated_a2Kostant :
    IsHomSeparated a2KostantDimVec (a2KostantExtDim 0) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ hdim hhom
  have hs1 := hhom (1, 0, 0)
  simp only [a2KostantExtDim_zero, one_mul, zero_mul, add_zero] at hs1
  simp only [a2KostantDimVec_apply, Prod.mk.injEq] at hdim
  simp only [Prod.mk.injEq]
  omega

/-- Exact characterization of Riedtmann's Hom-order on the $A_2$ Kostant partition monoid:
$p \le_{\mathrm{hom}} q$ holds if and only if $p$ and $q$ share the same dimension vector and
$p_1 \le q_1$. -/
theorem homDegenerates_a2Kostant_iff (p q : ℕ × ℕ × ℕ) :
    HomDegenerates a2KostantDimVec (a2KostantExtDim 0) p q ↔
      a2KostantDimVec p = a2KostantDimVec q ∧ p.1 ≤ q.1 := by
  rcases p with ⟨a₁, b₁, c₁⟩
  rcases q with ⟨a₂, b₂, c₂⟩
  refine ⟨fun ⟨hdim, hle⟩ ↦ ⟨hdim, ?_⟩, fun ⟨hdim, ha⟩ ↦ ⟨hdim, fun ⟨x, y, z⟩ ↦ ?_⟩⟩
  · simpa using hle (1, 0, 0)
  · simp only [a2KostantDimVec_apply, Prod.mk.injEq] at hdim
    simp only [a2KostantExtDim_zero, hdim.1, hdim.2]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left x ha) _) _

/-- In dimension vector $(1, 1)$, the indecomposable $A_2$-representation $M_{12} = (0, 1, 0)$
strictly degenerates to the split direct sum $S_1 \oplus S_2 = (1, 0, 1)$. -/
theorem strictHomDegenerates_a2_m12_s1_add_s2 :
    StrictHomDegenerates a2KostantDimVec (a2KostantExtDim 0) (0, 1, 0) (1, 0, 1) := by
  rw [strictHomDegenerates_iff, homDegenerates_a2Kostant_iff]
  simp

/-- Bongartz's cancelling module $Z = S_2 = (0, 0, 1)$ satisfies `HallAlgebra.IsBongartzExactSeq`
from $M_{12} = (0, 1, 0)$ to $S_1 \oplus S_2 = (1, 0, 1)$ (modeling
$0 \to S_2 \to S_2 \oplus M_{12} \to S_1 \oplus S_2 \to 0$). -/
theorem isBongartzExactSeq_a2_s2 :
    IsBongartzExactSeq a2KostantExtDim a2KostantDimVec (0, 1, 0) (1, 0, 1) (0, 0, 1) := by
  refine ⟨rfl, fun ⟨x, y, z⟩ ↦ ?_⟩
  simp only [a2KostantExtDim_zero, a2KostantExtDim_one, Prod.fst_add, Prod.snd_add]
  omega

/-- Choosing $Z = M_{12} = (0, 1, 0)$ fails `HallAlgebra.IsBongartzExactSeq` from $(0, 1, 0)$ to
$(1, 0, 1)$ because $h^1(S_1, M_{12}) = 0$ violates the connecting-morphism bound at
$X = S_1 = (1, 0, 0)$. -/
theorem not_isBongartzExactSeq_a2_m12 :
    ¬ IsBongartzExactSeq a2KostantExtDim a2KostantDimVec (0, 1, 0) (1, 0, 1) (0, 1, 0) := by
  intro hB
  have h := (hB.2 (1, 0, 0)).2.2
  simp at h

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Non-vacuity witness: on the nontrivial Kostant partition carrier
$\mathbb{N} \times \mathbb{N} \times \mathbb{N}$, `(a2KostantDimVec, a2KostantExtDim 0)` satisfies
`IsHomSeparated` and exhibits distinct classes sharing the same dimension vector with strict
Hom-degeneration. -/
theorem exists_isHomSeparated :
    ∃ (I Γ : Type) (_ : Nontrivial I) (d : I → Γ) (h₀ : I → I → ℕ) (M N : I),
      StrictHomDegenerates d h₀ M N ∧ IsHomSeparated d h₀ :=
  ⟨ℕ × ℕ × ℕ, ℕ × ℕ, inferInstance, a2KostantDimVec, a2KostantExtDim 0, (0, 1, 0), (1, 0, 1),
    strictHomDegenerates_a2_m12_s1_add_s2, isHomSeparated_a2Kostant⟩

/-- Non-tautology witness: on the nontrivial carrier $\mathbb{N}$, constant dimension-vector and
morphism-dimension functions fail `IsHomSeparated`. -/
theorem exists_not_isHomSeparated :
    ∃ (I Γ : Type) (_ : Nontrivial I) (d : I → Γ) (h₀ : I → I → ℕ),
      ¬ IsHomSeparated d h₀ := by
  refine ⟨ℕ, ℤ, inferInstance, fun _ ↦ 2, fun _ _ ↦ 1, fun hsep ↦ ?_⟩
  exact Nat.zero_ne_one (hsep rfl fun _ ↦ rfl)

/-- Non-vacuity witness: on the nontrivial Kostant partition monoid
$\mathbb{N} \times \mathbb{N} \times \mathbb{N}$, `isBongartzExactSeq_a2_s2` exhibits a genuine
Bongartz exact sequence between distinct classes $M \neq N$. -/
theorem exists_isBongartzExactSeq :
    ∃ (I Γ : Type) (_ : Nontrivial I) (_ : Add I) (_ : Add Γ)
      (h : ℕ → I → I → ℕ) (d : I → Γ) (M N Z : I),
      M ≠ N ∧ IsBongartzExactSeq h d M N Z :=
  ⟨ℕ × ℕ × ℕ, ℕ × ℕ, inferInstance, inferInstance, inferInstance,
    a2KostantExtDim, a2KostantDimVec, (0, 1, 0), (1, 0, 1), (0, 0, 1),
    by simp, isBongartzExactSeq_a2_s2⟩

/-- Non-tautology witness: on the nontrivial Kostant partition monoid
$\mathbb{N} \times \mathbb{N} \times \mathbb{N}$, `not_isBongartzExactSeq_a2_m12` exhibits a triple
failing `IsBongartzExactSeq`. -/
theorem exists_not_isBongartzExactSeq :
    ∃ (I Γ : Type) (_ : Nontrivial I) (_ : Add I) (_ : Add Γ)
      (h : ℕ → I → I → ℕ) (d : I → Γ) (M N Z : I),
      ¬ IsBongartzExactSeq h d M N Z :=
  ⟨ℕ × ℕ × ℕ, ℕ × ℕ, inferInstance, inferInstance, inferInstance,
    a2KostantExtDim, a2KostantDimVec, (0, 1, 0), (1, 0, 1), (0, 1, 0),
    not_isBongartzExactSeq_a2_m12⟩

end A2KostantModel

end HallAlgebra
