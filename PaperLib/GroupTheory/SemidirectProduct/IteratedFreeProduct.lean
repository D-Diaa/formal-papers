/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.SemidirectProduct.OneSidedCoprod

/-!
# Two-Sided Iterated Free-Product Comparison Homomorphisms

This module (`namespace PaperLib.GroupTheory.SemidirectProduct`) develops the two-sided
Feighn--Handel iterated free-product comparison homomorphisms and their canonical factorizations
through relative Higman--Neumann--Neumann presentations under standard Lean axioms:

- **Two-sided iterated free-product comparison maps**: the indexed subgroup family
  `iteratedTripleFactor`, the comparison homomorphism `iteratedTripleCoprodLift` from
  $(\Asterisk_{i=0}^n \psi^{-i}(D)) * E^\sharp * (\Asterisk_{i=0}^n \psi^i(C))$ to $F$, and its
  ascending range subgroup `iteratedTripleSubgroup`.
- **Transitions, retractions, and downward injectivity propagation**: stage embeddings
  `iteratedTripleTransition` and retractions `iteratedTripleRetract`, showing that injectivity of
  `iteratedTripleCoprodLift` (and of its relative HNN lift) propagates downward from stage $n$ to
  every stage $m \le n$.
- **Factorization through relative HNN presentations**: the lift `iteratedTripleToRelativeHNN`
  into `RelativeHNN` and the equivalence
  `iteratedTripleCoprodLift_injective_iff_toRelativeHNN_injective` when
  `relativeHNNToFreeByCyclic` is injective.
- **Concrete proper-subgroup witnesses on `FreeGroup ℤ`**: positive injectivity at every stage
  `n : ℕ` via `shiftTripleCoprodRetract` and overlapping non-injectivity
  `not_injective_iteratedTripleCoprodLift_overlap`.

## Main definitions

* `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleFactor`: the $(2n + 3)$-summand family
  sending backward indices to $\psi^{-i}(D)$, the middle index to $E^\sharp$, and forward
  indices to $\psi^i(C)$.
* `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleCoprodLift`: the comparison homomorphism
  $(\Asterisk_{i=0}^n \psi^{-i}(D)) * E^\sharp * (\Asterisk_{i=0}^n \psi^i(C)) \to^* F$.
* `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleSubgroup`: the ascending subgroup
  $(\bigsqcup_{i \le n} \psi^{-i}(D)) \sqcup E^\sharp \sqcup (\bigsqcup_{i \le n} \psi^i(C))$.
* `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleTransition`,
  `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleRetract`: stage $n \to n + 1$ transition
  and left-inverse retraction homomorphisms.
* `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleToRelativeHNN`: canonical lift of
  `iteratedTripleCoprodLift` into `RelativeHNN`.
* `PaperLib.GroupTheory.SemidirectProduct.shiftBackwardComplement`,
  `PaperLib.GroupTheory.SemidirectProduct.shiftTripleGenMap`,
  `PaperLib.GroupTheory.SemidirectProduct.shiftTripleCoprodRetract`: concrete proper backward
  complement $\langle e_{-2} \rangle \le \mathbf{F}(\mathbb{Z})$ and splitting retraction.

## Main results

* `PaperLib.GroupTheory.SemidirectProduct.range_iteratedTripleCoprodLift_eq`,
  `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleSubgroup_zero`,
  `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleSubgroup_le_of_le`,
  `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleSubgroup_le_orbitSubgroup`: range and
  lattice interface for `iteratedTripleSubgroup`.
* `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleRetract_comp_transition`,
  `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleTransition_injective`,
  `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleCoprodLift_injective_of_le`,
  `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleToRelativeHNN_injective_of_le`:
  left-inverse transition/retraction identities and downward propagation of injectivity.
* `relativeHNNToFreeByCyclic_comp_iteratedTripleToRelativeHNN` and
  `iteratedTripleCoprodLift_injective_iff_toRelativeHNN_injective` (in
  `PaperLib.GroupTheory.SemidirectProduct`): factorization through `RelativeHNN` and injectivity
  equivalence.
* `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleCoprodLift_shift_injective`,
  `PaperLib.GroupTheory.SemidirectProduct.iteratedTripleToRelativeHNN_shift_injective`,
  `PaperLib.GroupTheory.SemidirectProduct.not_injective_iteratedTripleCoprodLift_overlap`:
  proper-subgroup positive and overlapping non-injectivity witnesses on `FreeGroup ℤ`.

## References

* M. Feighn and M. Handel, *Mapping tori of free group automorphisms are coherent*, Ann. of Math.
  (2) **149** (1999), no. 3, 1061–1077.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, 1977, Chapter IV
  (Free Products and HNN Extensions), ISBN 3-540-07642-5.

## Tags

free-by-cyclic group, iterated free product, relative HNN extension, comparison homomorphism
-/

public section

namespace PaperLib.GroupTheory.SemidirectProduct

section TwoSidedIteratedFreeProducts

variable {F : Type*} [Group F]

/-- The indexed family of subgroups for the two-sided iterated free-product comparison map
$(\Asterisk_{i=0}^n \psi^{-i}(D)) * E^\sharp * (\Asterisk_{i=0}^n \psi^i(C))$. -/
@[expose]
def iteratedTripleFactor (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    Fin (n + 1) ⊕ Unit ⊕ Fin (n + 1) → Subgroup F :=
  Sum.elim (fun i : Fin (n + 1) ↦ D.map (ψ.symm ^ (i : ℕ)).toMonoidHom)
    (Sum.elim (fun _ : Unit ↦ Esharp) (fun i : Fin (n + 1) ↦ C.map (ψ ^ (i : ℕ)).toMonoidHom))

/-- Evaluation of `iteratedTripleFactor` on the $i$-th backward summand index `Sum.inl i`. -/
@[grind =]
theorem iteratedTripleFactor_inl (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) (i : Fin (n + 1)) :
    iteratedTripleFactor ψ D Esharp C n (Sum.inl i) = D.map (ψ.symm ^ (i : ℕ)).toMonoidHom := rfl

/-- Evaluation of `iteratedTripleFactor` on the middle core summand index
`Sum.inr (Sum.inl ())`. -/
@[grind =]
theorem iteratedTripleFactor_middle (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    iteratedTripleFactor ψ D Esharp C n (Sum.inr (Sum.inl ())) = Esharp := rfl

/-- Evaluation of `iteratedTripleFactor` on the $i$-th forward summand index
`Sum.inr (Sum.inr i)`. -/
@[grind =]
theorem iteratedTripleFactor_inr (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) (i : Fin (n + 1)) :
    iteratedTripleFactor ψ D Esharp C n (Sum.inr (Sum.inr i)) =
      C.map (ψ ^ (i : ℕ)).toMonoidHom := rfl

/-- Membership in the $i$-th backward factor of `iteratedTripleFactor` holds if and only if
$(\psi^i)(x) \in D$. -/
theorem mem_iteratedTripleFactor_inl_iff {ψ : F ≃* F} {D Esharp C : Subgroup F} {n : ℕ}
    {i : Fin (n + 1)} {x : F} :
    x ∈ iteratedTripleFactor ψ D Esharp C n (Sum.inl i) ↔ (ψ ^ (i : ℕ)) x ∈ D := by
  rw [iteratedTripleFactor_inl, Subgroup.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    change (ψ ^ (i : ℕ)) ((ψ⁻¹ ^ (i : ℕ)) d) ∈ D
    rw [inv_pow]
    simpa using hd
  · intro hx
    refine ⟨(ψ ^ (i : ℕ)) x, hx, ?_⟩
    change (ψ⁻¹ ^ (i : ℕ)) ((ψ ^ (i : ℕ)) x) = x
    rw [inv_pow]
    exact (ψ ^ (i : ℕ)).symm_apply_apply x

/-- Membership in the middle factor of `iteratedTripleFactor` holds if and only if
$x \in E^\sharp$. -/
theorem mem_iteratedTripleFactor_middle_iff {ψ : F ≃* F} {D Esharp C : Subgroup F} {n : ℕ}
    {x : F} :
    x ∈ iteratedTripleFactor ψ D Esharp C n (Sum.inr (Sum.inl ())) ↔ x ∈ Esharp :=
  Iff.rfl

/-- Membership in the $i$-th forward factor of `iteratedTripleFactor` holds if and only if
$(\psi^{-i})(x) \in C$. -/
theorem mem_iteratedTripleFactor_inr_iff {ψ : F ≃* F} {D Esharp C : Subgroup F} {n : ℕ}
    {i : Fin (n + 1)} {x : F} :
    x ∈ iteratedTripleFactor ψ D Esharp C n (Sum.inr (Sum.inr i)) ↔ (ψ.symm ^ (i : ℕ)) x ∈ C := by
  rw [iteratedTripleFactor_inr, Subgroup.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    change (ψ⁻¹ ^ (i : ℕ)) ((ψ ^ (i : ℕ)) c) ∈ C
    rw [inv_pow]
    simpa using hc
  · intro hx
    refine ⟨(ψ.symm ^ (i : ℕ)) x, hx, ?_⟩
    change (ψ ^ (i : ℕ)) ((ψ⁻¹ ^ (i : ℕ)) x) = x
    rw [inv_pow]
    exact (ψ ^ (i : ℕ)).apply_symm_apply x

/-- The two-sided iterated free-product comparison homomorphism
$(\Asterisk_{i=0}^n \psi^{-i}(D)) * E^\sharp * (\Asterisk_{i=0}^n \psi^i(C)) \to^* F$ induced by
the subgroup inclusions into $F$. -/
def iteratedTripleCoprodLift (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    Monoid.CoprodI (fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C n idx)) →* F :=
  Monoid.CoprodI.lift (fun idx ↦ (iteratedTripleFactor ψ D Esharp C n idx).subtype)

/-- `iteratedTripleCoprodLift` evaluates on a free-product factor generator `Monoid.CoprodI.of`
as the subgroup coercion $x \in F$. -/
@[simp, grind =]
theorem iteratedTripleCoprodLift_of (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (idx : Fin (n + 1) ⊕ Unit ⊕ Fin (n + 1)) (x : iteratedTripleFactor ψ D Esharp C n idx) :
    iteratedTripleCoprodLift ψ D Esharp C n (Monoid.CoprodI.of x) = (x : F) := by
  rw [iteratedTripleCoprodLift, Monoid.CoprodI.lift_of, Subgroup.coe_subtype]

/-- Precomposing `iteratedTripleCoprodLift` with `Monoid.CoprodI.of` at index `idx` yields the
subgroup inclusion `(iteratedTripleFactor ψ D Esharp C n idx).subtype`. -/
theorem iteratedTripleCoprodLift_comp_of (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (idx : Fin (n + 1) ⊕ Unit ⊕ Fin (n + 1)) :
    (iteratedTripleCoprodLift ψ D Esharp C n).comp
      (Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedTripleFactor ψ D Esharp C n j)) (i := idx)) =
      (iteratedTripleFactor ψ D Esharp C n idx).subtype := by
  ext x
  exact iteratedTripleCoprodLift_of ψ D Esharp C n idx x

/-- The two-sided ascending subgroup
$(\bigsqcup_{i \le n} \psi^{-i}(D)) \sqcup E^\sharp \sqcup (\bigsqcup_{i \le n} \psi^i(C)) \le F$
formed by the range of `iteratedTripleCoprodLift`. -/
def iteratedTripleSubgroup (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) : Subgroup F :=
  (⨆ i : Fin (n + 1), D.map (ψ.symm ^ (i : ℕ)).toMonoidHom) ⊔ Esharp ⊔
    (⨆ i : Fin (n + 1), C.map (ψ ^ (i : ℕ)).toMonoidHom)

/-- Each backward iterate $\psi^{-i}(D)$ ($0 \le i \le n$) lies in `iteratedTripleSubgroup`. -/
theorem map_symm_pow_le_iteratedTripleSubgroup (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (i : Fin (n + 1)) :
    D.map (ψ.symm ^ (i : ℕ)).toMonoidHom ≤ iteratedTripleSubgroup ψ D Esharp C n :=
  le_sup_of_le_left (le_sup_of_le_left
    (le_iSup (fun j : Fin (n + 1) ↦ D.map (ψ.symm ^ (j : ℕ)).toMonoidHom) i))

/-- The core subgroup $E^\sharp$ lies in `iteratedTripleSubgroup`. -/
theorem le_iteratedTripleSubgroup_middle (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    Esharp ≤ iteratedTripleSubgroup ψ D Esharp C n :=
  le_sup_of_le_left le_sup_right

/-- Each forward iterate $\psi^i(C)$ ($0 \le i \le n$) lies in `iteratedTripleSubgroup`. -/
theorem map_pow_le_iteratedTripleSubgroup (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (i : Fin (n + 1)) :
    C.map (ψ ^ (i : ℕ)).toMonoidHom ≤ iteratedTripleSubgroup ψ D Esharp C n :=
  le_sup_of_le_right (le_iSup (fun j : Fin (n + 1) ↦ C.map (ψ ^ (j : ℕ)).toMonoidHom) i)

/-- Universal join characterization: `iteratedTripleSubgroup ψ D Esharp C n ≤ H` if and only if
$H$ contains every backward iterate $\psi^{-i}(D)$, $E^\sharp$, and every forward iterate
$\psi^i(C)$ ($0 \le i \le n$). -/
theorem iteratedTripleSubgroup_le_iff {ψ : F ≃* F} {D Esharp C H : Subgroup F} {n : ℕ} :
    iteratedTripleSubgroup ψ D Esharp C n ≤ H ↔
      (∀ i : Fin (n + 1), D.map (ψ.symm ^ (i : ℕ)).toMonoidHom ≤ H) ∧
      Esharp ≤ H ∧
      (∀ i : Fin (n + 1), C.map (ψ ^ (i : ℕ)).toMonoidHom ≤ H) := by
  refine ⟨fun h ↦ ⟨fun i ↦ (map_symm_pow_le_iteratedTripleSubgroup ψ D Esharp C n i).trans h,
    (le_iteratedTripleSubgroup_middle ψ D Esharp C n).trans h,
    fun i ↦ (map_pow_le_iteratedTripleSubgroup ψ D Esharp C n i).trans h⟩, ?_⟩
  rintro ⟨hD, hE, hC⟩
  exact sup_le (sup_le (iSup_le hD) hE) (iSup_le hC)

/-- Monotonicity of `iteratedTripleSubgroup` in the subgroup parameters $(D, E^\sharp, C)$. -/
@[gcongr]
theorem iteratedTripleSubgroup_mono (ψ : F ≃* F) {D₁ D₂ E₁ E₂ C₁ C₂ : Subgroup F}
    (hD : D₁ ≤ D₂) (hE : E₁ ≤ E₂) (hC : C₁ ≤ C₂) (n : ℕ) :
    iteratedTripleSubgroup ψ D₁ E₁ C₁ n ≤ iteratedTripleSubgroup ψ D₂ E₂ C₂ n :=
  iteratedTripleSubgroup_le_iff.mpr
    ⟨fun i ↦ (Subgroup.map_mono hD).trans
      (map_symm_pow_le_iteratedTripleSubgroup ψ D₂ E₂ C₂ n i),
     hE.trans (le_iteratedTripleSubgroup_middle ψ D₂ E₂ C₂ n),
     fun i ↦ (Subgroup.map_mono hC).trans (map_pow_le_iteratedTripleSubgroup ψ D₂ E₂ C₂ n i)⟩

/-- Stage monotonicity of `iteratedTripleSubgroup`: $m \le n$ implies
`iteratedTripleSubgroup ψ D Esharp C m ≤ iteratedTripleSubgroup ψ D Esharp C n`. -/
@[gcongr]
theorem iteratedTripleSubgroup_le_of_le (ψ : F ≃* F) (D Esharp C : Subgroup F)
    {m n : ℕ} (hmn : m ≤ n) :
    iteratedTripleSubgroup ψ D Esharp C m ≤ iteratedTripleSubgroup ψ D Esharp C n :=
  iteratedTripleSubgroup_le_iff.mpr
    ⟨fun i ↦ map_symm_pow_le_iteratedTripleSubgroup ψ D Esharp C n
      (i.castLE (Nat.succ_le_succ hmn)),
     le_iteratedTripleSubgroup_middle ψ D Esharp C n,
     fun i ↦ map_pow_le_iteratedTripleSubgroup ψ D Esharp C n (i.castLE (Nat.succ_le_succ hmn))⟩

/-- Successor recurrence for `iteratedTripleSubgroup` adjoining $\psi^{-(n+1)}(D)$ and
$\psi^{n+1}(C)$ at stage $n + 1$. -/
theorem iteratedTripleSubgroup_succ (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    iteratedTripleSubgroup ψ D Esharp C (n + 1) =
      iteratedTripleSubgroup ψ D Esharp C n ⊔
        D.map (ψ.symm ^ (n + 1)).toMonoidHom ⊔
        C.map (ψ ^ (n + 1)).toMonoidHom := by
  refine le_antisymm (iteratedTripleSubgroup_le_iff.mpr ⟨?_, ?_, ?_⟩)
    (sup_le (sup_le (iteratedTripleSubgroup_le_of_le ψ D Esharp C (Nat.le_succ n))
      (map_symm_pow_le_iteratedTripleSubgroup ψ D Esharp C (n + 1) (Fin.last (n + 1))))
      (map_pow_le_iteratedTripleSubgroup ψ D Esharp C (n + 1) (Fin.last (n + 1))))
  · intro i
    induction i using Fin.lastCases with
    | last => exact le_sup_of_le_left le_sup_right
    | cast j => exact le_sup_of_le_left (le_sup_of_le_left
        (map_symm_pow_le_iteratedTripleSubgroup ψ D Esharp C n j))
  · exact le_sup_of_le_left (le_sup_of_le_left
      (le_iteratedTripleSubgroup_middle ψ D Esharp C n))
  · intro i
    induction i using Fin.lastCases with
    | last => exact le_sup_right
    | cast j => exact le_sup_of_le_left (le_sup_of_le_left
        (map_pow_le_iteratedTripleSubgroup ψ D Esharp C n j))

/-- Whenever $D, E^\sharp, C \le Z^\sharp$, every ascending subgroup `iteratedTripleSubgroup` is
contained in the $\psi$-orbit subgroup `FreeByCyclic.orbitSubgroup ψ Zsharp`. -/
theorem iteratedTripleSubgroup_le_orbitSubgroup {ψ : F ≃* F} {Zsharp D Esharp C : Subgroup F}
    (hD : D ≤ Zsharp) (hE : Esharp ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ) :
    iteratedTripleSubgroup ψ D Esharp C n ≤ FreeByCyclic.orbitSubgroup ψ Zsharp := by
  refine iteratedTripleSubgroup_le_iff.mpr ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · have hpow : (ψ.symm ^ (i : ℕ)).toMonoidHom = (ψ ^ (-(i : ℕ) : ℤ)).toMonoidHom := by
      ext x
      change (ψ⁻¹ ^ (i : ℕ)) x = (ψ ^ (-(i : ℕ) : ℤ)) x
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hpow]
    exact (Subgroup.map_mono (hD.trans (FreeByCyclic.le_orbitSubgroup ψ Zsharp))).trans
      (FreeByCyclic.map_zpow_le_orbitSubgroup ψ Zsharp (-(i : ℕ) : ℤ))
  · exact hE.trans (FreeByCyclic.le_orbitSubgroup ψ Zsharp)
  · rw [← zpow_natCast]
    exact (Subgroup.map_mono (hC.trans (FreeByCyclic.le_orbitSubgroup ψ Zsharp))).trans
      (FreeByCyclic.map_zpow_le_orbitSubgroup ψ Zsharp ((i : ℕ) : ℤ))

private lemma iteratedTripleFactor_le_iSup_range (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (idx : Fin (n + 1) ⊕ Unit ⊕ Fin (n + 1)) :
    iteratedTripleFactor ψ D Esharp C n idx ≤
      ⨆ j : Fin (n + 1) ⊕ Unit ⊕ Fin (n + 1),
        (iteratedTripleFactor ψ D Esharp C n j).subtype.range := by
  have h := le_iSup
    (fun j : Fin (n + 1) ⊕ Unit ⊕ Fin (n + 1) ↦
      (iteratedTripleFactor ψ D Esharp C n j).subtype.range) idx
  rwa [Subgroup.range_subtype] at h

/-- The range of `iteratedTripleCoprodLift` equals `iteratedTripleSubgroup`. -/
theorem range_iteratedTripleCoprodLift_eq (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    (iteratedTripleCoprodLift ψ D Esharp C n).range =
      iteratedTripleSubgroup ψ D Esharp C n := by
  rw [iteratedTripleCoprodLift, Monoid.CoprodI.range_eq_iSup]
  refine le_antisymm (iSup_le fun idx ↦ ?_) (iteratedTripleSubgroup_le_iff.mpr ⟨?_, ?_, ?_⟩)
  · rcases idx with i | ⟨⟨⟩⟩ | i
    · rw [Subgroup.range_subtype]
      exact map_symm_pow_le_iteratedTripleSubgroup ψ D Esharp C n i
    · rw [Subgroup.range_subtype]
      exact le_iteratedTripleSubgroup_middle ψ D Esharp C n
    · rw [Subgroup.range_subtype]
      exact map_pow_le_iteratedTripleSubgroup ψ D Esharp C n i
  · exact fun i ↦ iteratedTripleFactor_le_iSup_range ψ D Esharp C n (Sum.inl i)
  · exact iteratedTripleFactor_le_iSup_range ψ D Esharp C n (Sum.inr (Sum.inl ()))
  · exact fun i ↦ iteratedTripleFactor_le_iSup_range ψ D Esharp C n (Sum.inr (Sum.inr i))

/-- `iteratedTripleCoprodLift` is surjective onto $F$ if and only if
`iteratedTripleSubgroup ψ D Esharp C n = ⊤`. -/
theorem iteratedTripleCoprodLift_surjective_iff (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    Function.Surjective (iteratedTripleCoprodLift ψ D Esharp C n) ↔
      iteratedTripleSubgroup ψ D Esharp C n = ⊤ := by
  rw [← MonoidHom.range_eq_top, range_iteratedTripleCoprodLift_eq]

/-- At $n = 0$, the two-sided ascending subgroup `iteratedTripleSubgroup` equals
$D \sqcup E^\sharp \sqcup C$. -/
@[simp, grind =]
theorem iteratedTripleSubgroup_zero (ψ : F ≃* F) (D Esharp C : Subgroup F) :
    iteratedTripleSubgroup ψ D Esharp C 0 = D ⊔ Esharp ⊔ C := by
  rw [iteratedTripleSubgroup]
  have hD : (⨆ i : Fin 1, D.map (ψ.symm ^ (i : ℕ)).toMonoidHom) = D := by
    rw [iSup_unique]
    exact Subgroup.map_id D
  have hC : (⨆ i : Fin 1, C.map (ψ ^ (i : ℕ)).toMonoidHom) = C := by
    rw [iSup_unique]
    exact Subgroup.map_id C
  rw [hD, hC]

/-- At $n = 0$, the range of `iteratedTripleCoprodLift` is $D \sqcup E^\sharp \sqcup C$. -/
theorem range_iteratedTripleCoprodLift_zero (ψ : F ≃* F) (D Esharp C : Subgroup F) :
    (iteratedTripleCoprodLift ψ D Esharp C 0).range = D ⊔ Esharp ⊔ C := by
  rw [range_iteratedTripleCoprodLift_eq, iteratedTripleSubgroup_zero]

/-- The canonical transition homomorphism from the $n$-th two-sided iterated free product to the
$(n + 1)$-st two-sided iterated free product. -/
def iteratedTripleTransition (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    Monoid.CoprodI (fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C n idx)) →*
      Monoid.CoprodI (fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) idx)) :=
  Monoid.CoprodI.lift fun idx ↦ match idx with
    | Sum.inl i =>
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) j))
        (i := Sum.inl i.castSucc)
    | Sum.inr (Sum.inl ()) =>
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) j))
        (i := Sum.inr (Sum.inl ()))
    | Sum.inr (Sum.inr i) =>
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) j))
        (i := Sum.inr (Sum.inr i.castSucc))

/-- Evaluation of `iteratedTripleTransition` on the $i$-th backward generator. -/
@[simp, grind =]
theorem iteratedTripleTransition_of_inl (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (i : Fin (n + 1)) (x : D.map ((ψ.symm ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedTripleTransition ψ D Esharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C n idx))
        (i := Sum.inl i) x) =
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) j))
        (i := Sum.inl i.castSucc) x := by
  unfold iteratedTripleTransition
  rfl

/-- Evaluation of `iteratedTripleTransition` on a middle core generator. -/
@[simp, grind =]
theorem iteratedTripleTransition_of_middle (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (x : Esharp) :
    iteratedTripleTransition ψ D Esharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C n idx))
        (i := Sum.inr (Sum.inl ())) x) =
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) j))
        (i := Sum.inr (Sum.inl ())) x := by
  unfold iteratedTripleTransition
  rfl

/-- Evaluation of `iteratedTripleTransition` on the $i$-th forward generator. -/
@[simp, grind =]
theorem iteratedTripleTransition_of_inr (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (i : Fin (n + 1)) (x : C.map ((ψ ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedTripleTransition ψ D Esharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C n idx))
        (i := Sum.inr (Sum.inr i)) x) =
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) j))
        (i := Sum.inr (Sum.inr i.castSucc)) x := by
  unfold iteratedTripleTransition
  rfl

/-- The retraction homomorphism from the $(n + 1)$-st two-sided iterated free product to the
$n$-th two-sided iterated free product, sending the $(n + 1)$-st outer summands to $1$. -/
def iteratedTripleRetract (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    Monoid.CoprodI (fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) idx)) →*
      Monoid.CoprodI (fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C n idx)) :=
  Monoid.CoprodI.lift fun idx ↦ match idx with
    | Sum.inl i =>
      if h : (i : ℕ) < n + 1 then
        Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k))
          (i := Sum.inl ⟨i.1, h⟩)
      else 1
    | Sum.inr (Sum.inl ()) =>
      Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k))
        (i := Sum.inr (Sum.inl ()))
    | Sum.inr (Sum.inr i) =>
      if h : (i : ℕ) < n + 1 then
        Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k))
          (i := Sum.inr (Sum.inr ⟨i.1, h⟩))
      else 1

/-- `iteratedTripleRetract` maps the $i$-th backward generator at `Sum.inl i.castSucc` to the
$i$-th backward generator at stage $n$. -/
@[simp, grind =]
theorem iteratedTripleRetract_of_inl_castSucc (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (i : Fin (n + 1)) (x : D.map ((ψ.symm ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedTripleRetract ψ D Esharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) idx))
        (i := Sum.inl i.castSucc) x) =
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedTripleFactor ψ D Esharp C n j))
        (i := Sum.inl i) x := by
  unfold iteratedTripleRetract
  let f : ↥(iteratedTripleFactor ψ D Esharp C (n + 1) (Sum.inl i.castSucc)) →*
      Monoid.CoprodI (fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k)) :=
    if h : (i.castSucc : ℕ) < n + 1 then
      Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k))
        (i := Sum.inl ⟨(i.castSucc : ℕ), h⟩)
    else 1
  exact DFunLike.congr_fun
    (dite_eq_left_of_eq_true (eq_true i.2) :
      f = Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k))
        (i := Sum.inl i)) x

/-- `iteratedTripleRetract` kills the $(n + 1)$-st backward generator at
`Sum.inl (Fin.last (n + 1))`. -/
@[simp, grind =]
theorem iteratedTripleRetract_of_inl_last (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (x : D.map ((ψ.symm ^ (n + 1) : F ≃* F) : F →* F)) :
    iteratedTripleRetract ψ D Esharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) idx))
        (i := Sum.inl (Fin.last (n + 1))) x) = 1 := by
  unfold iteratedTripleRetract
  let f : ↥(iteratedTripleFactor ψ D Esharp C (n + 1) (Sum.inl (Fin.last (n + 1)))) →*
      Monoid.CoprodI (fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k)) :=
    if h : (Fin.last (n + 1) : ℕ) < n + 1 then
      Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k))
        (i := Sum.inl ⟨(Fin.last (n + 1) : ℕ), h⟩)
    else 1
  exact DFunLike.congr_fun
    (dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl _) : f = 1) x

/-- Evaluation of `iteratedTripleRetract` on a middle core generator. -/
@[simp, grind =]
theorem iteratedTripleRetract_of_middle (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (x : Esharp) :
    iteratedTripleRetract ψ D Esharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) idx))
        (i := Sum.inr (Sum.inl ())) x) =
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedTripleFactor ψ D Esharp C n j))
        (i := Sum.inr (Sum.inl ())) x := by
  unfold iteratedTripleRetract
  rfl

/-- `iteratedTripleRetract` maps the $i$-th forward generator at `Sum.inr (Sum.inr i.castSucc)` to
the $i$-th forward generator at stage $n$. -/
@[simp, grind =]
theorem iteratedTripleRetract_of_inr_castSucc (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (i : Fin (n + 1)) (x : C.map ((ψ ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedTripleRetract ψ D Esharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) idx))
        (i := Sum.inr (Sum.inr i.castSucc)) x) =
      Monoid.CoprodI.of (M := fun j ↦ ↥(iteratedTripleFactor ψ D Esharp C n j))
        (i := Sum.inr (Sum.inr i)) x := by
  unfold iteratedTripleRetract
  let f : ↥(iteratedTripleFactor ψ D Esharp C (n + 1) (Sum.inr (Sum.inr i.castSucc))) →*
      Monoid.CoprodI (fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k)) :=
    if h : (i.castSucc : ℕ) < n + 1 then
      Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k))
        (i := Sum.inr (Sum.inr ⟨(i.castSucc : ℕ), h⟩))
    else 1
  exact DFunLike.congr_fun
    (dite_eq_left_of_eq_true (eq_true i.2) :
      f = Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k))
        (i := Sum.inr (Sum.inr i))) x

/-- `iteratedTripleRetract` kills the $(n + 1)$-st forward generator at
`Sum.inr (Sum.inr (Fin.last (n + 1)))`. -/
@[simp, grind =]
theorem iteratedTripleRetract_of_inr_last (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ)
    (x : C.map ((ψ ^ (n + 1) : F ≃* F) : F →* F)) :
    iteratedTripleRetract ψ D Esharp C n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C (n + 1) idx))
        (i := Sum.inr (Sum.inr (Fin.last (n + 1)))) x) = 1 := by
  unfold iteratedTripleRetract
  let f : ↥(iteratedTripleFactor ψ D Esharp C (n + 1) (Sum.inr (Sum.inr (Fin.last (n + 1))))) →*
      Monoid.CoprodI (fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k)) :=
    if h : (Fin.last (n + 1) : ℕ) < n + 1 then
      Monoid.CoprodI.of (M := fun k ↦ ↥(iteratedTripleFactor ψ D Esharp C n k))
        (i := Sum.inr (Sum.inr ⟨(Fin.last (n + 1) : ℕ), h⟩))
    else 1
  exact DFunLike.congr_fun
    (dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl _) : f = 1) x

/-- The retraction `iteratedTripleRetract` is a left inverse to `iteratedTripleTransition`. -/
theorem iteratedTripleRetract_comp_transition (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    (iteratedTripleRetract ψ D Esharp C n).comp (iteratedTripleTransition ψ D Esharp C n) =
      MonoidHom.id _ := by
  ext idx x
  rcases idx with i | ⟨⟨⟩⟩ | i
  · exact iteratedTripleRetract_of_inl_castSucc ψ D Esharp C n i x
  · exact iteratedTripleRetract_of_middle ψ D Esharp C n x
  · exact iteratedTripleRetract_of_inr_castSucc ψ D Esharp C n i x

/-- The transition homomorphism `iteratedTripleTransition` is injective for every
$n \in \mathbb{N}$. -/
theorem iteratedTripleTransition_injective (ψ : F ≃* F) (D Esharp C : Subgroup F) (n : ℕ) :
    Function.Injective (iteratedTripleTransition ψ D Esharp C n) :=
  Function.LeftInverse.injective (fun x ↦
    DFunLike.congr_fun (iteratedTripleRetract_comp_transition ψ D Esharp C n) x)

/-- Composing `iteratedTripleCoprodLift` at stage $n + 1$ with `iteratedTripleTransition` recovers
`iteratedTripleCoprodLift` at stage $n$. -/
theorem iteratedTripleCoprodLift_succ_comp_transition (ψ : F ≃* F) (D Esharp C : Subgroup F)
    (n : ℕ) :
    (iteratedTripleCoprodLift ψ D Esharp C (n + 1)).comp
      (iteratedTripleTransition ψ D Esharp C n) =
      iteratedTripleCoprodLift ψ D Esharp C n := by
  unfold iteratedTripleCoprodLift iteratedTripleTransition
  ext idx x
  rcases idx with i | ⟨⟨⟩⟩ | i <;> rfl

/-- If `iteratedTripleCoprodLift` at stage $n + 1$ is injective, then `iteratedTripleCoprodLift`
at stage $n$ is injective. -/
theorem iteratedTripleCoprodLift_injective_of_succ {ψ : F ≃* F} {D Esharp C : Subgroup F}
    {n : ℕ} (h : Function.Injective (iteratedTripleCoprodLift ψ D Esharp C (n + 1))) :
    Function.Injective (iteratedTripleCoprodLift ψ D Esharp C n) := by
  rw [← iteratedTripleCoprodLift_succ_comp_transition ψ D Esharp C n, MonoidHom.coe_comp]
  exact h.comp (iteratedTripleTransition_injective ψ D Esharp C n)

/-- If `iteratedTripleCoprodLift` at stage $n$ is injective and $m \le n$, then
`iteratedTripleCoprodLift` at stage $m$ is injective. -/
theorem iteratedTripleCoprodLift_injective_of_le {ψ : F ≃* F} {D Esharp C : Subgroup F}
    {m n : ℕ} (hmn : m ≤ n)
    (h : Function.Injective (iteratedTripleCoprodLift ψ D Esharp C n)) :
    Function.Injective (iteratedTripleCoprodLift ψ D Esharp C m) := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (iteratedTripleCoprodLift_injective_of_succ h)

/-- Conjugating `RelativeHNN.inl` of the backward base pullback `iteratedImageToBase ψ.symm` by
$t^i$ and mapping into `FreeByCyclic` yields `SemidirectProduct.inl`. -/
theorem relativeHNNToFreeByCyclic_conj_inl_pow_symm (ψ : F ≃* F) (Zsharp Xsharp D : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp) (hD : D ≤ Zsharp) (i : ℕ)
    (x : D.map ((ψ.symm ^ i : F ≃* F) : F →* F)) :
    relativeHNNToFreeByCyclic ψ Zsharp Xsharp hX
      (((MulAut.conj ((RelativeHNN.t ψ Zsharp Xsharp hX) ^ i)).toMonoidHom.comp
        ((RelativeHNN.inl ψ Zsharp Xsharp hX).comp
          (iteratedImageToBase ψ.symm Zsharp D hD i))) x) =
      SemidirectProduct.inl x.1 := by
  let π := relativeHNNToFreeByCyclic ψ Zsharp Xsharp hX
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.comp_apply,
    π.map_mul, π.map_mul, π.map_inv, π.map_pow,
    relativeHNNToFreeByCyclic_t, relativeHNNToFreeByCyclic_inl, coe_iteratedImageToBase]
  have hconj := FreeByCyclic.t_zpow_inv_mul_inl_mul_t_zpow ψ (-(i : ℤ)) ((ψ.symm ^ i).symm x.1)
  rw [neg_neg, zpow_neg, zpow_natCast] at hconj
  have hcancel : (ψ ^ (-(i : ℤ))) ((ψ.symm ^ i).symm x.1) = x.1 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (ψ.symm ^ i).apply_symm_apply x.1
  rw [hcancel] at hconj
  exact hconj

/-- The canonical homomorphism from the two-sided iterated free product
$(\Asterisk_{i=0}^n \psi^{-i}(D)) * E^\sharp * (\Asterisk_{i=0}^n \psi^i(C))$ into
`RelativeHNN`. -/
def iteratedTripleToRelativeHNN (ψ : F ≃* F) (Zsharp Xsharp D Esharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp)
    (hD : D ≤ Zsharp) (hE : Esharp ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ) :
    Monoid.CoprodI (fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C n idx)) →*
      RelativeHNN ψ Zsharp Xsharp hX :=
  Monoid.CoprodI.lift fun idx ↦ match idx with
    | Sum.inl i =>
      (MulAut.conj ((RelativeHNN.t ψ Zsharp Xsharp hX) ^ (i : ℕ))).toMonoidHom.comp
        ((RelativeHNN.inl ψ Zsharp Xsharp hX).comp
          (iteratedImageToBase ψ.symm Zsharp D hD (i : ℕ)))
    | Sum.inr (Sum.inl ()) =>
      (RelativeHNN.inl ψ Zsharp Xsharp hX).comp (Subgroup.inclusion hE)
    | Sum.inr (Sum.inr i) =>
      (MulAut.conj ((RelativeHNN.t ψ Zsharp Xsharp hX)⁻¹ ^ (i : ℕ))).toMonoidHom.comp
        ((RelativeHNN.inl ψ Zsharp Xsharp hX).comp
          (iteratedImageToBase ψ Zsharp C hC (i : ℕ)))

/-- `iteratedTripleToRelativeHNN` evaluates on the $i$-th backward iterate factor generator
$x \in \psi^{-i}(D)$ by conjugating `RelativeHNN.inl` of `iteratedImageToBase ψ.symm` by
$t^i$. -/
@[simp, grind =]
theorem iteratedTripleToRelativeHNN_of_inl (ψ : F ≃* F) (Zsharp Xsharp D Esharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp)
    (hD : D ≤ Zsharp) (hE : Esharp ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ)
    (i : Fin (n + 1)) (x : D.map ((ψ.symm ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C n idx))
        (i := Sum.inl i) x) =
      (RelativeHNN.t ψ Zsharp Xsharp hX) ^ (i : ℕ) *
        RelativeHNN.inl ψ Zsharp Xsharp hX (iteratedImageToBase ψ.symm Zsharp D hD (i : ℕ) x) *
        ((RelativeHNN.t ψ Zsharp Xsharp hX) ^ (i : ℕ))⁻¹ := by
  unfold iteratedTripleToRelativeHNN
  rfl

/-- `iteratedTripleToRelativeHNN` evaluates on a middle factor generator $x \in E^\sharp$ by
embedding it via `RelativeHNN.inl`. -/
@[simp, grind =]
theorem iteratedTripleToRelativeHNN_of_middle (ψ : F ≃* F) (Zsharp Xsharp D Esharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp)
    (hD : D ≤ Zsharp) (hE : Esharp ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ) (x : Esharp) :
    iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C n idx))
        (i := Sum.inr (Sum.inl ())) x) =
      RelativeHNN.inl ψ Zsharp Xsharp hX ⟨x.1, hE x.2⟩ := by
  unfold iteratedTripleToRelativeHNN
  rfl

/-- `iteratedTripleToRelativeHNN` evaluates on the $i$-th forward iterate factor generator
$x \in \psi^i(C)$ by conjugating `RelativeHNN.inl` of `iteratedImageToBase` by $t^{-i}$. -/
@[simp, grind =]
theorem iteratedTripleToRelativeHNN_of_inr (ψ : F ≃* F) (Zsharp Xsharp D Esharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp)
    (hD : D ≤ Zsharp) (hE : Esharp ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ)
    (i : Fin (n + 1)) (x : C.map ((ψ ^ (i : ℕ) : F ≃* F) : F →* F)) :
    iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC n
      (Monoid.CoprodI.of (M := fun idx ↦ ↥(iteratedTripleFactor ψ D Esharp C n idx))
        (i := Sum.inr (Sum.inr i)) x) =
      (RelativeHNN.t ψ Zsharp Xsharp hX)⁻¹ ^ (i : ℕ) *
        RelativeHNN.inl ψ Zsharp Xsharp hX (iteratedImageToBase ψ Zsharp C hC (i : ℕ) x) *
        ((RelativeHNN.t ψ Zsharp Xsharp hX)⁻¹ ^ (i : ℕ))⁻¹ := by
  unfold iteratedTripleToRelativeHNN
  rfl

/-- Composing `iteratedTripleToRelativeHNN` at stage $n + 1$ with `iteratedTripleTransition`
recovers `iteratedTripleToRelativeHNN` at stage $n$. -/
theorem iteratedTripleToRelativeHNN_succ_comp_transition (ψ : F ≃* F)
    (Zsharp Xsharp D Esharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp)
    (hD : D ≤ Zsharp) (hE : Esharp ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ) :
    (iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC (n + 1)).comp
      (iteratedTripleTransition ψ D Esharp C n) =
      iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC n := by
  unfold iteratedTripleToRelativeHNN iteratedTripleTransition
  ext idx x
  rcases idx with i | ⟨⟨⟩⟩ | i <;> rfl

/-- If `iteratedTripleToRelativeHNN` at stage $n + 1$ is injective, then
`iteratedTripleToRelativeHNN` at stage $n$ is injective. -/
theorem iteratedTripleToRelativeHNN_injective_of_succ {ψ : F ≃* F}
    {Zsharp Xsharp D Esharp C : Subgroup F}
    {hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp}
    {hD : D ≤ Zsharp} {hE : Esharp ≤ Zsharp} {hC : C ≤ Zsharp} {n : ℕ}
    (h : Function.Injective
      (iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC (n + 1))) :
    Function.Injective
      (iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC n) := by
  rw [← iteratedTripleToRelativeHNN_succ_comp_transition ψ Zsharp Xsharp D Esharp C hX hD hE hC n,
    MonoidHom.coe_comp]
  exact h.comp (iteratedTripleTransition_injective ψ D Esharp C n)

/-- If `iteratedTripleToRelativeHNN` at stage $n$ is injective and $m \le n$, then
`iteratedTripleToRelativeHNN` at stage $m$ is injective. -/
theorem iteratedTripleToRelativeHNN_injective_of_le {ψ : F ≃* F}
    {Zsharp Xsharp D Esharp C : Subgroup F}
    {hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp}
    {hD : D ≤ Zsharp} {hE : Esharp ≤ Zsharp} {hC : C ≤ Zsharp} {m n : ℕ} (hmn : m ≤ n)
    (h : Function.Injective
      (iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC n)) :
    Function.Injective
      (iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC m) := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (iteratedTripleToRelativeHNN_injective_of_succ h)

/-- The two-sided iterated comparison map `iteratedTripleCoprodLift` factors through
`RelativeHNN` via `iteratedTripleToRelativeHNN` and `relativeHNNToFreeByCyclic`. -/
theorem relativeHNNToFreeByCyclic_comp_iteratedTripleToRelativeHNN (ψ : F ≃* F)
    (Zsharp Xsharp D Esharp C : Subgroup F)
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp)
    (hD : D ≤ Zsharp) (hE : Esharp ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ) :
    (relativeHNNToFreeByCyclic ψ Zsharp Xsharp hX).comp
      (iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC n) =
      SemidirectProduct.inl.comp (iteratedTripleCoprodLift ψ D Esharp C n) := by
  refine Monoid.CoprodI.ext_hom _ _ fun idx ↦ ?_
  rcases idx with i | ⟨⟨⟩⟩ | i
  · refine MonoidHom.ext fun x ↦ ?_
    exact relativeHNNToFreeByCyclic_conj_inl_pow_symm ψ Zsharp Xsharp D hX hD i x
  · refine MonoidHom.ext fun x ↦ ?_
    exact relativeHNNToFreeByCyclic_inl ψ Zsharp Xsharp hX ⟨x.1, hE x.2⟩
  · refine MonoidHom.ext fun x ↦ ?_
    exact relativeHNNToFreeByCyclic_conj_inl_pow ψ Zsharp Xsharp C hX hC i x

/-- When `relativeHNNToFreeByCyclic` is injective, the two-sided comparison map
`iteratedTripleCoprodLift` is injective if and only if its lift `iteratedTripleToRelativeHNN`
into `RelativeHNN` is injective. -/
theorem iteratedTripleCoprodLift_injective_iff_toRelativeHNN_injective {ψ : F ≃* F}
    {Zsharp Xsharp D Esharp C : Subgroup F}
    (hX : Xsharp ⊔ Xsharp.map ψ.toMonoidHom ≤ Zsharp)
    (hD : D ≤ Zsharp) (hE : Esharp ≤ Zsharp) (hC : C ≤ Zsharp) (n : ℕ)
    (hInj : Function.Injective (relativeHNNToFreeByCyclic ψ Zsharp Xsharp hX)) :
    Function.Injective (iteratedTripleCoprodLift ψ D Esharp C n) ↔
      Function.Injective
        (iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC n) := by
  have hcomp := congrArg DFunLike.coe
    (relativeHNNToFreeByCyclic_comp_iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C
      hX hD hE hC n)
  rw [MonoidHom.coe_comp, MonoidHom.coe_comp] at hcomp
  have hinlComp : Function.Injective
      ((SemidirectProduct.inl : F →* FreeByCyclic F ψ) ∘
        (iteratedTripleCoprodLift ψ D Esharp C n)) ↔
      Function.Injective (iteratedTripleCoprodLift ψ D Esharp C n) :=
    SemidirectProduct.inl_injective.of_comp_iff _
  have hrelComp : Function.Injective
      ((relativeHNNToFreeByCyclic ψ Zsharp Xsharp hX) ∘
        (iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC n)) ↔
      Function.Injective (iteratedTripleToRelativeHNN ψ Zsharp Xsharp D Esharp C hX hD hE hC n) :=
    hInj.of_comp_iff _
  rw [← hinlComp, ← hcomp, hrelComp]

end TwoSidedIteratedFreeProducts

section ConcreteTwoSidedIteratedWitnesses

/-- Concrete proper backward complement subgroup $D = \psi^{-1}(E^\sharp) = \langle e_{-2} \rangle
\le \mathbf{F}(\mathbb{Z})$ under `freeGroupShiftTwo`. -/
def shiftBackwardComplement : Subgroup (FreeGroup ℤ) :=
  shiftCoreSubgroup.map freeGroupShiftTwo.symm.toMonoidHom

/-- Simplification normal form of `shiftBackwardComplement` as
`Subgroup.zpowers (FreeGroup.of (-2))`. -/
@[simp, grind =]
theorem shiftBackwardComplement_eq :
    shiftBackwardComplement = Subgroup.zpowers (FreeGroup.of (-2)) := by
  rw [shiftBackwardComplement, shiftCoreSubgroup_eq, MonoidHom.map_zpowers]
  simp

/-- `shiftBackwardComplement` is strictly larger than $\bot$. -/
theorem bot_lt_shiftBackwardComplement : ⊥ < shiftBackwardComplement := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hmem : FreeGroup.of (-2 : ℤ) ∈ (⊥ : Subgroup (FreeGroup ℤ)) := by
    rw [← hbot, shiftBackwardComplement_eq]
    exact Subgroup.mem_zpowers _
  rw [Subgroup.mem_bot] at hmem
  have hcoord := congrArg (Multiplicative.toAdd ∘ freeGroupCoordHom (-2)) hmem
  simp at hcoord

/-- `shiftBackwardComplement` is a proper subgroup of `shiftTopSubgroup`. -/
theorem shiftBackwardComplement_lt_shiftTopSubgroup :
    shiftBackwardComplement < shiftTopSubgroup := by
  have hle : shiftBackwardComplement ≤ shiftLeftSubgroup := by
    rw [shiftBackwardComplement, isPsiBiInvariantSubgroupTriple_shift.left_eq]
    exact le_sup_right
  exact lt_of_le_of_lt hle shiftLeftSubgroup_lt_shiftTopSubgroup

/-- Action of inverse iterate of `freeGroupShiftTwo` on free group generator $e_k$. -/
theorem freeGroupShiftTwo_symm_pow_of (i : ℕ) (k : ℤ) :
    (freeGroupShiftTwo.symm ^ i) (FreeGroup.of k) = FreeGroup.of (k - 2 * (i : ℤ)) := by
  have hpow := freeGroupShiftTwo_zpow_of (-(i : ℤ)) k
  rw [zpow_neg, zpow_natCast] at hpow
  have hinv : (freeGroupShiftTwo ^ i)⁻¹ = freeGroupShiftTwo.symm ^ i := (inv_pow _ _).symm
  rw [hinv] at hpow
  simpa [sub_eq_add_neg, mul_neg] using hpow

/-- The generator $e_0$ belongs to the middle factor of the two-sided product. -/
theorem mem_iteratedTripleFactor_zero {n : ℕ} :
    FreeGroup.of (0 : ℤ) ∈
      iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
        shiftForwardComplement n (Sum.inr (Sum.inl ())) := by
  rw [iteratedTripleFactor_middle, shiftCoreSubgroup_eq]
  exact Subgroup.mem_zpowers _

/-- The generator $e_k$ belongs to the $i$-th backward iterate factor when $-k = 2 + 2i$. -/
theorem mem_iteratedTripleFactor_backward {n : ℕ} {k : ℤ} {i : Fin (n + 1)}
    (hk : -k = 2 + 2 * (i : ℤ)) :
    FreeGroup.of k ∈
      iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
        shiftForwardComplement n (Sum.inl i) := by
  rw [iteratedTripleFactor_inl, shiftBackwardComplement_eq]
  refine ⟨FreeGroup.of (-2), Subgroup.mem_zpowers _, ?_⟩
  rw [MulEquiv.coe_toMonoidHom, freeGroupShiftTwo_symm_pow_of]
  congr 1
  omega

/-- The generator $e_k$ belongs to the $i$-th forward iterate factor when $k = 2 + 2i$. -/
theorem mem_iteratedTripleFactor_forward {n : ℕ} {k : ℤ} {i : Fin (n + 1)}
    (hk : k = 2 + 2 * (i : ℤ)) :
    FreeGroup.of k ∈
      iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
        shiftForwardComplement n (Sum.inr (Sum.inr i)) := by
  rw [iteratedTripleFactor_inr]
  refine ⟨FreeGroup.of 2, ?_, ?_⟩
  · rw [shiftForwardComplement_eq]
    exact Subgroup.mem_zpowers _
  · rw [MulEquiv.coe_toMonoidHom, freeGroupShiftTwo_pow_of, hk]

/-- Generator assignment for the retraction from `FreeGroup ℤ` onto the $n$-th two-sided iterated
free product. -/
def shiftTripleGenMap (n : ℕ) (k : ℤ) :
    Monoid.CoprodI
      (fun idx ↦
        ↥(iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
          shiftForwardComplement n idx)) :=
  if k = 0 then
    Monoid.CoprodI.of (i := Sum.inr (Sum.inl ()))
      ⟨FreeGroup.of 0, mem_iteratedTripleFactor_zero⟩
  else if hneg : (-k) % 2 = 0 ∧ 2 ≤ -k ∧ ((-k) / 2 - 1).toNat < n + 1 then
    Monoid.CoprodI.of (i := Sum.inl ⟨((-k) / 2 - 1).toNat, hneg.2.2⟩)
      ⟨FreeGroup.of k,
        mem_iteratedTripleFactor_backward (i := ⟨((-k) / 2 - 1).toNat, hneg.2.2⟩)
          (by dsimp only; omega)⟩
  else if hpos : k % 2 = 0 ∧ 2 ≤ k ∧ (k / 2 - 1).toNat < n + 1 then
    Monoid.CoprodI.of (i := Sum.inr (Sum.inr ⟨(k / 2 - 1).toNat, hpos.2.2⟩))
      ⟨FreeGroup.of k,
        mem_iteratedTripleFactor_forward (i := ⟨(k / 2 - 1).toNat, hpos.2.2⟩)
          (by dsimp only; omega)⟩
  else 1

/-- Retraction homomorphism from `FreeGroup ℤ` onto the $n$-th two-sided iterated free product for
`freeGroupShiftTwo`. -/
def shiftTripleCoprodRetract (n : ℕ) :
    FreeGroup ℤ →*
      Monoid.CoprodI
        (fun idx ↦
          ↥(iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
            shiftForwardComplement n idx)) :=
  FreeGroup.lift (shiftTripleGenMap n)

/-- Value of `shiftTripleCoprodRetract` on free group generators. -/
@[grind =]
theorem shiftTripleCoprodRetract_of (n : ℕ) (k : ℤ) :
    shiftTripleCoprodRetract n (FreeGroup.of k) = shiftTripleGenMap n k := by
  rw [shiftTripleCoprodRetract, FreeGroup.lift_apply_of]

private lemma shiftTripleCoprodI_of_eq (n : ℕ)
    {i₁ i₂ : Fin (n + 1) ⊕ Unit ⊕ Fin (n + 1)} (hidx : i₁ = i₂)
    {x₁ : iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
      shiftForwardComplement n i₁}
    {x₂ : iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
      shiftForwardComplement n i₂}
    (hval : x₁.1 = x₂.1) :
    Monoid.CoprodI.of
      (M := fun j ↦ ↥(iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement
        shiftCoreSubgroup shiftForwardComplement n j))
      (i := i₁) x₁ =
    Monoid.CoprodI.of
      (M := fun j ↦ ↥(iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement
        shiftCoreSubgroup shiftForwardComplement n j))
      (i := i₂) x₂ := by
  subst hidx
  exact congrArg
    (Monoid.CoprodI.of
      (M := fun j ↦ ↥(iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement
        shiftCoreSubgroup shiftForwardComplement n j))
      (i := i₁))
    (Subtype.ext hval)

/-- Evaluating `shiftTripleCoprodRetract` on the core generator $e_0$ returns the middle factor
generator in `Monoid.CoprodI`. -/
theorem shiftTripleCoprodRetract_of_zero (n : ℕ) :
    shiftTripleCoprodRetract n (FreeGroup.of 0) =
      Monoid.CoprodI.of (i := Sum.inr (Sum.inl ()))
        ⟨FreeGroup.of 0, mem_iteratedTripleFactor_zero⟩ := by
  rw [shiftTripleCoprodRetract_of, shiftTripleGenMap]
  rfl

/-- Evaluating `shiftTripleCoprodRetract` on the $i$-th backward generator $e_{-2 - 2i}$ returns
the corresponding left factor generator in `Monoid.CoprodI`. -/
theorem shiftTripleCoprodRetract_of_backward (n : ℕ) (i : Fin (n + 1)) :
    shiftTripleCoprodRetract n (FreeGroup.of (-2 - 2 * (i : ℤ))) =
      Monoid.CoprodI.of (i := Sum.inl i)
        ⟨FreeGroup.of (-2 - 2 * (i : ℤ)),
          mem_iteratedTripleFactor_backward (by omega)⟩ := by
  have hk0 : (-2 - 2 * (i : ℤ)) ≠ 0 := by omega
  have hkneg : (-(-2 - 2 * (i : ℤ))) % 2 = 0 ∧ 2 ≤ -(-2 - 2 * (i : ℤ)) ∧
      ((-(-2 - 2 * (i : ℤ))) / 2 - 1).toNat < n + 1 := by
    refine ⟨by omega, by omega, ?_⟩
    have hidx : ((-(-2 - 2 * (i : ℤ))) / 2 - 1).toNat = (i : ℕ) := by omega
    rw [hidx]
    exact i.2
  rw [shiftTripleCoprodRetract_of, shiftTripleGenMap]
  simp only [hk0, hkneg, ↓reduceIte]
  refine shiftTripleCoprodI_of_eq n ?_ rfl
  congr 1
  ext
  dsimp only
  omega

/-- Evaluating `shiftTripleCoprodRetract` on the $i$-th forward generator $e_{2 + 2i}$ returns the
corresponding right factor generator in `Monoid.CoprodI`. -/
theorem shiftTripleCoprodRetract_of_forward (n : ℕ) (i : Fin (n + 1)) :
    shiftTripleCoprodRetract n (FreeGroup.of (2 + 2 * (i : ℤ))) =
      Monoid.CoprodI.of (i := Sum.inr (Sum.inr i))
        ⟨FreeGroup.of (2 + 2 * (i : ℤ)), mem_iteratedTripleFactor_forward rfl⟩ := by
  have hk0 : (2 + 2 * (i : ℤ)) ≠ 0 := by omega
  have hkneg : ¬ ((-(2 + 2 * (i : ℤ))) % 2 = 0 ∧ 2 ≤ -(2 + 2 * (i : ℤ)) ∧
      ((-(2 + 2 * (i : ℤ))) / 2 - 1).toNat < n + 1) := by omega
  have hkpos : (2 + 2 * (i : ℤ)) % 2 = 0 ∧ 2 ≤ 2 + 2 * (i : ℤ) ∧
      ((2 + 2 * (i : ℤ)) / 2 - 1).toNat < n + 1 := by
    refine ⟨by omega, by omega, ?_⟩
    have hidx : ((2 + 2 * (i : ℤ)) / 2 - 1).toNat = (i : ℕ) := by omega
    rw [hidx]
    exact i.2
  rw [shiftTripleCoprodRetract_of, shiftTripleGenMap]
  simp only [hk0, hkneg, hkpos, ↓reduceIte, ↓reduceDIte]
  refine shiftTripleCoprodI_of_eq n ?_ rfl
  congr 2
  ext
  dsimp only
  omega

/-- `shiftTripleCoprodRetract` sends every free generator $e_k$ outside the stage-$n$ even window
$\{2j \mid -(n + 1) \le j \le n + 1\}$ to $1$. -/
theorem shiftTripleCoprodRetract_of_other (n : ℕ) {k : ℤ} (hk0 : k ≠ 0)
    (hnotNeg : ¬ ((-k) % 2 = 0 ∧ 2 ≤ -k ∧ ((-k) / 2 - 1).toNat < n + 1))
    (hnotPos : ¬ (k % 2 = 0 ∧ 2 ≤ k ∧ (k / 2 - 1).toNat < n + 1)) :
    shiftTripleCoprodRetract n (FreeGroup.of k) = 1 := by
  rw [shiftTripleCoprodRetract_of, shiftTripleGenMap]
  simp only [hk0, hnotNeg, hnotPos, ↓reduceIte, ↓reduceDIte]

private lemma shiftTripleCoprodRetract_comp_subtype_eq (n : ℕ)
    (idx : Fin (n + 1) ⊕ Unit ⊕ Fin (n + 1)) (g : FreeGroup ℤ)
    (hsub : iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
      shiftForwardComplement n idx = Subgroup.zpowers g)
    (hg : g ∈ iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
      shiftForwardComplement n idx)
    (himg : shiftTripleCoprodRetract n g =
      Monoid.CoprodI.of
        (M := fun j ↦ ↥(iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement
          shiftCoreSubgroup shiftForwardComplement n j))
        (i := idx) ⟨g, hg⟩) :
    (shiftTripleCoprodRetract n).comp
      (iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
        shiftForwardComplement n idx).subtype =
      Monoid.CoprodI.of
        (M := fun j ↦ ↥(iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement
          shiftCoreSubgroup shiftForwardComplement n j))
        (i := idx) := by
  let M := iteratedTripleFactor freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
    shiftForwardComplement n
  have hle : M idx ≤
      (((shiftTripleCoprodRetract n).comp (M idx).subtype).eqLocus
        (Monoid.CoprodI.of (M := fun j ↦ ↥(M j)) (i := idx))).map (M idx).subtype :=
    le_of_eq_of_le hsub (Subgroup.zpowers_le.mpr ⟨⟨g, hg⟩, himg, rfl⟩)
  ext x
  rcases hle x.2 with ⟨x', hx', hxeq⟩
  exact Subtype.ext hxeq ▸ hx'

/-- `shiftTripleCoprodRetract` is a left inverse to `iteratedTripleCoprodLift` for every stage
$n$. -/
theorem shiftTripleCoprodRetract_comp_lift (n : ℕ) :
    (shiftTripleCoprodRetract n).comp
      (iteratedTripleCoprodLift freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
        shiftForwardComplement n) =
      MonoidHom.id _ := by
  refine Monoid.CoprodI.ext_hom _ _ fun idx ↦ ?_
  rcases idx with i | ⟨⟨⟩⟩ | i
  · refine shiftTripleCoprodRetract_comp_subtype_eq n (Sum.inl i)
      (FreeGroup.of (-2 - 2 * (i : ℤ))) ?_ (mem_iteratedTripleFactor_backward (by omega))
      (shiftTripleCoprodRetract_of_backward n i)
    rw [iteratedTripleFactor_inl, shiftBackwardComplement_eq, MonoidHom.map_zpowers,
      MulEquiv.coe_toMonoidHom, freeGroupShiftTwo_symm_pow_of]
  · refine shiftTripleCoprodRetract_comp_subtype_eq n (Sum.inr (Sum.inl ())) (FreeGroup.of 0)
      (by rw [iteratedTripleFactor_middle, shiftCoreSubgroup_eq])
      mem_iteratedTripleFactor_zero (shiftTripleCoprodRetract_of_zero n)
  · refine shiftTripleCoprodRetract_comp_subtype_eq n (Sum.inr (Sum.inr i))
      (FreeGroup.of (2 + 2 * (i : ℤ))) ?_ (mem_iteratedTripleFactor_forward rfl)
      (shiftTripleCoprodRetract_of_forward n i)
    rw [iteratedTripleFactor_inr, shiftForwardComplement_eq, MonoidHom.map_zpowers,
      MulEquiv.coe_toMonoidHom, freeGroupShiftTwo_pow_of]

/-- Positive concrete proper-subgroup witness: `iteratedTripleCoprodLift` is injective at every
stage $n \in \mathbb{N}$ for (`freeGroupShiftTwo`, `shiftBackwardComplement`, `shiftCoreSubgroup`,
`shiftForwardComplement`). -/
theorem iteratedTripleCoprodLift_shift_injective (n : ℕ) :
    Function.Injective
      (iteratedTripleCoprodLift freeGroupShiftTwo shiftBackwardComplement shiftCoreSubgroup
        shiftForwardComplement n) :=
  Function.LeftInverse.injective fun w ↦
    DFunLike.congr_fun (shiftTripleCoprodRetract_comp_lift n) w

/-- Positive concrete proper-subgroup witness: `iteratedTripleToRelativeHNN` is injective at every
stage $n \in \mathbb{N}$ into `ShiftRelativeHNN`. -/
theorem iteratedTripleToRelativeHNN_shift_injective (n : ℕ) :
    Function.Injective
      (iteratedTripleToRelativeHNN freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        shiftBackwardComplement shiftCoreSubgroup shiftForwardComplement
        isPsiInvariantSubgroupPair_shift.symm.le shiftBackwardComplement_lt_shiftTopSubgroup.le
        shiftCoreSubgroup_le_shiftTopSubgroup shiftForwardComplement_lt_shiftTopSubgroup.le n) :=
  (iteratedTripleCoprodLift_injective_iff_toRelativeHNN_injective
    isPsiInvariantSubgroupPair_shift.symm.le shiftBackwardComplement_lt_shiftTopSubgroup.le
    shiftCoreSubgroup_le_shiftTopSubgroup shiftForwardComplement_lt_shiftTopSubgroup.le
    n relativeHNNToFreeByCyclic_shift_injective).mp (iteratedTripleCoprodLift_shift_injective n)

/-- Non-tautology witness on proper nontrivial subgroups: `iteratedTripleCoprodLift` is not
injective when $D = E^\sharp = C = \langle e_0 \rangle$. -/
theorem not_injective_iteratedTripleCoprodLift_overlap (n : ℕ) :
    ¬ Function.Injective
      (iteratedTripleCoprodLift freeGroupShiftTwo shiftCoreSubgroup shiftCoreSubgroup
        shiftCoreSubgroup n) := by
  -- Step 1: reduce to stage `n = 0` via downward propagation of injectivity.
  intro hn
  have hzero := iteratedTripleCoprodLift_injective_of_le (Nat.zero_le n) hn
  -- Step 2: place `FreeGroup.of 0` in both the middle factor and the `0`-th right factor.
  have hmemMiddle : FreeGroup.of (0 : ℤ) ∈
      iteratedTripleFactor freeGroupShiftTwo shiftCoreSubgroup shiftCoreSubgroup
        shiftCoreSubgroup 0 (Sum.inr (Sum.inl ())) := by
    rw [iteratedTripleFactor_middle, shiftCoreSubgroup_eq]
    exact Subgroup.mem_zpowers _
  have hmemRight : FreeGroup.of (0 : ℤ) ∈
      iteratedTripleFactor freeGroupShiftTwo shiftCoreSubgroup shiftCoreSubgroup
        shiftCoreSubgroup 0 (Sum.inr (Sum.inr (0 : Fin 1))) := by
    rw [iteratedTripleFactor_inr, shiftCoreSubgroup_eq]
    exact ⟨FreeGroup.of 0, Subgroup.mem_zpowers _, by simp⟩
  let M := iteratedTripleFactor freeGroupShiftTwo shiftCoreSubgroup shiftCoreSubgroup
    shiftCoreSubgroup 0
  let uMiddle := Monoid.CoprodI.of (M := fun idx ↦ ↥(M idx))
    (i := Sum.inr (Sum.inl ())) ⟨FreeGroup.of 0, hmemMiddle⟩
  let uRight := Monoid.CoprodI.of (M := fun idx ↦ ↥(M idx))
    (i := Sum.inr (Sum.inr (0 : Fin 1))) ⟨FreeGroup.of 0, hmemRight⟩
  have heq : uMiddle = uRight :=
    hzero (by rw [iteratedTripleCoprodLift_of, iteratedTripleCoprodLift_of])
  -- Step 3: separate `uMiddle` and `uRight` via the `0`-coordinate projection on the middle factor.
  let sepFactor : (idx : Fin 1 ⊕ Unit ⊕ Fin 1) → (M idx) →* Multiplicative ℤ
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl ()) => (freeGroupCoordHom 0).comp (M (Sum.inr (Sum.inl ()))).subtype
    | Sum.inr (Sum.inr _) => 1
  let sep : Monoid.CoprodI (fun idx ↦ ↥(M idx)) →* Multiplicative ℤ :=
    Monoid.CoprodI.lift sepFactor
  have hadd := congrArg (Multiplicative.toAdd ∘ sep) heq
  have hmidVal : (Multiplicative.toAdd ∘ sep) uMiddle = 1 := by
    simp only [Function.comp_apply, sep, uMiddle, Monoid.CoprodI.lift_of, sepFactor,
      MonoidHom.comp_apply, Subgroup.coe_subtype, freeGroupCoordHom_of, ↓reduceIte, toAdd_ofAdd]
  have hrightVal : (Multiplicative.toAdd ∘ sep) uRight = 0 := by
    simp only [Function.comp_apply, sep, uRight, Monoid.CoprodI.lift_of, sepFactor,
      MonoidHom.one_apply, toAdd_one]
  rw [hmidVal, hrightVal] at hadd
  exact one_ne_zero hadd

end ConcreteTwoSidedIteratedWitnesses

end PaperLib.GroupTheory.SemidirectProduct
