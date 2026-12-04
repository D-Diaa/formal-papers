module

public import PaperLib.SetTheory.Descriptive.EffectiveDescriptive.Coanalytic
public import PaperLib.Computability.InfiniteTime.PartialFunction

import PaperLib.Computability.InfiniteTime.Primrec
import PaperLib.Computability.InfiniteTime.TreeWellFounded
import TauCeti.Computability.RE

/-!
# Hamkins–Lewis $\Pi^1_1 \subseteq sD$ Inclusion for Infinite-Time Turing Machines

This module establishes unconditionally Hamkins–Lewis's inclusion $\Pi^1_1 \subseteq sD$ on
$\mathbb{N}$ and $\mathbb{N} \times \mathbb{N}$: every lightface coanalytic subset of $\mathbb{N}$
(respectively $\mathbb{N} \times \mathbb{N}$) is $3$-tape ITTM-semi-decidable
(`IsITTMSemiDecidableNat`, respectively `IsITTMSemiDecidableRel`).

The proof bridges three verified components:
1. Kleene's tree representation
   (`PaperLib.Descriptive.isLightfacePi11_iff_exists_computable_tree` in
   `PaperLib.SetTheory.Descriptive.EffectiveDescriptive.Coanalytic`), representing any lightface
   $\Pi^1_1$ set $A \subseteq \mathbb{N}$ as the well-foundedness locus
   $\{x : \mathbb{N} \mid \mathrm{IsWellFounded}(T(x))\}$ of a uniformly computable family of
   descriptive trees $T : \mathbb{N} \to \mathrm{Descriptive.tree}\;\mathbb{N}$.
2. The classical register-program compiler (`exists_regProg_two_of_computable₂` and
   `exists_regProg_of_primrec` in `PaperLib.Computability.InfiniteTime.Primrec`), compiling
   node membership, nonemptiness, and parent-code arithmetic under `Encodable.encode` and the
   exact partial inverse `Encodable.decode₂` on `List ℕ` into structured register programs lifted
   via `RegProg.lift` (`Fin.castLE`) to a common register frame `K + 2`.
3. The transfinite leaf-pruning machine (`isITTMSemiDecidableNat_of_regProg_tree_isWellFounded` in
   `PaperLib.Computability.InfiniteTime.TreeWellFounded`), which halts on `unaryTape x` iff
   `T x` is well-founded.

## Main declarations

- `isITTMSemiDecidableNat_of_computable_tree_isWellFounded`: for any uniformly computable family of
  descriptive trees `T : ℕ → Descriptive.tree ℕ`, `{x : ℕ | Descriptive.Tree.IsWellFounded (T x)}`
  is ITTM-semi-decidable.
- `isITTMSemiDecidableNat_of_isLightfacePi11`: unconditional Hamkins–Lewis inclusion
  $\Pi^1_1 \subseteq sD$ on $\mathbb{N}$.
- `isITTMSemiDecidableRel_of_isLightfacePi11`: unconditional Hamkins–Lewis inclusion
  $\Pi^1_1 \subseteq sD$ on $\mathbb{N} \times \mathbb{N}$ via Cantor unpairing.
- `setOf_isLightfacePi11_subset_setOf_isITTMSemiDecidableNat` and
  `setOf_isLightfacePi11_subset_setOf_isITTMSemiDecidableRel`: pointclass subset formulations of
  $\Pi^1_1 \subseteq sD$.
- `isITTMSemiDecidableNat_of_isLightfaceDelta11`, `isITTMSemiDecidableRel_of_isLightfaceDelta11`,
  `isITTMSemiDecidableNat_compl_empty_jump`, and `exists_isITTMSemiDecidableNat_not_rePred`:
  $\Delta^1_1$ corollaries and non-vacuity separation witnesses beyond `REPred`.
-/

@[expose] public section

section TreeCodingHelpers

private def isNonEmptyCode (u : ℕ) : ℕ :=
  Option.casesOn (motive := fun _ ↦ ℕ) (Encodable.decode₂ (List ℕ) u) 0
    (fun s ↦ List.casesOn (motive := fun _ ↦ ℕ) s 0 (fun _ _ ↦ 1))

private lemma primrec_isNonEmptyCode : Primrec isNonEmptyCode := by
  refine Primrec.option_casesOn Primrec.decode₂ (Primrec.const 0) ?_
  exact Primrec.list_casesOn Primrec.snd (Primrec.const 0) (Primrec.const 1).to₂

private def parentCode (u : ℕ) : ℕ :=
  Option.casesOn (motive := fun _ ↦ ℕ) (Encodable.decode₂ (List ℕ) u) 0
    (fun s ↦ Encodable.encode s.reverse.tail.reverse)

private lemma primrec_parentCode : Primrec parentCode := by
  refine Primrec.option_casesOn Primrec.decode₂ (Primrec.const 0) ?_
  exact Primrec.encode.comp
    (Primrec.list_reverse.comp (Primrec.list_tail.comp (Primrec.list_reverse.comp Primrec.snd)))

private lemma computable₂_inTreeCode {T : ℕ → Descriptive.tree ℕ}
    (hT : ComputablePred (fun p : ℕ × List ℕ ↦ p.2 ∈ T p.1)) :
    ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧
      ∀ x u : ℕ, f x u ≠ 0 ↔ ∃ s ∈ T x, Encodable.encode s = u := by
  obtain ⟨decT, hdecT, hEq⟩ := ComputablePred.computable_iff.mp hT
  let f : ℕ → ℕ → ℕ := fun x u ↦
    Option.casesOn (motive := fun _ ↦ ℕ) (Encodable.decode₂ (List ℕ) u) 0
      (fun s ↦ cond (decT (x, s)) 1 0)
  have hf : Computable₂ f := by
    refine Computable.option_casesOn (Primrec.decode₂.to_comp.comp Computable.snd)
      (Computable.const 0) ?_
    exact (Computable.cond
      (hdecT.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.const 1) (Computable.const 0)).to₂
  refine ⟨f, hf, fun x u ↦ ?_⟩
  dsimp only [f]
  cases hu : Encodable.decode₂ (List ℕ) u with
  | none =>
    simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro s _ hsu
    have hdec := Encodable.decode₂_encode s
    rw [hsu, hu] at hdec
    cases hdec
  | some s =>
    have hEq' : (s ∈ T x) ↔ decT (x, s) = true := Iff.of_eq (congrFun hEq (x, s))
    have hs_enc : Encodable.encode s = u := Encodable.decode₂_eq_some.mp hu
    constructor
    · intro hne
      have htrue : decT (x, s) = true := by
        cases hb : decT (x, s)
        · simp [hb] at hne
        · rfl
      exact ⟨s, hEq'.mpr htrue, hs_enc⟩
    · rintro ⟨s', hs', hs'_enc⟩
      have hss' : s' = s := Encodable.encode_injective (hs'_enc.trans hs_enc.symm)
      subst hss'
      have htrue : decT (x, s') = true := hEq'.mp hs'
      simp [htrue]

private lemma regProg_lift_castLE_initRegs {K M : ℕ} (hKM : K ≤ M)
    {p : RegProg K} {regs' : Fin K → ℕ} {x : ℕ}
    (hev : p.Eval (initRegs K x) regs') :
    ∃ regsM : Fin M → ℕ,
      (p.lift (Fin.castLE hKM)).Eval (fun r : Fin M ↦ if r.val = 0 then x else 0) regsM ∧
      ∀ r : Fin K, regsM (Fin.castLE hKM r) = regs' r := by
  have hagree : ∀ r : Fin K,
      (fun t : Fin M ↦ if t.val = 0 then x else 0) (Fin.castLE hKM r) = initRegs K x r :=
    fun _ ↦ rfl
  obtain ⟨regsM, hevM, hregsM, _⟩ :=
    hev.lift_of_injective (Fin.castLE_injective hKM)
      (fun t : Fin M ↦ if t.val = 0 then x else 0) hagree
  exact ⟨regsM, hevM, hregsM⟩

private lemma regProg_lift_castLE_initRegs2 {K M : ℕ} (hKM : K ≤ M)
    {p : RegProg K} {regs' : Fin K → ℕ} {x u : ℕ}
    (hev : p.Eval (initRegs2 K x u) regs') :
    ∃ regsM : Fin M → ℕ,
      (p.lift (Fin.castLE hKM)).Eval
        (fun r : Fin M ↦ if r.val = 0 then x else if r.val = 1 then u else 0) regsM ∧
      ∀ r : Fin K, regsM (Fin.castLE hKM r) = regs' r := by
  have hagree : ∀ r : Fin K,
      (fun t : Fin M ↦ if t.val = 0 then x else if t.val = 1 then u else 0)
        (Fin.castLE hKM r) = initRegs2 K x u r :=
    fun _ ↦ rfl
  obtain ⟨regsM, hevM, hregsM, _⟩ :=
    hev.lift_of_injective (Fin.castLE_injective hKM)
      (fun t : Fin M ↦ if t.val = 0 then x else if t.val = 1 then u else 0) hagree
  exact ⟨regsM, hevM, hregsM⟩

end TreeCodingHelpers

section CoanalyticSemiDecidable

/-- **Computable-Tree Well-Foundedness Semi-Decidability**: for any uniformly computable family
of descriptive trees `T : ℕ → Descriptive.tree ℕ`, the set
`{x : ℕ | Descriptive.Tree.IsWellFounded (T x)}` is $3$-tape ITTM-semi-decidable. -/
theorem isITTMSemiDecidableNat_of_computable_tree_isWellFounded
    {T : ℕ → Descriptive.tree ℕ}
    (hT : ComputablePred (fun p : ℕ × List ℕ ↦ p.2 ∈ T p.1)) :
    IsITTMSemiDecidableNat {x : ℕ | Descriptive.Tree.IsWellFounded (T x)} := by
  obtain ⟨fIn, hfIn, hInIff⟩ := computable₂_inTreeCode hT
  obtain ⟨K₁, pIn, outIn, hpIn⟩ := exists_regProg_two_of_computable₂ hfIn
  obtain ⟨K₂, _, pNE, outNE, hpNE⟩ := exists_regProg_of_primrec primrec_isNonEmptyCode
  obtain ⟨K₃, _, pPar, outPar, hpPar⟩ := exists_regProg_of_primrec primrec_parentCode
  let K : ℕ := max K₁ (max K₂ K₃)
  have hK1 : K₁ + 2 ≤ K + 2 := by omega
  have hK2 : K₂ ≤ K + 2 := by omega
  have hK3 : K₃ ≤ K + 2 := by omega
  refine isITTMSemiDecidableNat_of_regProg_tree_isWellFounded
    (K := K) (rootCode := Encodable.encode ([] : List ℕ))
    (pInTree := pIn.lift (Fin.castLE hK1))
    (pIsNonEmpty := pNE.lift (Fin.castLE hK2))
    (pParent := pPar.lift (Fin.castLE hK3))
    (outInTree := Fin.castLE hK1 outIn)
    (outNonEmpty := Fin.castLE hK2 outNE)
    (outParent := Fin.castLE hK3 outPar)
    (code := Encodable.encode (α := List ℕ))
    Encodable.encode_injective rfl ?_ ?_ ?_
  · intro x u
    obtain ⟨regs', hev, hout⟩ := hpIn x u
    obtain ⟨regsM, hevM, hagree⟩ := regProg_lift_castLE_initRegs2 hK1 hev
    exact ⟨regsM, hevM, by rw [hagree outIn, hout]; exact hInIff x u⟩
  · intro u
    obtain ⟨regs', hev, hout⟩ := hpNE u
    obtain ⟨regsM, hevM, hagree⟩ := regProg_lift_castLE_initRegs hK2 hev
    refine ⟨regsM, hevM, ?_⟩
    rw [hagree outNE, hout]
    dsimp only [isNonEmptyCode]
    cases hu : Encodable.decode₂ (List ℕ) u with
    | none =>
      simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
      intro s _ hsu
      have hdec := Encodable.decode₂_encode s
      rw [hsu, hu] at hdec
      cases hdec
    | some s =>
      have hs_enc : Encodable.encode s = u := Encodable.decode₂_eq_some.mp hu
      cases s with
      | nil =>
        simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
        intro s' hs' hs'_enc
        exact hs' (Encodable.encode_injective (hs'_enc.trans hs_enc.symm))
      | cons a tl =>
        simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
        exact ⟨a :: tl, List.cons_ne_nil a tl, hs_enc⟩
  · intro u
    obtain ⟨regs', hev, hout⟩ := hpPar u
    obtain ⟨regsM, hevM, hagree⟩ := regProg_lift_castLE_initRegs hK3 hev
    refine ⟨regsM, hevM, fun s a hsa ↦ ?_⟩
    rw [hagree outPar, hout]
    have hu : Encodable.decode₂ (List ℕ) u = some (s ++ [a]) := by
      rw [← hsa, Encodable.decode₂_encode]
    simp [parentCode, hu]

/-- **Hamkins–Lewis $\Pi^1_1 \subseteq sD$ Inclusion on $\mathbb{N}$**: every lightface coanalytic
subset `A : Set ℕ` (`PaperLib.Descriptive.IsLightfacePi11 A`) is $3$-tape ITTM-semi-decidable
(`IsITTMSemiDecidableNat A`). -/
theorem isITTMSemiDecidableNat_of_isLightfacePi11 {A : Set ℕ}
    (hA : PaperLib.Descriptive.IsLightfacePi11 A) : IsITTMSemiDecidableNat A := by
  obtain ⟨T, hT_comp, hT_wf⟩ :=
    PaperLib.Descriptive.isLightfacePi11_iff_exists_computable_tree.mp hA
  have hEq : A = {x : ℕ | Descriptive.Tree.IsWellFounded (T x)} := Set.ext hT_wf
  rw [hEq]
  exact isITTMSemiDecidableNat_of_computable_tree_isWellFounded hT_comp

/-- **Hamkins–Lewis $\Pi^1_1 \subseteq sD$ Inclusion on $\mathbb{N} \times \mathbb{N}$**: every
lightface coanalytic binary relation `R : Set (ℕ × ℕ)`
(`PaperLib.Descriptive.IsLightfacePi11 R`) is $3$-tape ITTM-semi-decidable
(`IsITTMSemiDecidableRel R`). -/
theorem isITTMSemiDecidableRel_of_isLightfacePi11 {R : Set (ℕ × ℕ)}
    (hR : PaperLib.Descriptive.IsLightfacePi11 R) : IsITTMSemiDecidableRel R := by
  rw [isITTMSemiDecidableRel_iff]
  exact isITTMSemiDecidableNat_of_isLightfacePi11 (hR.preimage_of_computable Computable.unpair)

/-- Pointclass subset formulation of Hamkins–Lewis's inclusion $\Pi^1_1 \subseteq sD$ on
$\mathbb{N}$. -/
theorem setOf_isLightfacePi11_subset_setOf_isITTMSemiDecidableNat :
    {A : Set ℕ | PaperLib.Descriptive.IsLightfacePi11 A} ⊆
      {A : Set ℕ | IsITTMSemiDecidableNat A} :=
  fun _ hA ↦ isITTMSemiDecidableNat_of_isLightfacePi11 hA

/-- Pointclass subset formulation of Hamkins–Lewis's inclusion $\Pi^1_1 \subseteq sD$ on
$\mathbb{N} \times \mathbb{N}$. -/
theorem setOf_isLightfacePi11_subset_setOf_isITTMSemiDecidableRel :
    {R : Set (ℕ × ℕ) | PaperLib.Descriptive.IsLightfacePi11 R} ⊆
      {R : Set (ℕ × ℕ) | IsITTMSemiDecidableRel R} :=
  fun _ hR ↦ isITTMSemiDecidableRel_of_isLightfacePi11 hR

/-- Every lightface $\Delta^1_1$ (hyperarithmetical) subset of $\mathbb{N}$ is $3$-tape
ITTM-semi-decidable. -/
theorem isITTMSemiDecidableNat_of_isLightfaceDelta11 {A : Set ℕ}
    (hA : PaperLib.Descriptive.IsLightfaceDelta11 A) : IsITTMSemiDecidableNat A :=
  isITTMSemiDecidableNat_of_isLightfacePi11 hA.1

/-- Every lightface $\Delta^1_1$ (hyperarithmetical) binary relation on $\mathbb{N} \times
\mathbb{N}$ is $3$-tape ITTM-semi-decidable. -/
theorem isITTMSemiDecidableRel_of_isLightfaceDelta11 {R : Set (ℕ × ℕ)}
    (hR : PaperLib.Descriptive.IsLightfaceDelta11 R) : IsITTMSemiDecidableRel R :=
  isITTMSemiDecidableRel_of_isLightfacePi11 hR.1

/-- Non-vacuity witness: the complement `(∅ : Set ℕ).jumpᶜ` of the halting jump is lightface
$\Delta^1_1$ (hence $\Pi^1_1$) and therefore $3$-tape ITTM-semi-decidable. -/
theorem isITTMSemiDecidableNat_compl_empty_jump :
    IsITTMSemiDecidableNat (∅ : Set ℕ).jumpᶜ :=
  isITTMSemiDecidableNat_of_isLightfacePi11 PaperLib.Descriptive.isLightfacePi11_compl_empty_jump

/-- Strict separation of $3$-tape ITTM semi-decidability from classical computably enumerable
sets (`REPred`): there exists a subset of $\mathbb{N}$ that is ITTM-semi-decidable yet not
computably enumerable. -/
theorem exists_isITTMSemiDecidableNat_not_rePred :
    ∃ A : Set ℕ, IsITTMSemiDecidableNat A ∧ ¬ REPred (· ∈ A) := by
  obtain ⟨A, hA, hnotRE⟩ := PaperLib.Descriptive.exists_isLightfaceDelta11_and_not_rePred_nat
  exact ⟨A, isITTMSemiDecidableNat_of_isLightfaceDelta11 hA, hnotRE⟩

end CoanalyticSemiDecidable

end
