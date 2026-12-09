module

public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG

import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Plookup Universal Lookup Argument (Bivariate Core and Subgroup Polynomial IOP)

This module formalizes the core algebraic theory and multiplicative-subgroup Polynomial IOP of the
Plookup universal lookup argument (Gabizon–Williamson, IACR ePrint 2020/315):

1. **Bivariate Polynomial Equivalence (`plookup_polyIdentity_iff`)**: Over any field `F`, for any
   witness `f : Fin n → F` and lookup table `t : Fin (d + 2) → F` of length at least `2`, every
   entry of `f` lies in `Set.range t` iff there exists `s : Fin (n + d + 2) → F` with
   `plookupLHS f t = plookupRHS s` in `Polynomial (Polynomial F)`. The `|t| ≥ 2` guard is sharp
   (certified by the length-1 table counterexample `t = ![0]`, `f = ![5]`, `s = ![5, 5]`).
2. **Multiplicative-Subgroup Polynomial IOP & Schwartz–Zippel Soundness**: Over a finite field `F`
   with primitive `(d + 2)`-th root of unity `ω`, we define `plookupGrandProd`, the four subgroup
   identities on `H = {ω ^ k}`, completeness (`plookupIOP_complete`), unconditional grand-product
   soundness (`plookupIOP_evalEq_of_subgroupCheck`), bivariate Schwartz–Zippel
   (`bivariate_eval_eq_zero_prob_le`, `plookup_schwartzZippel_sound`), aggregation soundness
   (`plookup_aggCheck_sound`), and quotient-check soundness (`plookup_quotientCheck_sound`).

For the KZG-compiled verifier and asymptotic `t`-SDH reduction, see
`PaperLib.InformationTheory.Cryptography.LookupArgument.PlookupKZG`.

## References

- A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup tables*,
  IACR Cryptology ePrint Archive 2020/315 (2020), OpenAlex:W3013936684.
- J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial identities*,
  J. ACM 27(4), 701–717 (1980), doi:10.1145/322217.322225.
- R. Zippel, *Probabilistic algorithms for sparse polynomials*, EUROSAM 1979, LNCS 72,
  pp. 216–226 (1979), doi:10.1007/3-540-09519-5_73.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.LookupArgument

open Polynomial Finset Cslib Cslib.Probability
open PaperLib.InformationTheory.Cryptography.PolynomialCommitment
open scoped BigOperators ENNReal

/-! ## Layer 1: Core Plookup Bivariate Polynomial Equivalence -/

section BivariateCore

variable {F : Type*} [Field F]

/-- Linear pair factor `γ (1 + β) + a + β b` in `Polynomial (Polynomial F)`, where the outer
indeterminate `Polynomial.X` represents `γ` and the inner indeterminate represents `β`. -/
noncomputable def plookupPairPoly (a b : F) : Polynomial (Polynomial F) :=
  Polynomial.X * Polynomial.C (1 + Polynomial.X) +
    Polynomial.C (Polynomial.C a) +
    Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C b)

/-- The Plookup left-hand bivariate polynomial `F(β, γ)` for witness `f : Fin n → F` and lookup
table `t : Fin (d + 2) → F` (length `≥ 2`, guaranteeing `d + 1 ≥ 1` consecutive table pairs). -/
noncomputable def plookupLHS {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) :
    Polynomial (Polynomial F) :=
  (Polynomial.C (1 + Polynomial.X)) ^ n *
    (∏ i : Fin n, (Polynomial.X + Polynomial.C (Polynomial.C (f i)))) *
    (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ))

/-- The Plookup right-hand bivariate polynomial `G(β, γ)` for a candidate merged vector
`s : Fin (n + d + 2) → F` (`n + d + 1` consecutive pairs). -/
noncomputable def plookupRHS {n d : ℕ} (s : Fin (n + d + 2) → F) :
    Polynomial (Polynomial F) :=
  ∏ k : Fin (n + d + 1), plookupPairPoly (s k.castSucc) (s k.succ)

private theorem plookupPairPoly_diag (a : F) :
    Polynomial.C (1 + Polynomial.X) * (Polynomial.X + Polynomial.C (Polynomial.C a)) =
      plookupPairPoly a a := by
  unfold plookupPairPoly
  simp only [map_add, map_one]
  ring

private theorem plookupLHS_eq_prod_pairPoly {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) :
    plookupLHS f t =
      (∏ i : Fin n, plookupPairPoly (f i) (f i)) *
        (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ)) := by
  unfold plookupLHS
  congr 1
  have hpow : (Polynomial.C (1 + Polynomial.X) : Polynomial (Polynomial F)) ^ n =
      ∏ _i : Fin n, (Polynomial.C (1 + Polynomial.X) : Polynomial (Polynomial F)) := by
    simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => plookupPairPoly_diag (f i)

/-! ### Forward Direction: Merging Witness Entries into the Table -/

private theorem zip_tail_append {α : Type*} (u v : List α) (hu : u ≠ []) (hv : v ≠ []) :
    (u ++ v).zip (u ++ v).tail =
      u.zip u.tail ++ [(u.getLast hu, v.head hv)] ++ v.zip v.tail := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a u' ih =>
    cases u' with
    | nil => cases v with | nil => exact (hv rfl).elim | cons b v' => simp
    | cons b u'' => simpa using ih (List.cons_ne_nil _ _)

private theorem zip_tail_replicate_succ {α : Type*} (k : ℕ) (a : α) :
    (List.replicate (k + 1) a).zip (List.replicate (k + 1) a).tail = List.replicate k (a, a) := by
  induction k with | zero => simp | succ k ih => simpa [List.replicate_succ] using ih

private theorem getLast_replicate_succ {α : Type*} (k : ℕ) (a : α) :
    (List.replicate (k + 1) a).getLast (by simp) = a := by
  induction k with | zero => simp | succ k ih => simpa [List.replicate_succ] using ih

private def mergeBlocks {α : Type*} :
    ∀ {m : ℕ}, (Fin (m + 1) → α) → (Fin (m + 1) → ℕ) → List α
  | 0, t, mult => List.replicate (mult 0 + 1) (t 0)
  | m + 1, t, mult =>
    mergeBlocks (fun j : Fin (m + 1) => t j.castSucc) (fun j : Fin (m + 1) => mult j.castSucc) ++
      List.replicate (mult (Fin.last (m + 1)) + 1) (t (Fin.last (m + 1)))

private theorem mergeBlocks_ne_nil {α : Type*} :
    ∀ {m : ℕ} (t : Fin (m + 1) → α) (mult : Fin (m + 1) → ℕ), mergeBlocks t mult ≠ []
  | 0, _, _ => by simp [mergeBlocks]
  | m + 1, _, _ => by simp [mergeBlocks]

private theorem mergeBlocks_getLast {α : Type*} :
    ∀ {m : ℕ} (t : Fin (m + 1) → α) (mult : Fin (m + 1) → ℕ),
      (mergeBlocks t mult).getLast (mergeBlocks_ne_nil t mult) = t (Fin.last m)
  | 0, t, mult => by
    exact getLast_replicate_succ (mult 0) (t 0)
  | m + 1, t, mult => by
    simp only [mergeBlocks]
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    exact getLast_replicate_succ (mult (Fin.last (m + 1))) (t (Fin.last (m + 1)))

private theorem mergeBlocks_length {α : Type*} :
    ∀ {m : ℕ} (t : Fin (m + 1) → α) (mult : Fin (m + 1) → ℕ),
      (mergeBlocks t mult).length = (∑ j : Fin (m + 1), mult j) + (m + 1)
  | 0, _, _ => by simp [mergeBlocks]
  | m + 1, t, mult => by
    simp only [mergeBlocks, List.length_append, List.length_replicate,
      mergeBlocks_length, Fin.sum_univ_castSucc]; omega

private theorem mergeBlocks_zip_tail_multiset {α : Type*} :
    ∀ {m : ℕ} (t : Fin (m + 1) → α) (mult : Fin (m + 1) → ℕ),
      (((mergeBlocks t mult).zip (mergeBlocks t mult).tail : List (α × α)) : Multiset (α × α)) =
        (∑ j : Fin (m + 1), Multiset.replicate (mult j) (t j, t j)) +
          Finset.univ.val.map (fun j : Fin m => (t j.castSucc, t j.succ))
  | 0, _, _ => by
    simp only [mergeBlocks, zip_tail_replicate_succ, Finset.univ_eq_empty,
      Finset.empty_val, Multiset.map_zero, add_zero]
    rw [Fin.sum_univ_one]; rfl
  | m + 1, t, mult => by
    let t' : Fin (m + 1) → α := fun j => t j.castSucc
    let mult' : Fin (m + 1) → ℕ := fun j => mult j.castSucc
    let tailBlk := List.replicate (mult (Fin.last (m + 1)) + 1) (t (Fin.last (m + 1)))
    have hu : mergeBlocks t' mult' ≠ [] := mergeBlocks_ne_nil t' mult'
    have hv : tailBlk ≠ [] := by simp [tailBlk]
    have hzip := zip_tail_append (mergeBlocks t' mult') tailBlk hu hv
    have hlast : (mergeBlocks t' mult').getLast hu = t (Fin.last m).castSucc :=
      mergeBlocks_getLast t' mult'
    have hhead : tailBlk.head hv = t (Fin.last (m + 1)) := by simp [tailBlk, List.replicate_succ]
    have hrep := zip_tail_replicate_succ (mult (Fin.last (m + 1))) (t (Fin.last (m + 1)))
    have ih := mergeBlocks_zip_tail_multiset t' mult'
    change (((mergeBlocks t' mult' ++ tailBlk).zip (mergeBlocks t' mult' ++ tailBlk).tail :
        List (α × α)) : Multiset (α × α)) = _
    rw [hzip, hlast, hhead, hrep]
    have hcoe :
        (((mergeBlocks t' mult').zip (mergeBlocks t' mult').tail ++
            [(t (Fin.last m).castSucc, t (Fin.last (m + 1)))] ++
            List.replicate (mult (Fin.last (m + 1)))
              (t (Fin.last (m + 1)), t (Fin.last (m + 1))) : List (α × α)) :
          Multiset (α × α)) =
        (((mergeBlocks t' mult').zip (mergeBlocks t' mult').tail : List (α × α)) :
            Multiset (α × α)) +
          {(t (Fin.last m).castSucc, t (Fin.last (m + 1)))} +
          Multiset.replicate (mult (Fin.last (m + 1)))
            (t (Fin.last (m + 1)), t (Fin.last (m + 1))) := by
      rw [← Multiset.coe_add, ← Multiset.coe_add]; rfl
    rw [hcoe, ih]
    have hsum := Fin.sum_univ_castSucc
      (fun j : Fin (m + 2) => Multiset.replicate (mult j) (t j, t j))
    have htrans : (Finset.univ.val.map fun j : Fin (m + 1) => (t j.castSucc, t j.succ)) =
        (Finset.univ.val.map fun j : Fin m => (t' j.castSucc, t' j.succ)) +
          {(t (Fin.last m).castSucc, t (Fin.last (m + 1)))} := by
      have hu' : (Finset.univ : Finset (Fin (m + 1))) =
          insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb,
          true_and, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j
      rw [hu', Finset.insert_val_of_notMem (by simp [Fin.castSucc_ne_last]), Multiset.map_cons,
        Finset.map_val, Multiset.map_map, ← Multiset.singleton_add]
      exact (add_comm _ _).trans (by rfl)
    rw [hsum, htrans]; abel

private theorem list_zip_tail_eq_map_fin {α : Type*} {M : ℕ} (L : List α)
    (hlen : L.length = M + 1) :
    ((L.zip L.tail : List (α × α)) : Multiset (α × α)) =
      Finset.univ.val.map (fun k : Fin M => (L.get (k.castSucc.cast hlen.symm),
        L.get (k.succ.cast hlen.symm))) := by
  have hlen_zip : (L.zip L.tail).length = M := by simp [List.length_zip, hlen]
  have h1 : (L.zip L.tail) = (List.finRange M).map (fun k : Fin M =>
      (L.get (k.castSucc.cast hlen.symm), L.get (k.succ.cast hlen.symm))) := by
    apply List.ext_getElem (by simp [hlen_zip])
    intro i hi₁ _
    have hiM : i < M := by simpa [hlen_zip] using hi₁
    have htail : L.tail[i]'(by simp [hlen]; omega) = L[i + 1]'(by omega) := by
      cases L with | nil => simp at hlen | cons a l' => simp
    simp [List.getElem_zip, htail]
  rw [h1]; change ((List.finRange M : Multiset (Fin M)).map _) = _; rfl

/-- Constructive existence of a merged sorted vector `s : Fin (n + d + 2) → F` realizing the
Plookup bivariate polynomial identity whenever every entry of `f` lies in `Set.range t`. -/
theorem exists_plookup_polyIdentity_of_subset {n d : ℕ} {f : Fin n → F} {t : Fin (d + 2) → F}
    (hf : ∀ i : Fin n, f i ∈ Set.range t) :
    ∃ s : Fin (n + d + 2) → F, plookupLHS f t = plookupRHS s := by
  classical
  let idx : Fin n → Fin (d + 2) := fun i => Classical.choose (hf i)
  have hidx : ∀ i : Fin n, t (idx i) = f i := fun i => Classical.choose_spec (hf i)
  let mult : Fin (d + 2) → ℕ := fun j => (Finset.univ.filter fun i : Fin n => idx i = j).card
  have hsum_mult : ∑ j : Fin (d + 2), mult j = n := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := idx)
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin (d + 2))))
      (fun _ _ => Finset.mem_univ _)
    simpa [mult] using hcard.symm
  let L : List F := mergeBlocks t mult
  have hlen : L.length = n + d + 2 := by
    have h := mergeBlocks_length t mult
    rw [hsum_mult] at h
    omega
  let s : Fin (n + d + 2) → F := fun k => L.get (k.cast hlen.symm)
  refine ⟨s, ?_⟩
  have hdiag : (∑ j : Fin (d + 2), Multiset.replicate (mult j) (t j, t j)) =
      Finset.univ.val.map (fun i : Fin n => (f i, f i)) := by
    ext p
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    have hpart : Multiset.count p (Finset.univ.val.map fun i : Fin n => (f i, f i)) =
        (Finset.univ.filter fun i : Fin n => (f i, f i) = p).card := by
      rw [Multiset.count_map]; simp [Finset.card_def, eq_comm]
    rw [hpart, Finset.card_eq_sum_card_fiberwise (f := idx)
      (s := Finset.univ.filter fun i : Fin n => (f i, f i) = p)
      (t := (Finset.univ : Finset (Fin (d + 2)))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hp
    · change (Finset.univ.filter fun i : Fin n => idx i = j).card = _
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hj => ⟨by rw [← hidx i, hj, hp], hj⟩, fun h => h.2⟩
    · symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hp (by rw [← hj, hidx i, hi])
  have hmset :
      (Finset.univ.val.map fun i : Fin n => (f i, f i)) +
        (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ)) =
      Finset.univ.val.map fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ) := by
    have hz1 := mergeBlocks_zip_tail_multiset t mult
    have hz2 := list_zip_tail_eq_map_fin L (M := n + d + 1) (by omega)
    rw [hdiag] at hz1
    exact hz1.symm.trans hz2
  rw [plookupLHS_eq_prod_pairPoly, plookupRHS]
  have hlhs :
      (∏ i : Fin n, plookupPairPoly (f i) (f i)) *
        (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ)) =
      (((Finset.univ.val.map fun i : Fin n => (f i, f i)) +
        (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ))).map
        fun p : F × F => plookupPairPoly p.1 p.2).prod := by
    simp [Finset.prod_eq_multiset_prod, Function.comp_def]
  have hrhs :
      (∏ k : Fin (n + d + 1), plookupPairPoly (s k.castSucc) (s k.succ)) =
      ((Finset.univ.val.map fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ)).map
        fun p : F × F => plookupPairPoly p.1 p.2).prod := by
    simp [Finset.prod_eq_multiset_prod, Function.comp_def]
  rw [hlhs, hrhs, hmset]

/-! ### Reverse Direction: Fraction-Field Root Multiset Equality & Chain-Walking -/

private theorem one_add_X_ne_zero : (1 + Polynomial.X : Polynomial F) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval (0 : F)) h
  simp at h0

private noncomputable def plookupPairRoot (a b : F) : FractionRing (Polynomial F) :=
  let φ := algebraMap (Polynomial F) (FractionRing (Polynomial F))
  (-(φ (Polynomial.C a + Polynomial.X * Polynomial.C b))) / φ (1 + Polynomial.X)

private theorem plookupPairRoot_injective :
    Function.Injective (fun p : F × F => plookupPairRoot (F := F) p.1 p.2) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  dsimp only [plookupPairRoot] at h
  set φ := algebraMap (Polynomial F) (FractionRing (Polynomial F))
  have hφinj : Function.Injective φ := IsFractionRing.injective (Polynomial F) _
  have hu : φ (1 + Polynomial.X) ≠ 0 := fun hu0 =>
    one_add_X_ne_zero (hφinj (hu0.trans (map_zero φ).symm))
  have hneg : -(φ (Polynomial.C a₁ + Polynomial.X * Polynomial.C b₁)) =
      -(φ (Polynomial.C a₂ + Polynomial.X * Polynomial.C b₂)) := by
    have hm := congrArg (· * φ (1 + Polynomial.X)) h
    rw [div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu] at hm; exact hm
  have hpoly : Polynomial.C a₁ + Polynomial.X * Polynomial.C b₁ =
      Polynomial.C a₂ + Polynomial.X * Polynomial.C b₂ := hφinj (neg_injective hneg)
  exact Prod.ext
    (by simpa [coeff_C, coeff_X_mul] using congrArg (fun p : Polynomial F => p.coeff 0) hpoly)
    (by simpa [coeff_C, coeff_X_mul] using congrArg (fun p : Polynomial F => p.coeff 1) hpoly)

private theorem map_plookupPairPoly_eq (a b : F) :
    (plookupPairPoly a b).map (algebraMap (Polynomial F) (FractionRing (Polynomial F))) =
      Polynomial.C (algebraMap (Polynomial F) (FractionRing (Polynomial F)) (1 + Polynomial.X)) *
        (Polynomial.X - Polynomial.C (plookupPairRoot a b)) := by
  set φ := algebraMap (Polynomial F) (FractionRing (Polynomial F))
  have hφinj : Function.Injective φ := IsFractionRing.injective (Polynomial F) _
  have hu : φ (1 + Polynomial.X) ≠ 0 := by
    intro hu0
    exact one_add_X_ne_zero (hφinj (hu0.trans (map_zero φ).symm))
  unfold plookupPairPoly plookupPairRoot
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
  have hcancel : φ (1 + Polynomial.X) *
      (-(φ (Polynomial.C a + Polynomial.X * Polynomial.C b)) / φ (1 + Polynomial.X)) =
      -(φ (Polynomial.C a + Polynomial.X * Polynomial.C b)) :=
    mul_div_cancel₀ _ hu
  rw [mul_sub, mul_comm (Polynomial.C (φ (1 + Polynomial.X))) Polynomial.X]
  change _ = Polynomial.X * Polynomial.C (φ (1 + Polynomial.X)) -
    Polynomial.C (φ (1 + Polynomial.X)) *
      Polynomial.C (-(φ (Polynomial.C a + Polynomial.X * Polynomial.C b)) / φ (1 + Polynomial.X))
  conv_rhs => rw [← Polynomial.C_mul, hcancel]
  simp only [map_neg, map_add, map_mul]
  ring

private theorem roots_map_prod_plookupPairPoly {ι : Type*} (S : Finset ι) (p : ι → F × F) :
    ((∏ i ∈ S, plookupPairPoly (p i).1 (p i).2).map
        (algebraMap (Polynomial F) (FractionRing (Polynomial F)))).roots =
      S.val.map (fun i => plookupPairRoot (p i).1 (p i).2) := by
  classical
  set φ := algebraMap (Polynomial F) (FractionRing (Polynomial F))
  have hφinj : Function.Injective φ := IsFractionRing.injective (Polynomial F) _
  have hu : φ (1 + Polynomial.X) ≠ 0 := by
    intro hu0
    exact one_add_X_ne_zero (hφinj (hu0.trans (map_zero φ).symm))
  have hfac_ne : ∀ a b : F, (plookupPairPoly a b).map φ ≠ 0 := fun a b => by
    rw [map_plookupPairPoly_eq]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hu) (Polynomial.X_sub_C_ne_zero _)
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.map_mul]
    have hs_ne : (∏ i ∈ s, plookupPairPoly (p i).1 (p i).2).map φ ≠ 0 := by
      rw [Polynomial.map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hfac_ne _ _
    rw [Polynomial.roots_mul (mul_ne_zero (hfac_ne _ _) hs_ne), ih,
      map_plookupPairPoly_eq,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hu)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_C, zero_add, Polynomial.roots_X_sub_C,
      Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.singleton_add]

/-- **Exact multiset equality of ordered pairs**: if `plookupLHS f t = plookupRHS s` in
`Polynomial (Polynomial F)`, then the multiset of diagonal witness pairs `(f i, f i)` plus
consecutive table pairs `(t j, t (j + 1))` equals the multiset of consecutive merged pairs
`(s k, s (k + 1))`. -/
theorem plookup_pairMultiset_eq_of_polyIdentity {n d : ℕ} {f : Fin n → F}
    {t : Fin (d + 2) → F} {s : Fin (n + d + 2) → F}
    (h : plookupLHS f t = plookupRHS s) :
    (Finset.univ.val.map fun i : Fin n => (f i, f i)) +
        (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ)) =
      Finset.univ.val.map fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ) := by
  classical
  set φ := algebraMap (Polynomial F) (FractionRing (Polynomial F))
  have hφinj : Function.Injective φ := IsFractionRing.injective (Polynomial F) _
  have hu : φ (1 + Polynomial.X) ≠ 0 := fun hu0 =>
    one_add_X_ne_zero (hφinj (hu0.trans (map_zero φ).symm))
  have hfac_ne : ∀ a b : F, (plookupPairPoly a b).map φ ≠ 0 := fun a b => by
    rw [map_plookupPairPoly_eq]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hu) (Polynomial.X_sub_C_ne_zero _)
  have hroots := congrArg (fun P => (P.map φ).roots) h
  rw [plookupLHS_eq_prod_pairPoly, plookupRHS, Polynomial.map_mul] at hroots
  have hne₁ : (∏ i : Fin n, plookupPairPoly (f i) (f i)).map φ ≠ 0 := by
    rw [Polynomial.map_prod]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => hfac_ne _ _
  have hne₂ : (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ)).map φ ≠ 0 := by
    rw [Polynomial.map_prod]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => hfac_ne _ _
  rw [Polynomial.roots_mul (mul_ne_zero hne₁ hne₂),
    roots_map_prod_plookupPairPoly Finset.univ (fun i : Fin n => (f i, f i)),
    roots_map_prod_plookupPairPoly Finset.univ
      (fun j : Fin (d + 1) => (t j.castSucc, t j.succ)),
    roots_map_prod_plookupPairPoly Finset.univ
      (fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ))] at hroots
  have hmap :
      (((Finset.univ.val.map fun i : Fin n => (f i, f i)) +
        (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ))).map
        fun p : F × F => plookupPairRoot p.1 p.2) =
      ((Finset.univ.val.map fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ)).map
        fun p : F × F => plookupPairRoot p.1 p.2) := by
    simpa [Multiset.map_add, Multiset.map_map, Function.comp_def] using hroots
  ext p
  have hc := congrArg (Multiset.count (plookupPairRoot p.1 p.2)) hmap
  simp only [Multiset.count_map] at hc
  have hcnt : ∀ M : Multiset (F × F),
      (M.filter fun q : F × F => plookupPairRoot p.1 p.2 = plookupPairRoot q.1 q.2).card =
        Multiset.count p M := fun M => by
    rw [Multiset.count_eq_card_filter_eq]; congr 1
    exact Multiset.filter_congr fun q _ =>
      ⟨fun hq => plookupPairRoot_injective hq, fun hq => by rw [hq]⟩
  rw [hcnt, hcnt] at hc; exact hc

private theorem exists_boundary_step_of_eq_and_ne {α : Type*} {M : ℕ} (s : Fin (M + 1) → α)
    {x : α} {m₀ m₁ : Fin (M + 1)} (h₀ : s m₀ = x) (h₁ : s m₁ ≠ x) :
    ∃ k : Fin M, (s k.castSucc = x ∧ s k.succ ≠ x) ∨ (s k.castSucc ≠ x ∧ s k.succ = x) := by
  by_contra h
  push Not at h
  have hconst : ∀ j : ℕ, (hj : j < M + 1) → (s ⟨j, hj⟩ = x ↔ s 0 = x) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hstep := h ⟨j, by omega⟩
      exact ⟨fun hx => (ih (by omega)).mp (by by_contra hne; exact hstep.2 hne hx),
        fun hx => hstep.1 ((ih (by omega)).mpr hx)⟩
  exact h₁ ((hconst m₁.1 m₁.2).mpr ((hconst m₀.1 m₀.2).mp h₀))

/-- **Headline Theorem 1 (Plookup Bivariate Polynomial Equivalence, Gabizon–Williamson '20 §2)**:
For any witness `f : Fin n → F` and lookup table `t : Fin (d + 2) → F` of length `≥ 2` over any
field `F`, every entry of `f` appears in `t` if and only if there exists a merged vector
`s : Fin (n + d + 2) → F` with `plookupLHS f t = plookupRHS s`. -/
theorem plookup_polyIdentity_iff {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) :
    (∀ i : Fin n, f i ∈ Set.range t) ↔
      ∃ s : Fin (n + d + 2) → F, plookupLHS f t = plookupRHS s := by
  refine ⟨exists_plookup_polyIdentity_of_subset, ?_⟩
  rintro ⟨s, hs⟩ i₀
  have hmset := plookup_pairMultiset_eq_of_polyIdentity hs
  have hmem_f : (f i₀, f i₀) ∈
      Finset.univ.val.map (fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ)) := by
    rw [← hmset, Multiset.mem_add]; left; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i₀)
  obtain ⟨k₀, _, hk₀⟩ := Multiset.mem_map.mp hmem_f
  have hsk₀ : s k₀.castSucc = f i₀ := congrArg Prod.fst hk₀
  by_cases hall : ∀ m : Fin (n + d + 2), s m = f i₀
  · have hmem_t : (t (0 : Fin (d + 1)).castSucc, t (0 : Fin (d + 1)).succ) ∈
        Finset.univ.val.map (fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ)) := by
      rw [← hmset, Multiset.mem_add]; right
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ (0 : Fin (d + 1)))
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmem_t
    exact ⟨(0 : Fin (d + 1)).castSucc, (congrArg Prod.fst hk).symm.trans (hall k.castSucc)⟩
  · push Not at hall
    obtain ⟨m₁, hm₁⟩ := hall
    obtain ⟨k, hk⟩ := exists_boundary_step_of_eq_and_ne s hsk₀ hm₁
    have hstep_ne : s k.castSucc ≠ s k.succ := by
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h => h2 (h.symm.trans h1)
      · exact fun h => h1 (h.trans h2)
    have hmem_s : (s k.castSucc, s k.succ) ∈
        (Finset.univ.val.map fun i : Fin n => (f i, f i)) +
          (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ)) := by
      rw [hmset]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rcases Multiset.mem_add.mp hmem_s with hdiag | htable
    · obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hdiag
      exact (hstep_ne ((congrArg Prod.fst hi).symm.trans (congrArg Prod.snd hi))).elim
    · obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp htable
      rcases hk with ⟨hleft, _⟩ | ⟨_, hright⟩
      · exact ⟨j.castSucc, (congrArg Prod.fst hj).trans hleft⟩
      · exact ⟨j.succ, (congrArg Prod.snd hj).trans hright⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Sharpness of the `|t| ≥ 2` guard (length-1 table counterexample)**: for a 1-element table
`t = ![0] : Fin 1 → ZMod 7`, there are `0` consecutive table pairs (`Fin 0`), so the naive
length-1 Plookup identity holds for `f = ![5]` and `s = ![5, 5]` even though `5 ∉ Set.range t`. -/
example :
    let f : Fin 1 → ZMod 7 := ![5]
    let t : Fin 1 → ZMod 7 := ![0]
    let s : Fin 2 → ZMod 7 := ![5, 5]
    (Polynomial.C (1 + Polynomial.X)) ^ 1 *
        (∏ i : Fin 1, (Polynomial.X + Polynomial.C (Polynomial.C (f i)))) *
        (∏ _j : Fin 0, (1 : Polynomial (Polynomial (ZMod 7)))) =
      (∏ k : Fin 1, plookupPairPoly (s k.castSucc) (s k.succ)) ∧
      ∃ i : Fin 1, f i ∉ Set.range t := by
  intro f t s
  refine ⟨?_, 0, ?_⟩
  · simp only [pow_one, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one, f, s]
    exact plookupPairPoly_diag (5 : ZMod 7)
  · rintro ⟨j, hj⟩
    fin_cases j
    exact absurd hj (by decide)

end BivariateCore

/-! ## Layer 2: Multiplicative-Subgroup Polynomial IOP and Schwartz–Zippel Soundness -/

section BivariateSchwartzZippel

variable {F : Type*} [Field F]

/-- Direct field evaluation of `plookupLHS f t` at challenges `(β, γ) : F × F`. -/
def plookupEvalLHS {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) (β γ : F) : F :=
  (1 + β) ^ n * (∏ i : Fin n, (γ + f i)) *
    (∏ j : Fin (d + 1), (γ * (1 + β) + t j.castSucc + β * t j.succ))

/-- Direct field evaluation of `plookupRHS s` at challenges `(β, γ) : F × F`. -/
def plookupEvalRHS {n d : ℕ} (s : Fin (n + d + 2) → F) (β γ : F) : F :=
  ∏ k : Fin (n + d + 1), (γ * (1 + β) + s k.castSucc + β * s k.succ)

/-- Evaluating `plookupPairPoly a b` at `(β, γ)` yields `γ (1 + β) + a + β b`. -/
theorem eval₂_plookupPairPoly (a b β γ : F) :
    (plookupPairPoly a b).eval₂ (Polynomial.evalRingHom β) γ = γ * (1 + β) + a + β * b := by
  unfold plookupPairPoly; simp

/-- Evaluating `plookupLHS f t` at `(β, γ)` equals `plookupEvalLHS f t β γ`. -/
theorem eval₂_plookupLHS {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) (β γ : F) :
    (plookupLHS f t).eval₂ (Polynomial.evalRingHom β) γ = plookupEvalLHS f t β γ := by
  unfold plookupLHS plookupEvalLHS
  change (Polynomial.eval₂RingHom (Polynomial.evalRingHom β) γ) _ = _
  simp only [map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · simp
    · exact Finset.prod_congr rfl fun _ _ => by simp
  · exact Finset.prod_congr rfl fun _ _ => eval₂_plookupPairPoly _ _ β γ

/-- Evaluating `plookupRHS s` at `(β, γ)` equals `plookupEvalRHS s β γ`. -/
theorem eval₂_plookupRHS {n d : ℕ} (s : Fin (n + d + 2) → F) (β γ : F) :
    (plookupRHS s).eval₂ (Polynomial.evalRingHom β) γ = plookupEvalRHS s β γ := by
  unfold plookupRHS plookupEvalRHS
  change (Polynomial.eval₂RingHom (Polynomial.evalRingHom β) γ) _ = _
  simp only [map_prod]
  exact Finset.prod_congr rfl fun _ _ => eval₂_plookupPairPoly _ _ β γ

private theorem card_filter_eval_eq_zero_le [Fintype F] [DecidableEq F]
    {p : Polynomial F} (hp : p ≠ 0) :
    (Finset.univ.filter fun x : F => p.eval x = 0).card ≤ p.natDegree := by
  have hsub : (Finset.univ.filter fun x : F => p.eval x = 0) ⊆ p.roots.toFinset := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx)
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))

/-- **Bivariate Schwartz–Zippel lemma** in `Polynomial (Polynomial F)`: for any nonzero polynomial
`P` with `γ`-degree `≤ D_γ` and every `γ`-coefficient having `β`-degree `≤ D_β`, a uniform pair
`(β, γ) ~ Unif(F × F)` vanishes `P` with probability at most `(D_β + D_γ) / |F|`. -/
theorem bivariate_eval_eq_zero_prob_le [Fintype F]
    {P : Polynomial (Polynomial F)} {D_β D_γ : ℕ}
    (hP : P ≠ 0) (hγ : P.natDegree ≤ D_γ) (hβ : ∀ k : ℕ, (P.coeff k).natDegree ≤ D_β) :
    ((PMF.uniformOfFintype (F × F)).toOuterMeasure
        {p : F × F | P.eval₂ (Polynomial.evalRingHom p.1) p.2 = 0}).toReal ≤
      (D_β + D_γ : ℝ) / Fintype.card F := by
  classical
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hlead_deg : P.leadingCoeff.natDegree ≤ D_β := hβ P.natDegree
  have hcard_nat :
      (Finset.univ.filter fun p : F × F =>
          P.eval₂ (Polynomial.evalRingHom p.1) p.2 = 0).card ≤
        (D_β + D_γ) * Fintype.card F := by
    have hsum_eq :
        (Finset.univ.filter fun p : F × F =>
            P.eval₂ (Polynomial.evalRingHom p.1) p.2 = 0).card =
          ∑ β : F, (Finset.univ.filter fun γ : F =>
            (P.map (Polynomial.evalRingHom β)).eval γ = 0).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun γ _ => by rw [Polynomial.eval_map]
    rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun β : F => P.leadingCoeff.eval β = 0)]
    have hbad_sum :
        (∑ β ∈ Finset.univ.filter (fun β : F => P.leadingCoeff.eval β = 0),
            (Finset.univ.filter fun γ : F =>
              (P.map (Polynomial.evalRingHom β)).eval γ = 0).card) ≤
          D_β * Fintype.card F := by
      calc _ ≤ ∑ _β ∈ Finset.univ.filter (fun β : F => P.leadingCoeff.eval β = 0),
              Fintype.card F := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
        _ = (Finset.univ.filter fun β : F => P.leadingCoeff.eval β = 0).card * Fintype.card F := by
            simp
        _ ≤ D_β * Fintype.card F :=
            Nat.mul_le_mul_right _ ((card_filter_eval_eq_zero_le hlead_ne).trans hlead_deg)
    have hgood_sum :
        (∑ β ∈ Finset.univ.filter (fun β : F => ¬ P.leadingCoeff.eval β = 0),
            (Finset.univ.filter fun γ : F =>
              (P.map (Polynomial.evalRingHom β)).eval γ = 0).card) ≤
          D_γ * Fintype.card F := by
      calc _ ≤ ∑ _β ∈ Finset.univ.filter (fun β : F => ¬ P.leadingCoeff.eval β = 0), D_γ := by
            refine Finset.sum_le_sum fun β hβmem => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβmem
            have hPβ_ne : P.map (Polynomial.evalRingHom β) ≠ 0 := by
              intro h0
              have hc := congrArg (fun q : Polynomial F => q.coeff P.natDegree) h0
              rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
              exact hβmem hc
            exact (card_filter_eval_eq_zero_le hPβ_ne).trans (Polynomial.natDegree_map_le.trans hγ)
        _ = (Finset.univ.filter fun β : F => ¬ P.leadingCoeff.eval β = 0).card * D_γ := by simp
        _ ≤ Fintype.card F * D_γ := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = D_γ * Fintype.card F := Nat.mul_comm _ _
    calc _ ≤ D_β * Fintype.card F + D_γ * Fintype.card F := Nat.add_le_add hbad_sum hgood_sum
      _ = (D_β + D_γ) * Fintype.card F := (Nat.add_mul D_β D_γ _).symm
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hFpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : ((Finset.univ.filter fun p : F × F =>
      P.eval₂ (Polynomial.evalRingHom p.1) p.2 = 0).card : ℝ) ≤
      (D_β + D_γ : ℝ) * Fintype.card F := by
    exact_mod_cast hcard_nat
  have hcard_prod : (Fintype.card (F × F) : ℝ) = (Fintype.card F : ℝ) * Fintype.card F := by
    simp [Fintype.card_prod]
  rw [hcard_prod, div_le_div_iff₀ (mul_pos hFpos hFpos) hFpos]
  nlinarith

private theorem natDegree_plookupPairPoly_le (a b : F) :
    (plookupPairPoly a b).natDegree ≤ 1 := by
  unfold plookupPairPoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  · exact Polynomial.natDegree_mul_le.trans (by simp)

private theorem coeff_natDegree_plookupPairPoly_le (a b : F) (k : ℕ) :
    ((plookupPairPoly a b).coeff k).natDegree ≤ 1 := by
  unfold plookupPairPoly
  cases k with
  | zero =>
    simp only [coeff_add, coeff_X_mul_zero, zero_add, coeff_C_zero, ← Polynomial.C_mul]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  | succ k =>
    simp only [coeff_add, coeff_X_mul, ← Polynomial.C_mul, coeff_C_succ, add_zero]
    rw [Polynomial.coeff_C]
    split_ifs
    · exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    · simp

private theorem coeff_natDegree_mul_le {P Q : Polynomial (Polynomial F)} {a b : ℕ}
    (hP : ∀ k, (P.coeff k).natDegree ≤ a) (hQ : ∀ k, (Q.coeff k).natDegree ≤ b) (k : ℕ) :
    ((P * Q).coeff k).natDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _ => ?_)
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hP x.1) (hQ x.2))

private theorem degree_prod_plookupPairPoly_le {ι : Type*} (S : Finset ι) (p : ι → F × F) :
    (∏ i ∈ S, plookupPairPoly (p i).1 (p i).2).natDegree ≤ S.card ∧
      ∀ k, ((∏ i ∈ S, plookupPairPoly (p i).1 (p i).2).coeff k).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k => ?_⟩
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨Polynomial.natDegree_mul_le.trans (by
        have := natDegree_plookupPairPoly_le (p a).1 (p a).2; have := ih.1; omega),
      fun k => ?_⟩
    have h := coeff_natDegree_mul_le
      (coeff_natDegree_plookupPairPoly_le (p a).1 (p a).2) ih.2 k
    omega

/-- **Headline Theorem 2b (Plookup Bivariate Schwartz–Zippel Soundness)**: if any witness entry
`f i` fails to lie in `Set.range t` (for any table `t : Fin (d + 2) → F` of length `≥ 2`), then for
EVERY candidate merged vector `s : Fin (n + d + 2) → F`, the Plookup evaluation check passes on
uniform `(β, γ) ~ Unif(F × F)` with probability at most `2 (n + d + 1) / |F|`. -/
theorem plookup_schwartzZippel_sound [Fintype F] {n d : ℕ}
    {f : Fin n → F} {t : Fin (d + 2) → F} (hbad : ∃ i : Fin n, f i ∉ Set.range t)
    (s : Fin (n + d + 2) → F) :
    ((PMF.uniformOfFintype (F × F)).toOuterMeasure
        {p : F × F | plookupEvalLHS f t p.1 p.2 = plookupEvalRHS s p.1 p.2}).toReal ≤
      (2 * (n + d + 1) : ℝ) / Fintype.card F := by
  have hne : plookupLHS f t - plookupRHS s ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hbad
    exact hi ((plookup_polyIdentity_iff f t).mpr ⟨s, sub_eq_zero.mp h0⟩ i)
  have hdegF := degree_prod_plookupPairPoly_le Finset.univ (fun i : Fin n => (f i, f i))
  have hdegT := degree_prod_plookupPairPoly_le Finset.univ
    (fun j : Fin (d + 1) => (t j.castSucc, t j.succ))
  have hdegS := degree_prod_plookupPairPoly_le Finset.univ
    (fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ))
  simp only [Finset.card_univ, Fintype.card_fin] at hdegF hdegT hdegS
  have hγ : (plookupLHS f t - plookupRHS s).natDegree ≤ n + d + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hdegS.1)
    rw [plookupLHS_eq_prod_pairPoly]
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hβ : ∀ k, ((plookupLHS f t - plookupRHS s).coeff k).natDegree ≤ n + d + 1 := fun k => by
    rw [Polynomial.coeff_sub]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (hdegS.2 k))
    rw [plookupLHS_eq_prod_pairPoly]
    exact (coeff_natDegree_mul_le hdegF.2 hdegT.2 k).trans (by omega)
  have hset :
      {p : F × F | plookupEvalLHS f t p.1 p.2 = plookupEvalRHS s p.1 p.2} =
        {p : F × F | (plookupLHS f t - plookupRHS s).eval₂ (Polynomial.evalRingHom p.1) p.2 = 0} :=
    Set.ext fun ⟨β, γ⟩ => by
      simp only [Set.mem_ofPred_eq, Polynomial.eval₂_sub, eval₂_plookupLHS, eval₂_plookupRHS,
        sub_eq_zero]
  rw [hset]
  have hnum : ((n + d + 1 : ℕ) + (n + d + 1 : ℕ) : ℝ) = (2 * (n + d + 1) : ℝ) := by
    push_cast; ring
  simpa only [hnum] using bivariate_eval_eq_zero_prob_le hne hγ hβ

end BivariateSchwartzZippel

/-! ## Multiplicative-Subgroup Polynomial IOP (Gabizon–Williamson '20 §3) -/

section SubgroupIOP

variable {F : Type*} [Field F]

/-- The `d + 2` evaluation nodes `k ↦ ω ^ k` of the multiplicative subgroup `H` generated by `ω`. -/
def plookupNodes (d : ℕ) (ω : F) : Fin (d + 2) → F :=
  fun k => ω ^ k.1

@[simp]
theorem plookupNodes_apply (d : ℕ) (ω : F) (k : Fin (d + 2)) :
    plookupNodes d ω k = ω ^ k.1 := by rfl

/-- For a primitive `(d + 2)`-th root of unity `ω`, the `d + 2` subgroup nodes are distinct. -/
theorem plookupNodes_injective {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) :
    Function.Injective (plookupNodes d ω) := fun i j hij =>
  Fin.ext (hω.pow_inj i.2 j.2 hij)

/-- The finite multiplicative subgroup `H = {ω ^ k | k : Fin (d + 2)}` as a `Finset F`. -/
def plookupSubgroup [DecidableEq F] (d : ℕ) (ω : F) : Finset F :=
  Finset.univ.image (plookupNodes d ω)

/-- Cardinality of `plookupSubgroup d ω` is `d + 2`. -/
theorem card_plookupSubgroup [DecidableEq F] {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) :
    (plookupSubgroup d ω).card = d + 2 := by
  rw [plookupSubgroup, Finset.card_image_of_injective _ (plookupNodes_injective hω),
    Finset.card_univ, Fintype.card_fin]

private theorem monic_X_pow_sub_one (d : ℕ) :
    (Polynomial.X ^ (d + 2) - (1 : Polynomial F)).Monic := by
  rw [← Polynomial.C_1]
  exact Polynomial.monic_X_pow_sub_C 1 (by omega)

private theorem natDegree_X_pow_sub_one (d : ℕ) :
    (Polynomial.X ^ (d + 2) - (1 : Polynomial F)).natDegree = d + 2 := by
  rw [← Polynomial.C_1]
  exact Polynomial.natDegree_X_pow_sub_C (a := (1 : F))

/-- The vanishing polynomial `KZG.vanishingPoly (plookupSubgroup d ω)` equals `X ^ (d + 2) - 1`. -/
theorem vanishingPoly_plookupSubgroup [DecidableEq F] {d : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω (d + 2)) :
    KZG.vanishingPoly (plookupSubgroup d ω) = Polynomial.X ^ (d + 2) - 1 := by
  have hdvd : KZG.vanishingPoly (plookupSubgroup d ω) ∣ Polynomial.X ^ (d + 2) - 1 := by
    refine KZG.vanishingPoly_dvd_of_eval_eq_zero fun z hz => ?_
    simp only [plookupSubgroup, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨k, rfl⟩ := hz
    simp only [plookupNodes, eval_sub, eval_pow, eval_X, eval_one]
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hm1 := KZG.monic_vanishingPoly (plookupSubgroup d ω)
  have hm2 := monic_X_pow_sub_one (F := F) d
  have hq_ne : q ≠ 0 := fun h0 => hm2.ne_zero (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have hmul := hm1.natDegree_mul' hq_ne
    rw [← hq, KZG.natDegree_vanishingPoly, card_plookupSubgroup hω,
      natDegree_X_pow_sub_one] at hmul
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hm2.leadingCoeff, Polynomial.leadingCoeff_mul, hm1.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq_one : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    simpa [Polynomial.leadingCoeff, hq_deg] using congrArg Polynomial.C hq_lc
  rw [hq_one, mul_one] at hq
  exact hq.symm

/-- First overlapping half `h₁ : Fin (d + 2) → F` of a merged vector
`s : Fin ((d + 1) + d + 2) → F`, containing indices `0 .. d + 1`. -/
def plookupSplitH₁ {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) : Fin (d + 2) → F :=
  fun k => s ⟨k.1, by omega⟩

/-- Second overlapping half `h₂ : Fin (d + 2) → F` of a merged vector
`s : Fin ((d + 1) + d + 2) → F`, containing indices `d + 1 .. 2d + 2`. -/
def plookupSplitH₂ {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) : Fin (d + 2) → F :=
  fun k => s ⟨d + 1 + k.1, by omega⟩

omit [Field F] in
/-- Overlap identity `h₁ (Fin.last (d + 1)) = h₂ 0`. -/
theorem plookupSplitH₁_last_eq_H₂_zero {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) :
    plookupSplitH₁ s (Fin.last (d + 1)) = plookupSplitH₂ s 0 := by
  simp [plookupSplitH₁, plookupSplitH₂]

/-- Glue two vectors `h₁, h₂ : Fin (d + 2) → F` (overlapping at `h₁ (Fin.last (d + 1)) = h₂ 0`)
into a merged vector `Fin ((d + 1) + d + 2) → F`. -/
def plookupGlueS {d : ℕ} (h₁ h₂ : Fin (d + 2) → F) : Fin ((d + 1) + d + 2) → F :=
  fun k => if hk : k.1 ≤ d + 1 then h₁ ⟨k.1, by omega⟩ else h₂ ⟨k.1 - (d + 1), by omega⟩

/-- Per-step Plookup grand-product numerator at index `k : Fin (d + 1)`. -/
def plookupNum {d : ℕ} (f : Fin (d + 1) → F) (t : Fin (d + 2) → F) (β γ : F)
    (k : Fin (d + 1)) : F :=
  (1 + β) * (γ + f k) * (γ * (1 + β) + t k.castSucc + β * t k.succ)

/-- Per-step Plookup grand-product denominator at index `k : Fin (d + 1)`. -/
def plookupDen {d : ℕ} (h₁ h₂ : Fin (d + 2) → F) (β γ : F) (k : Fin (d + 1)) : F :=
  (γ * (1 + β) + h₁ k.castSucc + β * h₁ k.succ) *
    (γ * (1 + β) + h₂ k.castSucc + β * h₂ k.succ)

/-- Product of all `d + 1` Plookup numerators equals `plookupEvalLHS f t β γ`. -/
theorem prod_plookupNum_eq_evalLHS {d : ℕ} (f : Fin (d + 1) → F) (t : Fin (d + 2) → F) (β γ : F) :
    ∏ k : Fin (d + 1), plookupNum f t β γ k = plookupEvalLHS f t β γ := by
  unfold plookupNum plookupEvalLHS
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

/-- Product of all `d + 1` Plookup denominators for `(h₁, h₂)` equals
`plookupEvalRHS (plookupGlueS h₁ h₂)` whenever `h₁ (Fin.last (d + 1)) = h₂ 0`. -/
theorem prod_plookupDen_eq_evalRHS_glue {d : ℕ} {h₁ h₂ : Fin (d + 2) → F}
    (hoverlap : h₁ (Fin.last (d + 1)) = h₂ 0) (β γ : F) :
    ∏ k : Fin (d + 1), plookupDen h₁ h₂ β γ k = plookupEvalRHS (plookupGlueS h₁ h₂) β γ := by
  unfold plookupDen plookupEvalRHS
  rw [Finset.prod_mul_distrib]
  have heq : (d + 1) + (d + 1) = (d + 1) + d + 1 := by omega
  conv_rhs => rw [← Equiv.prod_comp (finCongr heq), Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : plookupGlueS h₁ h₂ (finCongr heq (Fin.castAdd (d + 1) k)).castSucc = h₁ k.castSucc :=
      by simp [plookupGlueS, show k.1 ≤ d + 1 by omega]; rfl
    have h2 : plookupGlueS h₁ h₂ (finCongr heq (Fin.castAdd (d + 1) k)).succ = h₁ k.succ :=
      by simp [plookupGlueS, show k.1 + 1 ≤ d + 1 by omega]; rfl
    rw [h1, h2]
  · refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : plookupGlueS h₁ h₂ (finCongr heq (Fin.natAdd (d + 1) k)).castSucc = h₂ k.castSucc :=
      by
        unfold plookupGlueS
        simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        split_ifs with hle
        · have hk0 : k.1 = 0 := by omega
          have hf1 : (⟨d + 1 + k.1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
            Fin.ext (by simp [hk0])
          have hf2 : k.castSucc = (0 : Fin (d + 2)) := Fin.ext (by simp [hk0])
          rw [hf1, hf2, hoverlap]
        · congr 1; exact Fin.ext (by simp)
    have h2 : plookupGlueS h₁ h₂ (finCongr heq (Fin.natAdd (d + 1) k)).succ = h₂ k.succ := by
      unfold plookupGlueS
      simp only [Fin.val_succ, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      split_ifs with hle
      · omega
      · congr 1; exact Fin.ext (by simp; omega)
    rw [h1, h2]

/-- Product of all `d + 1` Plookup denominators for `(plookupSplitH₁ s, plookupSplitH₂ s)` equals
`plookupEvalRHS s β γ`. -/
theorem prod_plookupDen_split_eq_evalRHS {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) (β γ : F) :
    ∏ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k =
      plookupEvalRHS s β γ := by
  rw [prod_plookupDen_eq_evalRHS_glue (plookupSplitH₁_last_eq_H₂_zero s) β γ]
  congr 1
  funext k
  unfold plookupGlueS plookupSplitH₁ plookupSplitH₂
  split_ifs with hk
  · rfl
  · congr 1
    exact Fin.ext (by simp only []; omega)

/-- The Plookup grand-product accumulator `Z : Fin (d + 2) → F`: `Z 0 = 1` and
`Z (k + 1) = Z k * plookupNum k / plookupDen k`. -/
def plookupGrandProd {d : ℕ} (f : Fin (d + 1) → F) (t h₁ h₂ : Fin (d + 2) → F) (β γ : F)
    (m : Fin (d + 2)) : F :=
  (∏ k : Fin (d + 1), if k.1 < m.1 then plookupNum f t β γ k else 1) /
    (∏ k : Fin (d + 1), if k.1 < m.1 then plookupDen h₁ h₂ β γ k else 1)

/-- `plookupGrandProd` starts at `1`. -/
theorem plookupGrandProd_zero {d : ℕ} (f : Fin (d + 1) → F) (t h₁ h₂ : Fin (d + 2) → F)
    (β γ : F) : plookupGrandProd f t h₁ h₂ β γ 0 = 1 := by simp [plookupGrandProd]

private theorem prod_prefix_succ {d : ℕ} (g : Fin (d + 1) → F) (k : Fin (d + 1)) :
    (∏ i : Fin (d + 1), if i.1 < k.succ.1 then g i else 1) =
      (∏ i : Fin (d + 1), if i.1 < k.castSucc.1 then g i else 1) * g k := by
  have hsplit : (Finset.univ.filter fun i : Fin (d + 1) => i.1 < k.succ.1) =
      insert k (Finset.univ.filter fun i : Fin (d + 1) => i.1 < k.castSucc.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]; omega
  rw [← Finset.prod_filter, ← Finset.prod_filter, hsplit, Finset.prod_insert (by simp), mul_comm]

/-- One-step multiplicative recurrence for `plookupGrandProd` whenever denominators are nonzero. -/
theorem plookupGrandProd_step {d : ℕ} (f : Fin (d + 1) → F) (t h₁ h₂ : Fin (d + 2) → F)
    (β γ : F) (hden : ∀ i : Fin (d + 1), plookupDen h₁ h₂ β γ i ≠ 0) (k : Fin (d + 1)) :
    plookupGrandProd f t h₁ h₂ β γ k.castSucc * plookupNum f t β γ k =
      plookupGrandProd f t h₁ h₂ β γ k.succ * plookupDen h₁ h₂ β γ k := by
  unfold plookupGrandProd
  rw [prod_prefix_succ (plookupNum f t β γ) k, prod_prefix_succ (plookupDen h₁ h₂ β γ) k]
  have hd1 : (∏ i : Fin (d + 1), if i.1 < k.castSucc.1 then plookupDen h₁ h₂ β γ i else 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs; exacts [hden i, one_ne_zero]
  field_simp [hd1, hden k]

/-- Terminal value of `plookupGrandProd` is `1` whenever the numerator and denominator products
agree and denominators are nonzero. -/
theorem plookupGrandProd_last {d : ℕ} (f : Fin (d + 1) → F) (t : Fin (d + 2) → F)
    (s : Fin ((d + 1) + d + 2) → F) (β γ : F)
    (heq : plookupEvalLHS f t β γ = plookupEvalRHS s β γ)
    (hden : ∀ i : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ i ≠ 0) :
    plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ (Fin.last (d + 1)) = 1 := by
  unfold plookupGrandProd
  have hlt : ∀ k : Fin (d + 1), k.1 < (Fin.last (d + 1) : Fin (d + 2)).1 := fun k => k.2
  simp only [hlt, ↓reduceIte, prod_plookupNum_eq_evalLHS, prod_plookupDen_split_eq_evalRHS]
  have hne : plookupEvalRHS s β γ ≠ 0 := by
    rw [← prod_plookupDen_split_eq_evalRHS]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hden i
  rw [heq, div_self hne]

/-- **Unconditional grand-product soundness**: any vector `z : Fin (d + 2) → F` with `z 0 = 1`,
`z (Fin.last (d + 1)) = 1`, and `z k * num k = z (k + 1) * den k` forces `∏ num = ∏ den` with
no nonzero-denominator hypothesis. -/
theorem prod_eq_of_grandProd_step {d : ℕ} {z : Fin (d + 2) → F} {num den : Fin (d + 1) → F}
    (hz0 : z 0 = 1) (hzL : z (Fin.last (d + 1)) = 1)
    (hstep : ∀ k : Fin (d + 1), z k.castSucc * num k = z k.succ * den k) :
    ∏ k : Fin (d + 1), num k = ∏ k : Fin (d + 1), den k := by
  classical
  by_cases hnz : ∀ m : Fin (d + 2), z m ≠ 0
  · have hprod : (∏ k : Fin (d + 1), z k.castSucc) * (∏ k : Fin (d + 1), num k) =
        (∏ k : Fin (d + 1), z k.succ) * (∏ k : Fin (d + 1), den k) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => hstep k
    have hz_eq : (∏ k : Fin (d + 1), z k.castSucc) = ∏ k : Fin (d + 1), z k.succ := by
      have h1 := Fin.prod_univ_castSucc z
      have h2 := Fin.prod_univ_succ z
      rw [hzL, mul_one] at h1
      rw [hz0, one_mul] at h2
      exact h1.symm.trans h2
    rw [hz_eq] at hprod
    exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun k _ => hnz k.succ) hprod
  · push Not at hnz
    obtain ⟨m₀, hm₀⟩ := hnz
    have hnum_zero : ∏ k : Fin (d + 1), num k = 0 := by
      have hex : ∃ m : ℕ, ∃ hm : m < d + 2, z ⟨m, hm⟩ = 0 := ⟨m₀.1, m₀.2, hm₀⟩
      let j := Nat.find hex
      obtain ⟨hj_lt, hj_z⟩ := Nat.find_spec hex
      have hj_pos : 0 < j := by
        by_contra h0
        have heq : (⟨j, hj_lt⟩ : Fin (d + 2)) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [heq] at hj_z
        exact one_ne_zero (hz0.symm.trans hj_z)
      let k : Fin (d + 1) := ⟨j - 1, by omega⟩
      have hk_prev : z k.castSucc ≠ 0 := fun hz =>
        Nat.find_min hex (show j - 1 < j by omega) ⟨by omega, hz⟩
      have hk_curr : z k.succ = 0 := by
        have heq : k.succ = ⟨j, hj_lt⟩ := Fin.ext (by simp [k]; omega)
        rw [heq]; exact hj_z
      have hmul := hstep k
      rw [hk_curr, zero_mul] at hmul
      exact Finset.prod_eq_zero (Finset.mem_univ k) ((mul_eq_zero.mp hmul).resolve_left hk_prev)
    have hden_zero : ∏ k : Fin (d + 1), den k = 0 := by
      have hex : ∃ r : ℕ, ∃ hr : r < d + 2, z ⟨d + 1 - r, by omega⟩ = 0 :=
        ⟨d + 1 - m₀.1, by omega, by
          have heq : (⟨d + 1 - (d + 1 - m₀.1), by omega⟩ : Fin (d + 2)) = m₀ :=
            Fin.ext (by simp only []; omega)
          rw [heq]; exact hm₀⟩
      let r := Nat.find hex
      obtain ⟨hr_lt, hr_z⟩ := Nat.find_spec hex
      have hr_pos : 0 < r := by
        by_contra h0
        have heq : (⟨d + 1 - r, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        rw [heq] at hr_z
        exact one_ne_zero (hzL.symm.trans hr_z)
      let k : Fin (d + 1) := ⟨d + 1 - r, by omega⟩
      have hk_next : z k.succ ≠ 0 := fun hz =>
        Nat.find_min hex (show r - 1 < r by omega)
          ⟨by omega, by
            have heq : (⟨d + 1 - (r - 1), by omega⟩ : Fin (d + 2)) = k.succ :=
              Fin.ext (by simp only [Fin.val_succ, k]; omega)
            rw [heq]; exact hz⟩
      have hmul := hstep k
      have hk_curr : z k.castSucc = 0 := hr_z
      rw [hk_curr, zero_mul] at hmul
      exact Finset.prod_eq_zero (Finset.mem_univ k)
        ((mul_eq_zero.mp hmul.symm).resolve_left hk_next)
    rw [hnum_zero, hden_zero]

/-- Lagrange interpolant of `vals : Fin (d + 2) → F` on the multiplicative subgroup
`{ω ^ k | k : Fin (d + 2)}`. -/
noncomputable def plookupInterp (d : ℕ) (ω : F) (vals : Fin (d + 2) → F) : Polynomial F :=
  Lagrange.interpolate Finset.univ (plookupNodes d ω) vals

/-- `plookupInterp d ω vals` agrees with `vals` on every subgroup point `ω ^ k`. -/
theorem eval_plookupInterp {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2))
    (vals : Fin (d + 2) → F) (k : Fin (d + 2)) :
    (plookupInterp d ω vals).eval (ω ^ k.1) = vals k :=
  Lagrange.eval_interpolate_at_node vals
    (plookupNodes_injective hω).injOn (Finset.mem_univ k)

/-- Degree bound `(plookupInterp d ω vals).natDegree ≤ d + 1`. -/
theorem natDegree_plookupInterp_le {d : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω (d + 2)) (vals : Fin (d + 2) → F) :
    (plookupInterp d ω vals).natDegree ≤ d + 1 := by
  unfold plookupInterp
  have h := Lagrange.degree_interpolate_le (s := Finset.univ) vals
    (plookupNodes_injective hω).injOn
  have hcard : (Finset.univ : Finset (Fin (d + 2))).card = d + 2 := by simp
  rw [hcard] at h
  exact Polynomial.natDegree_le_of_degree_le (by simpa using h)

/-- Subgroup identity (1): `L_0(X) * (Z(X) - 1)` (enforcing `Z(ω^0) = 1`). -/
noncomputable def plookupIdentity₁ (d : ℕ) (ω : F) (zPoly : Polynomial F) : Polynomial F :=
  Lagrange.basis Finset.univ (plookupNodes d ω) 0 * (zPoly - 1)

/-- Subgroup identity (2): `(X - ω^{d+1})` times the grand-product transition discrepancy
(enforcing `Z(ω^k) * num_k = Z(ω^{k+1}) * den_k` for all `k : Fin (d + 1)`). -/
noncomputable def plookupIdentity₂ (d : ℕ) (ω β γ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F) : Polynomial F :=
  let shiftX : Polynomial F := Polynomial.C ω * Polynomial.X
  (Polynomial.X - Polynomial.C (ω ^ (d + 1))) *
    (zPoly * Polynomial.C (1 + β) * (Polynomial.C γ + fPoly) *
        (Polynomial.C (γ * (1 + β)) + tPoly + Polynomial.C β * tPoly.comp shiftX) -
      zPoly.comp shiftX *
        (Polynomial.C (γ * (1 + β)) + h₁Poly + Polynomial.C β * h₁Poly.comp shiftX) *
        (Polynomial.C (γ * (1 + β)) + h₂Poly + Polynomial.C β * h₂Poly.comp shiftX))

/-- Subgroup identity (3): `L_{last}(X) * (h₁(X) - h₂(ω X))` (enforcing `h₁(ω^{d+1}) = h₂(1)`). -/
noncomputable def plookupIdentity₃ (d : ℕ) (ω : F) (h₁Poly h₂Poly : Polynomial F) : Polynomial F :=
  Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) *
    (h₁Poly - h₂Poly.comp (Polynomial.C ω * Polynomial.X))

/-- Subgroup identity (4): `L_{last}(X) * (Z(X) - 1)` (enforcing `Z(ω^{d+1}) = 1`). -/
noncomputable def plookupIdentity₄ (d : ℕ) (ω : F) (zPoly : Polynomial F) : Polynomial F :=
  Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) * (zPoly - 1)

/-- Combined Plookup subgroup polynomial aggregated with powers of challenge `v : F`. -/
noncomputable def plookupAggPoly (d : ℕ) (ω β γ v : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F) : Polynomial F :=
  plookupIdentity₁ d ω zPoly +
    Polynomial.C v * plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly +
    Polynomial.C (v ^ 2) * plookupIdentity₃ d ω h₁Poly h₂Poly +
    Polynomial.C (v ^ 3) * plookupIdentity₄ d ω zPoly

/-- Pointwise evaluation formula for `plookupAggPoly`. -/
theorem eval_plookupAggPoly (d : ℕ) (ω β γ v ζ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F) :
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
      (Lagrange.basis Finset.univ (plookupNodes d ω) 0).eval ζ * (zPoly.eval ζ - 1) +
        v * ((ζ - ω ^ (d + 1)) *
          (zPoly.eval ζ * (1 + β) * (γ + fPoly.eval ζ) *
              (γ * (1 + β) + tPoly.eval ζ + β * tPoly.eval (ω * ζ)) -
            zPoly.eval (ω * ζ) *
              (γ * (1 + β) + h₁Poly.eval ζ + β * h₁Poly.eval (ω * ζ)) *
              (γ * (1 + β) + h₂Poly.eval ζ + β * h₂Poly.eval (ω * ζ)))) +
        v ^ 2 * ((Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1))).eval ζ *
          (h₁Poly.eval ζ - h₂Poly.eval (ω * ζ))) +
        v ^ 3 * ((Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1))).eval ζ *
          (zPoly.eval ζ - 1)) := by
  simp only [plookupAggPoly, plookupIdentity₁, plookupIdentity₂, plookupIdentity₃,
    plookupIdentity₄, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_comp]

/-- Quotient polynomial `plookupAggPoly /ₘ (X ^ (d + 2) - 1)` for the subgroup IOP. -/
noncomputable def plookupQuotPoly (d : ℕ) (ω β γ v : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F) : Polynomial F :=
  plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly /ₘ (Polynomial.X ^ (d + 2) - 1)

/-- The Plookup polynomial IOP subgroup check: all four Plookup identities are divisible by the
subgroup vanishing polynomial `X ^ (d + 2) - 1`. -/
def PlookupSubgroupCheck (d : ℕ) (ω β γ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F) : Prop :=
  (Polynomial.X ^ (d + 2) - 1 ∣ plookupIdentity₁ d ω zPoly) ∧
    (Polynomial.X ^ (d + 2) - 1 ∣ plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) ∧
    (Polynomial.X ^ (d + 2) - 1 ∣ plookupIdentity₃ d ω h₁Poly h₂Poly) ∧
    (Polynomial.X ^ (d + 2) - 1 ∣ plookupIdentity₄ d ω zPoly)

private theorem dvd_X_pow_sub_one_iff_eval_zero {d : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω (d + 2)) (P : Polynomial F) :
    (Polynomial.X ^ (d + 2) - 1 ∣ P) ↔ ∀ k : Fin (d + 2), P.eval (ω ^ k.1) = 0 := by
  classical
  rw [← vanishingPoly_plookupSubgroup hω]
  constructor
  · rintro ⟨q, rfl⟩ k
    rw [eval_mul]
    have hmem : ω ^ k.1 ∈ plookupSubgroup d ω :=
      Finset.mem_image_of_mem (plookupNodes d ω) (Finset.mem_univ k)
    rw [KZG.eval_vanishingPoly_eq_zero_of_mem hmem, zero_mul]
  · intro hk
    refine KZG.vanishingPoly_dvd_of_eval_eq_zero fun z hz => ?_
    simp only [plookupSubgroup, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨k, rfl⟩ := hz
    exact hk k

private theorem natDegree_comp_C_mul_X_le (ω : F) (p : Polynomial F) :
    (p.comp (Polynomial.C ω * Polynomial.X)).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_comp_le.trans ?_
  have hdeg : (Polynomial.C ω * Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by simp)
  exact (Nat.mul_le_mul_left _ hdeg).trans (by simp)

private theorem natDegree_pairLin_le {d : ℕ} (ω β γ : F) {p : Polynomial F}
    (hp : p.natDegree ≤ d + 1) :
    (Polynomial.C (γ * (1 + β)) + p +
      Polynomial.C β * p.comp (Polynomial.C ω * Polynomial.X)).natDegree ≤ d + 1 := by
  have hp' : (p.comp (Polynomial.C ω * Polynomial.X)).natDegree ≤ d + 1 :=
    (natDegree_comp_C_mul_X_le ω p).trans hp
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C _).le.trans (Nat.zero_le _)) hp)
  · exact Polynomial.natDegree_mul_le.trans (by simpa using hp')

/-- Degree bound for the aggregated subgroup polynomial when each witness polynomial has degree
at most `d + 1`: `(plookupAggPoly ...).natDegree ≤ 3 * d + 4`. -/
theorem natDegree_plookupAggPoly_le {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) (β γ v : F)
    {fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F}
    (hf : fPoly.natDegree ≤ d + 1) (ht : tPoly.natDegree ≤ d + 1)
    (hh₁ : h₁Poly.natDegree ≤ d + 1) (hh₂ : h₂Poly.natDegree ≤ d + 1)
    (hz : zPoly.natDegree ≤ d + 1) :
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ 3 * d + 4 := by
  have hbasis : ∀ j : Fin (d + 2),
      (Lagrange.basis Finset.univ (plookupNodes d ω) j).natDegree ≤ d + 1 := fun j => by
    have hd := Lagrange.degree_basis (plookupNodes_injective hω).injOn (Finset.mem_univ j)
    have hcard : (Finset.univ : Finset (Fin (d + 2))).card = d + 2 := by simp
    rw [hcard] at hd
    exact Polynomial.natDegree_le_of_degree_le (by simpa using hd.le)
  have hzSub : (zPoly - 1).natDegree ≤ d + 1 :=
    (Polynomial.natDegree_sub_le zPoly 1).trans (max_le hz (by simp))
  have hd1 : (plookupIdentity₁ d ω zPoly).natDegree ≤ 3 * d + 4 :=
    Polynomial.natDegree_mul_le.trans (by have := hbasis 0; omega)
  have hd2 : (plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ 3 * d + 4 := by
    unfold plookupIdentity₂
    have hX : (Polynomial.X - Polynomial.C (ω ^ (d + 1))).natDegree ≤ 1 :=
      (Polynomial.natDegree_X_sub_C _).le
    have ht1 : (zPoly * Polynomial.C (1 + β) * (Polynomial.C γ + fPoly) *
        (Polynomial.C (γ * (1 + β)) + tPoly +
          Polynomial.C β * tPoly.comp (Polynomial.C ω * Polynomial.X))).natDegree ≤
        3 * (d + 1) := by
      have ha : (zPoly * Polynomial.C (1 + β)).natDegree ≤ d + 1 :=
        Polynomial.natDegree_mul_le.trans (by simpa using hz)
      have hb : (Polynomial.C γ + fPoly).natDegree ≤ d + 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) hf)
      have hc := natDegree_pairLin_le ω β γ ht
      have hab : (zPoly * Polynomial.C (1 + β) * (Polynomial.C γ + fPoly)).natDegree ≤
          (d + 1) + (d + 1) := Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have ht2 : (zPoly.comp (Polynomial.C ω * Polynomial.X) *
        (Polynomial.C (γ * (1 + β)) + h₁Poly +
          Polynomial.C β * h₁Poly.comp (Polynomial.C ω * Polynomial.X)) *
        (Polynomial.C (γ * (1 + β)) + h₂Poly +
          Polynomial.C β * h₂Poly.comp (Polynomial.C ω * Polynomial.X))).natDegree ≤
        3 * (d + 1) := by
      have ha : (zPoly.comp (Polynomial.C ω * Polynomial.X)).natDegree ≤ d + 1 :=
        (natDegree_comp_C_mul_X_le ω zPoly).trans hz
      have hb := natDegree_pairLin_le ω β γ hh₁
      have hc := natDegree_pairLin_le ω β γ hh₂
      have hab : (zPoly.comp (Polynomial.C ω * Polynomial.X) *
          (Polynomial.C (γ * (1 + β)) + h₁Poly +
            Polynomial.C β * h₁Poly.comp (Polynomial.C ω * Polynomial.X))).natDegree ≤
          (d + 1) + (d + 1) := Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hdiff := (Polynomial.natDegree_sub_le _ _).trans (max_le ht1 ht2)
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hd3 : (plookupIdentity₃ d ω h₁Poly h₂Poly).natDegree ≤ 3 * d + 4 := by
    have hh₂' := (natDegree_comp_C_mul_X_le ω h₂Poly).trans hh₂
    have hsub := (Polynomial.natDegree_sub_le h₁Poly _).trans (max_le hh₁ hh₂')
    exact Polynomial.natDegree_mul_le.trans (by have := hbasis (Fin.last (d + 1)); omega)
  have hd4 : (plookupIdentity₄ d ω zPoly).natDegree ≤ 3 * d + 4 :=
    Polynomial.natDegree_mul_le.trans (by have := hbasis (Fin.last (d + 1)); omega)
  unfold plookupAggPoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le hd1 (Polynomial.natDegree_mul_le.trans (by simpa using hd2)))
    · exact Polynomial.natDegree_mul_le.trans (by simpa using hd3)
  · exact Polynomial.natDegree_mul_le.trans (by simpa using hd4)

/-- Degree bound for the subgroup quotient polynomial: `(plookupQuotPoly ...).natDegree ≤ 2 * d + 2`
whenever each witness polynomial has degree at most `d + 1`. -/
theorem natDegree_plookupQuotPoly_le {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) (β γ v : F)
    {fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F}
    (hf : fPoly.natDegree ≤ d + 1) (ht : tPoly.natDegree ≤ d + 1)
    (hh₁ : h₁Poly.natDegree ≤ d + 1) (hh₂ : h₂Poly.natDegree ≤ d + 1)
    (hz : zPoly.natDegree ≤ d + 1) :
    (plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ 2 * d + 2 := by
  unfold plookupQuotPoly
  rw [Polynomial.natDegree_divByMonic _ (monic_X_pow_sub_one d), natDegree_X_pow_sub_one]
  have hagg := natDegree_plookupAggPoly_le hω β γ v hf ht hh₁ hh₂ hz
  omega

/-- Exact divisibility identity for `plookupQuotPoly` whenever `PlookupSubgroupCheck` holds. -/
theorem plookupQuotPoly_mul_vanishing {d : ℕ} {ω β γ v : F}
    {fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F}
    (hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly * (Polynomial.X ^ (d + 2) - 1) =
      plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly := by
  rcases hchk with ⟨h1, h2, h3, h4⟩
  have hdvd : Polynomial.X ^ (d + 2) - 1 ∣
      plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly :=
    dvd_add (dvd_add (dvd_add h1 (dvd_mul_of_dvd_right h2 _))
      (dvd_mul_of_dvd_right h3 _)) (dvd_mul_of_dvd_right h4 _)
  have hmod : plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly %ₘ
      (Polynomial.X ^ (d + 2) - 1) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one d)).mpr hdvd
  have hdiv := Polynomial.modByMonic_add_div
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly) (Polynomial.X ^ (d + 2) - 1)
  rw [hmod, zero_add, mul_comm] at hdiv
  exact hdiv

/-- **Headline Theorem 2a (Plookup Subgroup Polynomial IOP Completeness)**: whenever every entry of
`f : Fin (d + 1) → F` lies in `Set.range t` (for `t : Fin (d + 2) → F`) and `ω` is a primitive
`(d + 2)`-th root of unity, there exists a merged sorted vector `s : Fin ((d + 1) + d + 2) → F`
whose Lagrange-interpolated polynomials and grand-product accumulator `Z` satisfy all four Plookup
subgroup identities and exact quotient divisibility for all `(β, γ, v)` with nonzero
denominators. -/
theorem plookupIOP_complete {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2))
    {f : Fin (d + 1) → F} {t : Fin (d + 2) → F} (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) :
    ∃ s : Fin ((d + 1) + d + 2) → F,
      ∀ (β γ v : F),
        (∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) →
        let fPoly := plookupInterp d ω (Fin.snoc f 0)
        let tPoly := plookupInterp d ω t
        let h₁Poly := plookupInterp d ω (plookupSplitH₁ s)
        let h₂Poly := plookupInterp d ω (plookupSplitH₂ s)
        let zPoly := plookupInterp d ω
          (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
        PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly ∧
          plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly *
            (Polynomial.X ^ (d + 2) - 1) =
          plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly := by
  obtain ⟨s, hs⟩ := exists_plookup_polyIdentity_of_subset hf
  refine ⟨s, fun β γ v hden => ?_⟩
  intro fPoly tPoly h₁Poly h₂Poly zPoly
  have hevalEq : plookupEvalLHS f t β γ = plookupEvalRHS s β γ := by
    rw [← eval₂_plookupLHS, ← eval₂_plookupRHS, hs]
  have hl_ne : ∀ (i k : Fin (d + 2)), i ≠ k →
      (Lagrange.basis Finset.univ (plookupNodes d ω) i).eval (ω ^ k.1) = 0 := fun i k hik =>
    Lagrange.eval_basis_of_ne (v := plookupNodes d ω) hik (Finset.mem_univ k)
  have hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dvd_X_pow_sub_one_iff_eval_zero hω]
      intro k
      unfold plookupIdentity₁
      rw [eval_mul, eval_sub, eval_one, eval_plookupInterp hω]
      by_cases hk : k = 0
      · subst hk; rw [plookupGrandProd_zero, sub_self, mul_zero]
      · rw [hl_ne 0 k (Ne.symm hk), zero_mul]
    · rw [dvd_X_pow_sub_one_iff_eval_zero hω]
      intro k
      unfold plookupIdentity₂
      simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_comp]
      by_cases hlast : k = Fin.last (d + 1)
      · subst hlast; simp
      · have hklt : k.1 < d + 1 := by
          have := k.2; have hne : k.1 ≠ d + 1 := fun h => hlast (Fin.ext h); omega
        let k' : Fin (d + 1) := ⟨k.1, hklt⟩
        have hk_eq : k = k'.castSucc := Fin.ext rfl
        have hshift : ω * ω ^ k.1 = ω ^ k'.succ.1 := by rw [← pow_succ', Fin.val_succ]
        rw [hshift, hk_eq]
        simp only [fPoly, tPoly, h₁Poly, h₂Poly, zPoly, eval_plookupInterp hω, Fin.snoc_castSucc]
        have hstep := plookupGrandProd_step f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ hden k'
        unfold plookupNum plookupDen at hstep
        have hzero :
            plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k'.castSucc *
                (1 + β) * (γ + f k') *
                (γ * (1 + β) + t k'.castSucc + β * t k'.succ) -
              plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k'.succ *
                (γ * (1 + β) + plookupSplitH₁ s k'.castSucc + β * plookupSplitH₁ s k'.succ) *
                (γ * (1 + β) + plookupSplitH₂ s k'.castSucc + β * plookupSplitH₂ s k'.succ) = 0 :=
          by linear_combination hstep
        rw [hzero, mul_zero]
    · rw [dvd_X_pow_sub_one_iff_eval_zero hω]
      intro k
      unfold plookupIdentity₃
      rw [eval_mul, eval_sub, eval_comp, eval_mul, eval_C, eval_X]
      by_cases hlast : k = Fin.last (d + 1)
      · subst hlast
        have hwrap : ω * ω ^ (Fin.last (d + 1) : Fin (d + 2)).1 = ω ^ (0 : Fin (d + 2)).1 := by
          simpa [← pow_succ'] using hω.pow_eq_one
        rw [hwrap]
        simp only [h₁Poly, h₂Poly, eval_plookupInterp hω, plookupSplitH₁_last_eq_H₂_zero,
          sub_self, mul_zero]
      · rw [hl_ne (Fin.last (d + 1)) k (Ne.symm hlast), zero_mul]
    · rw [dvd_X_pow_sub_one_iff_eval_zero hω]
      intro k
      unfold plookupIdentity₄
      rw [eval_mul, eval_sub, eval_one, eval_plookupInterp hω]
      by_cases hlast : k = Fin.last (d + 1)
      · subst hlast; rw [plookupGrandProd_last f t s β γ hevalEq hden, sub_self, mul_zero]
      · rw [hl_ne (Fin.last (d + 1)) k (Ne.symm hlast), zero_mul]
  exact ⟨hchk, plookupQuotPoly_mul_vanishing hchk⟩

/-- **Unconditional Subgroup IOP Grand-Product Soundness**: if ANY five polynomials
`(fPoly, tPoly, h₁Poly, h₂Poly, zPoly)` satisfy `PlookupSubgroupCheck d ω β γ`, then the
induced subgroup evaluation vectors satisfy
`plookupEvalLHS f_val t_val β γ = plookupEvalRHS s_val β γ` without needing any
nonzero-denominator assumption. -/
theorem plookupIOP_evalEq_of_subgroupCheck {d : ℕ} {ω β γ : F}
    (hω : IsPrimitiveRoot ω (d + 2)) {fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F}
    (hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    let fVal : Fin (d + 1) → F := fun k => fPoly.eval (ω ^ k.1)
    let tVal : Fin (d + 2) → F := fun k => tPoly.eval (ω ^ k.1)
    let h₁Val : Fin (d + 2) → F := fun k => h₁Poly.eval (ω ^ k.1)
    let h₂Val : Fin (d + 2) → F := fun k => h₂Poly.eval (ω ^ k.1)
    plookupEvalLHS fVal tVal β γ = plookupEvalRHS (plookupGlueS h₁Val h₂Val) β γ := by
  intro fVal tVal h₁Val h₂Val
  rcases hchk with ⟨h1, h2, h3, h4⟩
  rw [dvd_X_pow_sub_one_iff_eval_zero hω] at h1 h2 h3 h4
  have hl_self : ∀ j : Fin (d + 2),
      (Lagrange.basis Finset.univ (plookupNodes d ω) j).eval (ω ^ j.1) = 1 := fun j =>
    Lagrange.eval_basis_self (plookupNodes_injective hω).injOn (Finset.mem_univ j)
  have hz0 : zPoly.eval (ω ^ (0 : Fin (d + 2)).1) = 1 := by
    have h0 := h1 0
    simp only [plookupIdentity₁, eval_mul, eval_sub, eval_one, hl_self 0, one_mul,
      sub_eq_zero] at h0
    exact h0
  have hzL : zPoly.eval (ω ^ (Fin.last (d + 1) : Fin (d + 2)).1) = 1 := by
    have hL := h4 (Fin.last (d + 1))
    simp only [plookupIdentity₄, eval_mul, eval_sub, eval_one, hl_self (Fin.last (d + 1)),
      one_mul, sub_eq_zero] at hL
    exact hL
  have hoverlap : h₁Val (Fin.last (d + 1)) = h₂Val 0 := by
    have hL := h3 (Fin.last (d + 1))
    have hwrap : ω * ω ^ (Fin.last (d + 1) : Fin (d + 2)).1 = ω ^ (0 : Fin (d + 2)).1 := by
      simpa [← pow_succ'] using hω.pow_eq_one
    simp only [plookupIdentity₃, eval_mul, eval_sub, eval_comp, eval_C, eval_X,
      hl_self (Fin.last (d + 1)), one_mul, hwrap, sub_eq_zero] at hL
    exact hL
  have hstep : ∀ k : Fin (d + 1),
      zPoly.eval (ω ^ k.castSucc.1) * plookupNum fVal tVal β γ k =
        zPoly.eval (ω ^ k.succ.1) * plookupDen h₁Val h₂Val β γ k := by
    intro k
    have hk := h2 k.castSucc
    unfold plookupIdentity₂ at hk
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_comp] at hk
    have hne : ω ^ k.castSucc.1 - ω ^ (d + 1) ≠ 0 := by
      intro h0
      have h1 := hω.pow_inj k.castSucc.2 (by omega : d + 1 < d + 2) (sub_eq_zero.mp h0)
      exact Nat.ne_of_lt k.2 (by simpa [Fin.val_castSucc] using h1)
    have hzero := (mul_eq_zero.mp hk).resolve_left hne
    have hshift : ω * ω ^ k.castSucc.1 = ω ^ k.succ.1 := by
      rw [← pow_succ', Fin.val_castSucc, Fin.val_succ]
    rw [hshift] at hzero
    unfold plookupNum plookupDen
    dsimp only [fVal, tVal, h₁Val, h₂Val]
    change zPoly.eval (ω ^ k.1) * ((1 + β) * (γ + fPoly.eval (ω ^ k.1)) *
        (γ * (1 + β) + tPoly.eval (ω ^ k.1) + β * tPoly.eval (ω ^ k.succ.1))) =
      zPoly.eval (ω ^ k.succ.1) * ((γ * (1 + β) + h₁Poly.eval (ω ^ k.1) +
          β * h₁Poly.eval (ω ^ k.succ.1)) *
        (γ * (1 + β) + h₂Poly.eval (ω ^ k.1) + β * h₂Poly.eval (ω ^ k.succ.1)))
    have hzero' : zPoly.eval (ω ^ k.1) * (1 + β) * (γ + fPoly.eval (ω ^ k.1)) *
          (γ * (1 + β) + tPoly.eval (ω ^ k.1) + β * tPoly.eval (ω ^ k.succ.1)) -
        zPoly.eval (ω ^ k.succ.1) * (γ * (1 + β) + h₁Poly.eval (ω ^ k.1) +
            β * h₁Poly.eval (ω ^ k.succ.1)) *
          (γ * (1 + β) + h₂Poly.eval (ω ^ k.1) + β * h₂Poly.eval (ω ^ k.succ.1)) = 0 := hzero
    linear_combination hzero'
  rw [← prod_plookupNum_eq_evalLHS, ← prod_plookupDen_eq_evalRHS_glue hoverlap]
  exact prod_eq_of_grandProd_step (z := fun m : Fin (d + 2) => zPoly.eval (ω ^ m.1)) hz0 hzL hstep

/-- **Subgroup aggregation soundness**: if `PlookupSubgroupCheck` fails (at least one of the four
identities does not vanish on `H`), then the random-power linear combination `plookupAggPoly` is
divisible by `X ^ (d + 2) - 1` with probability at most `3 / |F|` over uniform `v : F`. -/
theorem plookup_aggCheck_sound [Fintype F] {d : ℕ} {ω β γ : F}
    (hω : IsPrimitiveRoot ω (d + 2)) {fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F}
    (hbad : ¬ PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    ((PMF.uniformOfFintype F).toOuterMeasure
        {v : F | Polynomial.X ^ (d + 2) - 1 ∣
          plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly}).toReal ≤
      (3 : ℝ) / Fintype.card F := by
  have hex : ∃ k : Fin (d + 2),
      (plookupIdentity₁ d ω zPoly).eval (ω ^ k.1) ≠ 0 ∨
      (plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly).eval (ω ^ k.1) ≠ 0 ∨
      (plookupIdentity₃ d ω h₁Poly h₂Poly).eval (ω ^ k.1) ≠ 0 ∨
      (plookupIdentity₄ d ω zPoly).eval (ω ^ k.1) ≠ 0 := by
    by_contra h
    push Not at h
    exact hbad ⟨(dvd_X_pow_sub_one_iff_eval_zero hω _).mpr fun k => (h k).1,
      (dvd_X_pow_sub_one_iff_eval_zero hω _).mpr fun k => (h k).2.1,
      (dvd_X_pow_sub_one_iff_eval_zero hω _).mpr fun k => (h k).2.2.1,
      (dvd_X_pow_sub_one_iff_eval_zero hω _).mpr fun k => (h k).2.2.2⟩
  obtain ⟨k, hk⟩ := hex
  let c0 := (plookupIdentity₁ d ω zPoly).eval (ω ^ k.1)
  let c1 := (plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly).eval (ω ^ k.1)
  let c2 := (plookupIdentity₃ d ω h₁Poly h₂Poly).eval (ω ^ k.1)
  let c3 := (plookupIdentity₄ d ω zPoly).eval (ω ^ k.1)
  let R : Polynomial F :=
    Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
      Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3
  have hR_ne : R ≠ 0 := by
    intro h0
    have hc : ∀ j, R.coeff j = 0 := fun j => by rw [h0, coeff_zero]
    rcases hk with h | h | h | h
    · exact h (by simpa [R, coeff_C, coeff_X] using hc 0)
    · exact h (by simpa [R, coeff_C, coeff_X] using hc 1)
    · exact h (by simpa [R, coeff_C, coeff_X] using hc 2)
    · exact h (by simpa [R, coeff_C, coeff_X] using hc 3)
  have hR_deg : R.natDegree ≤ 3 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
      · exact Polynomial.natDegree_mul_le.trans (by simp)
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hsub :
      {v : F | Polynomial.X ^ (d + 2) - 1 ∣
          plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly} ⊆
        {v : F | R.eval v = 0} := by
    intro v hv
    have hev := (dvd_X_pow_sub_one_iff_eval_zero hω _).mp hv k
    simp only [plookupAggPoly, eval_add, eval_mul, eval_C] at hev
    simp only [Set.mem_ofPred_eq, R, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    linear_combination hev
  have hbound : (PMF.uniformOfFintype F).toOuterMeasure {v : F | R.eval v = 0} ≤
      (3 : ℝ≥0∞) / Fintype.card F := by
    simpa using Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
      (p := R) (q := 0) (d := 3) hR_ne hR_deg (by simp) (S := {v : F | R.eval v = 0})
      (fun v hv => by simpa using hv)
  have hfin : ((3 : ℝ≥0∞) / Fintype.card F) ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa [ENNReal.toReal_div] using
    ENNReal.toReal_mono hfin (((PMF.uniformOfFintype F).toOuterMeasure.mono hsub).trans hbound)

/-- **Subgroup quotient-check soundness at a random point `ζ ~ Unif(F)`**: whenever
`plookupAggPoly ≠ qPoly * (X ^ (d + 2) - 1)` (in particular whenever `X ^ (d + 2) - 1` does not
divide `plookupAggPoly`), the evaluation check `plookupAggPoly(ζ) = qPoly(ζ) * (ζ ^ (d + 2) - 1)`
holds with probability at most `maxDeg / |F|`. -/
theorem plookup_quotientCheck_sound [Fintype F] {d maxDeg : ℕ}
    {ω β γ v : F} {fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial F}
    (hne : plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly ≠
      qPoly * (Polynomial.X ^ (d + 2) - 1))
    (hdegL : (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ maxDeg)
    (hdegR : (qPoly * (Polynomial.X ^ (d + 2) - 1)).natDegree ≤ maxDeg) :
    ((PMF.uniformOfFintype F).toOuterMeasure
        {ζ : F | (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
          qPoly.eval ζ * (ζ ^ (d + 2) - 1)}).toReal ≤
      (maxDeg : ℝ) / Fintype.card F := by
  have hbound := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
    (p := plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly)
    (q := qPoly * (Polynomial.X ^ (d + 2) - 1)) (d := maxDeg) hne hdegL hdegR
    (S := {ζ : F | (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
      qPoly.eval ζ * (ζ ^ (d + 2) - 1)})
    (fun ζ hζ => by simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using hζ)
  have hfin : ((maxDeg : ℝ≥0∞) / Fintype.card F) ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa [ENNReal.toReal_div] using ENNReal.toReal_mono hfin hbound

end SubgroupIOP

/-! ## Concrete Non-Vacuity Witness (Layers 1 and 2 over `ZMod 7`) -/

section ConcreteLookupWitness

/-- Concrete Layer 1 & Layer 2 non-vacuity witness over `ZMod 7` with `d = 1`, primitive 3rd root
of unity `ω = 2`, table `t = ![1, 3, 5]`, valid witness `f = ![3, 1]`, merged vector
`s = ![1, 1, 3, 3, 5]`, and invalid witness `fBad = ![2, 1]`: jointly certifies
`plookup_polyIdentity_iff`, `plookupIOP_complete`, and `plookup_schwartzZippel_sound`. -/
example :
    let t : Fin 3 → ZMod 7 := ![1, 3, 5]
    let f : Fin 2 → ZMod 7 := ![3, 1]
    let s : Fin 5 → ZMod 7 := ![1, 1, 3, 3, 5]
    let fBad : Fin 2 → ZMod 7 := ![2, 1]
    IsPrimitiveRoot (2 : ZMod 7) 3 ∧
      plookupLHS f t = plookupRHS (n := 2) (d := 1) s ∧
      (∀ i : Fin 2, f i ∈ Set.range t) ∧
      ((PMF.uniformOfFintype (ZMod 7 × ZMod 7)).toOuterMeasure
          {p : ZMod 7 × ZMod 7 |
            plookupEvalLHS fBad t p.1 p.2 = plookupEvalRHS (n := 2) (d := 1) s p.1 p.2}).toReal ≤
        (2 * (2 + 1 + 1) : ℝ) / Fintype.card (ZMod 7) ∧
      (∃ s' : Fin 5 → ZMod 7,
        ∀ β γ : ZMod 7,
          (∀ k : Fin 2, plookupDen (plookupSplitH₁ s') (plookupSplitH₂ s') β γ k ≠ 0) →
          PlookupSubgroupCheck 1 (2 : ZMod 7) β γ
            (plookupInterp 1 2 (Fin.snoc f 0))
            (plookupInterp 1 2 t)
            (plookupInterp 1 2 (plookupSplitH₁ s'))
            (plookupInterp 1 2 (plookupSplitH₂ s'))
            (plookupInterp 1 2
              (plookupGrandProd f t (plookupSplitH₁ s') (plookupSplitH₂ s') β γ))) := by
  intro t f s fBad
  have hω : IsPrimitiveRoot (2 : ZMod 7) 3 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l <;> decide
  have hf : ∀ i : Fin 2, f i ∈ Set.range t := fun i => by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hid : plookupLHS f t = plookupRHS (n := 2) (d := 1) s := by
    rw [plookupLHS_eq_prod_pairPoly, plookupRHS]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, f, t, s,
      Fin.castSucc_zero, Fin.castSucc_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  have hbad : ∃ i : Fin 2, fBad i ∉ Set.range t := ⟨0, by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)⟩
  obtain ⟨s', hs'⟩ := plookupIOP_complete hω hf
  exact ⟨hω, hid, hf, by simpa using plookup_schwartzZippel_sound hbad s,
    ⟨s', fun β γ hden => (hs' β γ 0 hden).1⟩⟩

end ConcreteLookupWitness

end PaperLib.InformationTheory.Cryptography.LookupArgument
