module

public import PaperLib.ModelTheory.ValuedField.HenselianImmediateKaplansky.HenselNewtonLift
public import PaperLib.ModelTheory.ValuedField.HenselianImmediateKaplansky.SwissCheeseDecomposition

import PaperLib.ModelTheory.Algebra.ModelCompleteness
import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
import PaperLib.ModelTheory.Saturation.GeneratedSubstructure
import PaperLib.ModelTheory.Saturation.KappaOneStep
import PaperLib.RingTheory.Henselian.Valuation
import PaperLib.RingTheory.Valuation.MinimalPair
import PaperLib.RingTheory.Valuation.RatFuncMonomial
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Robinson Quantifier Elimination, Completeness of `ACVF_{p,q}`, and Definable Swiss Cheeses

This module proves Robinson's quantifier elimination theorem for the theory `ACVF` of
algebraically closed nontrivially valued fields, completeness of the characteristic completions
`ACVF_{p,q}`, and Holly's characterization of one-variable definable sets as finite unions of
Swiss cheeses under standard Lean axioms:

1. **Quantifier elimination (`robinson_acvf_quantifierElim`)**: substructure embeddings between
   models of `ACVF` extend to generated algebraically closed subfields via fraction-ring lifting
   and normal-extension valuation-ring alignment, and one-step ball-type extensions are realized in
   `κ`-saturated elementary extensions.
2. **Completeness of `ACVF_{p,q}` (`robinson_acvf_complete_char`)**: satisfiability in all three
   characteristic pairs `(0, 0)`, `(0, q)`, and `(p, p)`, together with isomorphism of the prime
   substructures, implies completeness by quantifier elimination.
3. **Swiss-cheese definability (`robinson_acvf_swissCheese_definable`,
   `robinson_acvf_swissCheese_quantifierElim`)**: every `1`-variable definable subset of a model
   `(K, O) ⊨ ACVF` is a finite union of Swiss cheeses, and conversely every finite union of Swiss
   cheeses is `acvfLang`-definable.

## Main declarations

- `ModelTheory.MorleyKPTValued.robinson_acvf_quantifierElim`: Robinson quantifier elimination for
  `acvfTheory`.
- `ModelTheory.MorleyKPTValued.robinson_acvf_complete_char`: completeness of `acvfTheoryChar p q`.
- `ModelTheory.MorleyKPTValued.robinson_acvf_swissCheese_definable`: Swiss-cheese
  characterization of one-variable definable sets in `ACVF`.
- `ModelTheory.MorleyKPTValued.robinson_acvf_swissCheese_quantifierElim`: combined QE,
  completeness of `ACVF_{p,q}`, and Swiss-cheese definability.
- `ModelTheory.MorleyKPTValued.acvf_henselian_newtonLift_and_qe`: unifying Henselianity,
  Hensel–Newton root lifting, Robinson QE, completeness, and Swiss-cheese definability.
-/

public section

namespace ModelTheory.MorleyKPTValued

open Polynomial FirstOrder
open FirstOrder.Language FirstOrder.Language.Structure

section ACVFQuantifierElimination

private def acvfSubring {M : Type*} [Field M] [FirstOrder.Ring.CompatibleRing M]
    [acvfLang.Structure M]
    (hfM : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → M),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (S : acvfLang.Substructure M) : Subring M where
  carrier := (S : Set M)
  zero_mem' := by
    rw [← FirstOrder.Ring.CompatibleRing.funMap_zero (R := M) Fin.elim0, ← hfM]
    exact S.fun_mem (Sum.inl FirstOrder.Ring.zeroFunc) Fin.elim0 fun i ↦ i.elim0
  one_mem' := by
    rw [← FirstOrder.Ring.CompatibleRing.funMap_one (R := M) Fin.elim0, ← hfM]
    exact S.fun_mem (Sum.inl FirstOrder.Ring.oneFunc) Fin.elim0 fun i ↦ i.elim0
  add_mem' {x y} hx hy := by
    have h := FirstOrder.Ring.CompatibleRing.funMap_add (R := M) ![x, y]; dsimp at h
    rw [← h, ← hfM]
    exact S.fun_mem (Sum.inl FirstOrder.Ring.addFunc) ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
  mul_mem' {x y} hx hy := by
    have h := FirstOrder.Ring.CompatibleRing.funMap_mul (R := M) ![x, y]; dsimp at h
    rw [← h, ← hfM]
    exact S.fun_mem (Sum.inl FirstOrder.Ring.mulFunc) ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
  neg_mem' {x} hx := by
    have h := FirstOrder.Ring.CompatibleRing.funMap_neg (R := M) ![x]; dsimp at h
    rw [← h, ← hfM]
    exact S.fun_mem (Sum.inl FirstOrder.Ring.negFunc) ![x] (Fin.forall_fin_one.mpr hx)

private def acvfSubEmbRingHom {M N : Type*} [Field M] [Field N]
    [FirstOrder.Ring.CompatibleRing M] [FirstOrder.Ring.CompatibleRing N]
    [acvfLang.Structure M] [acvfLang.Structure N]
    (hfM : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → M),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (hfN : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → N),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    {S : acvfLang.Substructure M} (fS : S ↪[acvfLang] N) : acvfSubring hfM S →+* N where
  toFun x := fS ⟨x.1, x.2⟩
  map_zero' := by
    have h0 : (⟨0, (acvfSubring hfM S).zero_mem⟩ : S) =
        funMap (L := acvfLang) (Sum.inl FirstOrder.Ring.zeroFunc) Fin.elim0 := Subtype.ext (by
      change (0 : M) = funMap (L := acvfLang) (Sum.inl FirstOrder.Ring.zeroFunc)
        (fun i : Fin 0 ↦ ((Fin.elim0 i : S) : M))
      rw [hfM, FirstOrder.Ring.CompatibleRing.funMap_zero])
    have hm := fS.map_fun (Sum.inl FirstOrder.Ring.zeroFunc : acvfLang.Functions 0) Fin.elim0
    change fS ⟨0, _⟩ = 0; rw [h0, hm, hfN]; exact FirstOrder.Ring.CompatibleRing.funMap_zero _
  map_one' := by
    have h1 : (⟨1, (acvfSubring hfM S).one_mem⟩ : S) =
        funMap (L := acvfLang) (Sum.inl FirstOrder.Ring.oneFunc) Fin.elim0 := Subtype.ext (by
      change (1 : M) = funMap (L := acvfLang) (Sum.inl FirstOrder.Ring.oneFunc)
        (fun i : Fin 0 ↦ ((Fin.elim0 i : S) : M))
      rw [hfM, FirstOrder.Ring.CompatibleRing.funMap_one])
    have hm := fS.map_fun (Sum.inl FirstOrder.Ring.oneFunc : acvfLang.Functions 0) Fin.elim0
    change fS ⟨1, _⟩ = 1; rw [h1, hm, hfN]; exact FirstOrder.Ring.CompatibleRing.funMap_one _
  map_add' x y := by
    let xs : Fin 2 → S := ![⟨x.1, x.2⟩, ⟨y.1, y.2⟩]
    have ha : (⟨x.1 + y.1, (acvfSubring hfM S).add_mem x.2 y.2⟩ : S) =
        funMap (L := acvfLang) (Sum.inl FirstOrder.Ring.addFunc) xs := Subtype.ext (by
      change x.1 + y.1 = funMap (L := acvfLang) (Sum.inl FirstOrder.Ring.addFunc)
        (fun i ↦ ((xs i : S) : M))
      rw [hfM, FirstOrder.Ring.CompatibleRing.funMap_add]; rfl)
    have hm := fS.map_fun (Sum.inl FirstOrder.Ring.addFunc : acvfLang.Functions 2) xs
    change fS ⟨x.1 + y.1, _⟩ = fS ⟨x.1, x.2⟩ + fS ⟨y.1, y.2⟩
    rw [ha, hm, hfN, FirstOrder.Ring.CompatibleRing.funMap_add]; rfl
  map_mul' x y := by
    let xs : Fin 2 → S := ![⟨x.1, x.2⟩, ⟨y.1, y.2⟩]
    have hm' : (⟨x.1 * y.1, (acvfSubring hfM S).mul_mem x.2 y.2⟩ : S) =
        funMap (L := acvfLang) (Sum.inl FirstOrder.Ring.mulFunc) xs := Subtype.ext (by
      change x.1 * y.1 = funMap (L := acvfLang) (Sum.inl FirstOrder.Ring.mulFunc)
        (fun i ↦ ((xs i : S) : M))
      rw [hfM, FirstOrder.Ring.CompatibleRing.funMap_mul]; rfl)
    have hm := fS.map_fun (Sum.inl FirstOrder.Ring.mulFunc : acvfLang.Functions 2) xs
    change fS ⟨x.1 * y.1, _⟩ = fS ⟨x.1, x.2⟩ * fS ⟨y.1, y.2⟩
    rw [hm', hm, hfN, FirstOrder.Ring.CompatibleRing.funMap_mul]; rfl

private noncomputable def acvfEmbRingHom {M N : Type*} [Field M] [Field N]
    [FirstOrder.Ring.CompatibleRing M] [FirstOrder.Ring.CompatibleRing N]
    [acvfLang.Structure M] [acvfLang.Structure N]
    (hfM : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → M),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (hfN : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → N),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (e : M ↪[acvfLang] N) : M →+* N :=
  (FirstOrder.Language.ringEmbeddingEquiv M N
    { toEmbedding := e.toEmbedding
      map_fun' := fun g xs ↦ by
        let g' : FirstOrder.ringFunc _ := g
        change e (funMap (L := Language.ring) g' xs) = _
        rw [← hfM g' xs, e.map_fun (Sum.inl g') xs, hfN g' _]; rfl }).1

private theorem acvf_extend_to_algClosed {M N : Type} [Field M] [Field N]
    [IsAlgClosed M] [IsAlgClosed N]
    [FirstOrder.Ring.CompatibleRing M] [FirstOrder.Ring.CompatibleRing N]
    [acvfLang.Structure M] [acvfLang.Structure N]
    (hfM : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → M),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (hfN : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → N),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (O_M : ValuationSubring M) (O_N : ValuationSubring N)
    (hO_M : ∀ x y : M, RelMap acvfDivRelSym ![x, y] ↔ O_M.valuation x ≤ O_M.valuation y)
    (hO_N : ∀ x y : N, RelMap acvfDivRelSym ![x, y] ↔ O_N.valuation x ≤ O_N.valuation y)
    {I : Type} (a₁ : I → M) (a₂ : I → N) (hQF : acvfLang.QFEquivalentOnTuples a₁ a₂) :
    ∃ (F : Subfield M) (_ : IsAlgClosed F) (φ : F →+* N),
      (∀ i, ∃ h : a₁ i ∈ F, φ ⟨a₁ i, h⟩ = a₂ i) ∧ O_N.comap φ = O_M.comap F.subtype := by
  let S := Substructure.closure acvfLang (Set.range a₁)
  let fS : S ↪[acvfLang] N := (Substructure.subtype _).comp hQF.closureRangeEquiv.toEmbedding
  let A : Subring M := acvfSubring hfM S
  let f₀ : A →+* N := acvfSubEmbRingHom hfM hfN fS
  have hf₀_inj : Function.Injective f₀ :=
    fun _ _ h ↦ Subtype.ext (congrArg Subtype.val (fS.injective h))
  have hf₀_div : ∀ x y : A,
      O_N.valuation (f₀ x) ≤ O_N.valuation (f₀ y) ↔
        O_M.valuation (x : M) ≤ O_M.valuation (y : M) := fun x y ↦ by
    let xs : Fin 2 → S := ![⟨x.1, x.2⟩, ⟨y.1, y.2⟩]
    rw [← hO_N, ← hO_M]; have hr := fS.map_rel acvfDivRelSym xs
    change RelMap (M := N) acvfDivRelSym (⇑fS ∘ xs) ↔
      RelMap (M := M) acvfDivRelSym (S.subtype ∘ xs) at hr
    rw [show (⇑fS ∘ xs) = ![f₀ x, f₀ y] by ext i; fin_cases i <;> rfl,
      show (S.subtype ∘ xs) = ![x.1, y.1] by ext i; fin_cases i <;> rfl] at hr
    exact hr
  have hAinj : Function.Injective A.subtype := fun _ _ h ↦ Subtype.ext h
  let ιM : FractionRing A →+* M := IsFractionRing.lift hAinj
  let ιN : FractionRing A →+* N := IsFractionRing.lift hf₀_inj
  let K₀ : Subfield M := ιM.fieldRange
  let f₁ : K₀ →+* N := ιN.comp ιM.rangeRestrictFieldEquiv.symm.toRingHom
  have hf₁_A : ∀ x : A, ∃ hx : (x : M) ∈ K₀, f₁ ⟨x, hx⟩ = f₀ x := fun x ↦ by
    refine ⟨⟨algebraMap A (FractionRing A) x, IsFractionRing.lift_algebraMap hAinj x⟩, ?_⟩
    have heq : ιM.rangeRestrictFieldEquiv (algebraMap A (FractionRing A) x) =
        ⟨(x : M), ⟨algebraMap A (FractionRing A) x, IsFractionRing.lift_algebraMap hAinj x⟩⟩ :=
      Subtype.ext (IsFractionRing.lift_algebraMap hAinj x)
    change ιN (ιM.rangeRestrictFieldEquiv.symm _) = f₀ x; rw [← heq, RingEquiv.symm_apply_apply]
    exact IsFractionRing.lift_algebraMap _ x
  have hf₁_comap : O_N.comap f₁ = O_M.comap K₀.subtype := by
    ext ⟨z, q, rfl⟩; obtain ⟨⟨x, y⟩, hqy⟩ := IsLocalization.surj (nonZeroDivisors A) q
    have hy0 : (y : A) ≠ 0 := nonZeroDivisors.ne_zero y.2
    have hyM : ((y : A) : M) ≠ 0 := Subtype.coe_injective.ne hy0
    have hyN : f₀ y ≠ 0 := fun h ↦ hy0 (hf₀_inj (h.trans (map_zero f₀).symm))
    have hqM : ιM q = (x : M) / (y : M) := eq_div_of_mul_eq hyM (by
      have h := congrArg ιM hqy; dsimp only [ιM] at h
      rwa [map_mul, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at h)
    have hqN : f₁ ⟨ιM q, ⟨q, rfl⟩⟩ = f₀ x / f₀ y := by
      have h1 : ιM.rangeRestrictFieldEquiv.symm ⟨ιM q, ⟨q, rfl⟩⟩ = q :=
        ιM.rangeRestrictFieldEquiv.injective (Subtype.ext (by simp))
      change ιN (ιM.rangeRestrictFieldEquiv.symm _) = _; rw [h1]
      exact eq_div_of_mul_eq hyN (by
        have h := congrArg ιN hqy; dsimp only [ιN] at h
        rwa [map_mul, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at h)
    change f₁ ⟨ιM q, ⟨q, rfl⟩⟩ ∈ O_N ↔ ιM q ∈ O_M
    rw [hqN, hqM, ← val_le_iff_div_mem O_N _ hyN,
      ← val_le_iff_div_mem O_M _ hyM, hf₀_div]
  let F_int : IntermediateField K₀ M := algebraicClosure K₀ M
  let F : Subfield M := F_int.toSubfield
  have hFac : IsAlgClosed F := IsAlgClosed.of_exists_root F fun p _ hirr ↦ by
    let eF : F ≃+* F_int :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have hdeg : ((p.map eF.toRingHom).map (algebraMap F_int M)).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap F_int M).injective,
        Polynomial.degree_map_eq_of_injective eF.injective]
      exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root ((p.map eF.toRingHom).map (algebraMap F_int M)) hdeg
    have hralg : IsAlgebraic F_int r := ⟨p.map eF.toRingHom,
      Polynomial.map_ne_zero hirr.ne_zero, by simpa [Polynomial.aeval_def,
        Polynomial.eval_map] using hr⟩
    refine ⟨eF.symm ⟨r, mem_algebraicClosure_iff.mpr (hralg.restrictScalars K₀)⟩, eF.injective ?_⟩
    change eF.toRingHom (p.eval _) = eF.toRingHom 0; rw [← Polynomial.eval_map_apply, map_zero]
    exact (algebraMap F_int M).injective (by rw [← Polynomial.eval_map_apply, map_zero]; exact hr)
  have _ : Algebra.IsAlgebraic K₀ F_int := algebraicClosure.isAlgebraic K₀ M
  have _ : Normal K₀ F_int :=
    ⟨fun x ↦ Splits.algebraicClosure M (IsAlgClosed.splits ((minpoly K₀ x).map (algebraMap K₀ M)))⟩
  let _ : Algebra K₀ N := f₁.toAlgebra; let g : F_int →ₐ[K₀] N := IsAlgClosed.lift
  have hcomap_K₀ : (O_M.comap F_int.val.toRingHom).comap (algebraMap K₀ F_int) =
      (O_N.comap g.toRingHom).comap (algebraMap K₀ F_int) := by
    ext x; change (x : M) ∈ O_M ↔ g (algebraMap K₀ F_int x) ∈ O_N; rw [AlgHom.commutes]
    change x ∈ O_M.comap K₀.subtype ↔ x ∈ O_N.comap f₁; rw [hf₁_comap]
  obtain ⟨σ, hσ⟩ := ValuationSubring.exists_algEquiv_comap_eq_of_normal hcomap_K₀
  refine ⟨F, hFac, g.toRingHom.comp σ.toRingHom, fun i ↦ ?_, hσ⟩
  obtain ⟨hiK, hfiK⟩ := hf₁_A ⟨a₁ i, Substructure.subset_closure (Set.mem_range_self i)⟩
  refine ⟨F_int.algebraMap_mem ⟨a₁ i, hiK⟩, ?_⟩
  change g (σ (algebraMap K₀ F_int ⟨a₁ i, hiK⟩)) = a₂ i
  rw [σ.commutes, g.commutes]; change f₁ ⟨a₁ i, hiK⟩ = a₂ i; rw [hfiK]
  exact congrArg Subtype.val (hQF.closureRangeEquiv_apply_range i)

private theorem acvf_val_eval_roots_split {F L : Type*} [Field F] [Field L] [IsAlgClosed F]
    (ψ : F →+* L) (O : ValuationSubring L) (y : L) (P : F → Prop) [DecidablePred P] (r₀ : F)
    (f : F[X])
    (hP : ∀ r ∈ f.roots, P r → O.valuation (y - ψ r) = O.valuation (y - ψ r₀))
    (hNP : ∀ r ∈ f.roots, ¬ P r → O.valuation (y - ψ r) = O.valuation (ψ (r₀ - r))) :
    O.valuation ((f.map ψ).eval y) =
      O.valuation (ψ (f.leadingCoeff *
        ((f.roots.filter fun r ↦ ¬ P r).map fun r ↦ r₀ - r).prod)) *
        O.valuation (y - ψ r₀) ^ (f.roots.filter P).card := by
  rw [acvf_val_eval_roots]
  conv_lhs => rw [← Multiset.filter_add_not P f.roots, Multiset.map_add, Multiset.prod_add]
  have h1 : ((f.roots.filter P).map fun r ↦ O.valuation (y - ψ r)).prod =
      O.valuation (y - ψ r₀) ^ (f.roots.filter P).card :=
    multiset_prod_const _ _ _ fun r hr ↦ hP r (Multiset.mem_filter.mp hr).1
      (Multiset.mem_filter.mp hr).2
  have h2 : ((f.roots.filter fun r ↦ ¬ P r).map fun r ↦ O.valuation (y - ψ r)).prod =
      O.valuation (ψ ((f.roots.filter fun r ↦ ¬ P r).map fun r ↦ r₀ - r).prod) := by
    rw [Multiset.map_congr rfl fun r hr ↦
      hNP r (Multiset.mem_filter.mp hr).1 (Multiset.mem_filter.mp hr).2]
    induction (f.roots.filter fun r ↦ ¬ P r) using Multiset.induction_on with
    | empty => simp
    | cons r s ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, ← map_mul]
  rw [h1, h2, map_mul, map_mul, ← mul_assoc, mul_right_comm]

private theorem acvf_val_mul_pow_le_iff {M N : Type*} [Field M] [Field N]
    (O_M : ValuationSubring M) (O_N : ValuationSubring N)
    {F : Subfield M} [IsAlgClosed F] (φ : F →+* N)
    (hφ_le : ∀ x y : F,
      O_N.valuation (φ x) ≤ O_N.valuation (φ y) ↔ O_M.valuation (x : M) ≤ O_M.valuation (y : M))
    {b : M} {b' : N} (r₀ c₁ c₂ : F) (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hb0 : b - (r₀ : M) ≠ 0) (hb'0 : b' - φ r₀ ≠ 0)
    (hball_le : ∀ d : F, O_M.valuation (b - (r₀ : M)) ≤ O_M.valuation (d : M) ↔
      O_N.valuation (b' - φ r₀) ≤ O_N.valuation (φ d))
    (hball_ge : ∀ d : F, O_M.valuation (d : M) ≤ O_M.valuation (b - (r₀ : M)) ↔
      O_N.valuation (φ d) ≤ O_N.valuation (b' - φ r₀)) (m n : ℕ) :
    O_M.valuation (c₁ : M) * O_M.valuation (b - (r₀ : M)) ^ m ≤
        O_M.valuation (c₂ : M) * O_M.valuation (b - (r₀ : M)) ^ n ↔
      O_N.valuation (φ c₁) * O_N.valuation (b' - φ r₀) ^ m ≤
        O_N.valuation (φ c₂) * O_N.valuation (b' - φ r₀) ^ n := by
  have hvM : 0 < O_M.valuation (b - (r₀ : M)) := zero_lt_iff.mpr (O_M.valuation.ne_zero_iff.mpr hb0)
  have hvN : 0 < O_N.valuation (b' - φ r₀) := zero_lt_iff.mpr (O_N.valuation.ne_zero_iff.mpr hb'0)
  have hv1M : 0 < O_M.valuation (c₁ : M) :=
    zero_lt_iff.mpr (O_M.valuation.ne_zero_iff.mpr ((map_ne_zero F.subtype).mpr hc1))
  have hv2M : 0 < O_M.valuation (c₂ : M) :=
    zero_lt_iff.mpr (O_M.valuation.ne_zero_iff.mpr ((map_ne_zero F.subtype).mpr hc2))
  have hv1N : 0 < O_N.valuation (φ c₁) :=
    zero_lt_iff.mpr (O_N.valuation.ne_zero_iff.mpr ((map_ne_zero φ).mpr hc1))
  have hv2N : 0 < O_N.valuation (φ c₂) :=
    zero_lt_iff.mpr (O_N.valuation.ne_zero_iff.mpr ((map_ne_zero φ).mpr hc2))
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨u, hu⟩ := isAlgClosed_exists_pow_eq (c₁ / c₂) (Nat.sub_pos_of_lt hlt)
    have hM : O_M.valuation (u : M) ^ (n - m) = O_M.valuation (c₁ : M) / O_M.valuation (c₂ : M) :=
      by rw [← map_pow]; change O_M.valuation ((u ^ (n - m) : F) : M) = _
         rw [hu, Subfield.coe_div, map_div₀]
    have hN : O_N.valuation (φ u) ^ (n - m) = O_N.valuation (φ c₁) / O_N.valuation (φ c₂) := by
      rw [← map_pow, ← map_pow, hu, map_div₀, map_div₀]
    rw [show n = (n - m) + m by omega, pow_add, ← mul_assoc, pow_add, ← mul_assoc,
      mul_le_mul_iff_left₀ (pow_pos hvM m), mul_le_mul_iff_left₀ (pow_pos hvN m),
      ← div_le_iff₀' hv2M, ← div_le_iff₀' hv2N, ← hM, ← hN,
      pow_le_pow_iff_left₀ zero_le zero_le (Nat.sub_ne_zero_of_lt hlt),
      pow_le_pow_iff_left₀ zero_le zero_le (Nat.sub_ne_zero_of_lt hlt)]
    exact hball_ge u
  · rw [mul_le_mul_iff_left₀ (pow_pos hvM m), mul_le_mul_iff_left₀ (pow_pos hvN m), hφ_le]
  · obtain ⟨u, hu⟩ := isAlgClosed_exists_pow_eq (c₂ / c₁) (Nat.sub_pos_of_lt hgt)
    have hM : O_M.valuation (u : M) ^ (m - n) = O_M.valuation (c₂ : M) / O_M.valuation (c₁ : M) :=
      by rw [← map_pow]; change O_M.valuation ((u ^ (m - n) : F) : M) = _
         rw [hu, Subfield.coe_div, map_div₀]
    have hN : O_N.valuation (φ u) ^ (m - n) = O_N.valuation (φ c₂) / O_N.valuation (φ c₁) := by
      rw [← map_pow, ← map_pow, hu, map_div₀, map_div₀]
    rw [show m = (m - n) + n by omega, pow_add, ← mul_assoc, pow_add, ← mul_assoc,
      mul_le_mul_iff_left₀ (pow_pos hvM n), mul_le_mul_iff_left₀ (pow_pos hvN n),
      ← le_div_iff₀' hv1M, ← le_div_iff₀' hv1N, ← hM, ← hN,
      pow_le_pow_iff_left₀ zero_le zero_le (Nat.sub_ne_zero_of_lt hgt),
      pow_le_pow_iff_left₀ zero_le zero_le (Nat.sub_ne_zero_of_lt hgt)]
    exact hball_le u

private theorem acvf_qfEquiv_of_ringHom_val {F M N : Type*} [Field F] [Field M] [Field N]
    [FirstOrder.Ring.CompatibleRing M] [FirstOrder.Ring.CompatibleRing N]
    [acvfLang.Structure M] [acvfLang.Structure N]
    (hfM : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → M),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (hfN : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → N),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (O_M : ValuationSubring M) (O_N : ValuationSubring N)
    (hO_M : ∀ x y : M, RelMap acvfDivRelSym ![x, y] ↔ O_M.valuation x ≤ O_M.valuation y)
    (hO_N : ∀ x y : N, RelMap acvfDivRelSym ![x, y] ↔ O_N.valuation x ≤ O_N.valuation y)
    (ι : F →+* M) (φ : F →+* N) {b : M} {b' : N}
    (hpoly : ∀ p q : F[X],
      O_M.valuation ((p.map ι).eval b) ≤ O_M.valuation ((q.map ι).eval b) ↔
        O_N.valuation ((p.map φ).eval b') ≤ O_N.valuation ((q.map φ).eval b')) :
    acvfLang.QFEquivalentOnTuples (Sum.elim (ι : F → M) fun _ : Unit ↦ b)
      (Sum.elim (φ : F → N) fun _ : Unit ↦ b') := by
  rw [FirstOrder.Language.qfEquivalentOnTuples_iff]
  intro θ hθ; change BoundedFormula.Realize θ _ default ↔ BoundedFormula.Realize θ _ default
  let proj : (F ⊕ Unit) ⊕ Fin 0 → F ⊕ Unit := Sum.elim id Fin.elim0
  have hcM : Sum.elim (ι ∘ id) (fun _ ↦ b) ∘ proj =
      Sum.elim (Sum.elim (ι : F → M) fun _ ↦ b) default := by
    ext x; rcases x with (c | u) | j <;> first | rfl | exact j.elim0
  have hcN : Sum.elim (φ ∘ id) (fun _ ↦ b') ∘ proj =
      Sum.elim (Sum.elim (φ : F → N) fun _ ↦ b') default := by
    ext x; rcases x with (c | u) | j <;> first | rfl | exact j.elim0
  have hterm : ∀ t : acvfLang.Term ((F ⊕ Unit) ⊕ Fin 0),
      t.realize (Sum.elim (Sum.elim (ι : F → M) fun _ ↦ b) default) =
        ((acvfTermToPoly id (t.relabel proj)).map ι).eval b ∧
      t.realize (Sum.elim (Sum.elim (φ : F → N) fun _ ↦ b') default) =
        ((acvfTermToPoly id (t.relabel proj)).map φ).eval b' := fun t ↦
    ⟨by rw [← hcM, ← Term.realize_relabel]; exact acvfTermToPoly_realize hfM ι id b _,
     by rw [← hcN, ← Term.realize_relabel]; exact acvfTermToPoly_realize hfN φ id b' _⟩
  induction hθ with
  | falsum => exact Iff.rfl
  | imp _ _ ih₁ ih₂ => rw [BoundedFormula.realize_imp,
    BoundedFormula.realize_imp]; exact ih₁.imp ih₂
  | of_isAtomic hA => cases hA with
    | equal t₁ t₂ =>
      obtain ⟨h1M, h1N⟩ := hterm t₁; obtain ⟨h2M, h2N⟩ := hterm t₂
      simp only [BoundedFormula.realize_bdEqual, h1M, h2M, h1N, h2N]
      simpa [sub_eq_zero] using hpoly
        (acvfTermToPoly id (t₁.relabel proj) - acvfTermToPoly id (t₂.relabel proj)) 0
    | rel r ts =>
      rw [BoundedFormula.realize_rel,
        BoundedFormula.realize_rel]; rcases r with r | r; · exact r.elim
      cases r; obtain ⟨h0M, h0N⟩ := hterm (ts 0); obtain ⟨h1M, h1N⟩ := hterm (ts 1)
      have htsM : (fun i ↦ (ts i).realize (Sum.elim (Sum.elim (ι : F → M) fun _ ↦ b) default)) =
          ![((acvfTermToPoly id ((ts 0).relabel proj)).map ι).eval b,
            ((acvfTermToPoly id ((ts 1).relabel proj)).map ι).eval b] := by
        ext i; fin_cases i <;> [exact h0M; exact h1M]
      have htsN : (fun i ↦ (ts i).realize (Sum.elim (Sum.elim (φ : F → N) fun _ ↦ b') default)) =
          ![((acvfTermToPoly id ((ts 0).relabel proj)).map φ).eval b',
            ((acvfTermToPoly id ((ts 1).relabel proj)).map φ).eval b'] := by
        ext i; fin_cases i <;> [exact h0N; exact h1N]
      change RelMap acvfDivRelSym _ ↔ RelMap acvfDivRelSym _; rw [htsM, htsN, hO_M, hO_N]
      exact hpoly _ _

private theorem acvf_qfEquiv_of_ballType {M N : Type} [Field M] [Field N]
    [FirstOrder.Ring.CompatibleRing M] [FirstOrder.Ring.CompatibleRing N]
    [acvfLang.Structure M] [acvfLang.Structure N]
    (hfM : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → M),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (hfN : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → N),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    (O_M : ValuationSubring M) (O_N : ValuationSubring N)
    (hO_M : ∀ x y : M, RelMap acvfDivRelSym ![x, y] ↔ O_M.valuation x ≤ O_M.valuation y)
    (hO_N : ∀ x y : N, RelMap acvfDivRelSym ![x, y] ↔ O_N.valuation x ≤ O_N.valuation y)
    {F : Subfield M} [IsAlgClosed F]
    (φ : F →+* N) (hφ : O_N.comap φ = O_M.comap F.subtype)
    {b : M} (hb : b ∉ F) {b' : N}
    (hball_le : ∀ c d : F, O_M.valuation (b - (c : M)) ≤ O_M.valuation (d : M) ↔
      O_N.valuation (b' - φ c) ≤ O_N.valuation (φ d))
    (hball_ge : ∀ c d : F, O_M.valuation (d : M) ≤ O_M.valuation (b - (c : M)) ↔
      O_N.valuation (φ d) ≤ O_N.valuation (b' - φ c)) :
    acvfLang.QFEquivalentOnTuples (Sum.elim (F.subtype : F → M) fun _ : Unit ↦ b)
      (Sum.elim (φ : F → N) fun _ : Unit ↦ b') := by
  classical
  have hφ_le : ∀ c d : F,
      O_N.valuation (φ c) ≤ O_N.valuation (φ d) ↔ O_M.valuation (c : M) ≤ O_M.valuation (d : M) :=
    fun c d ↦ (val_le_of_comap φ hφ c d).trans
      (val_le_of_comap (O₂ := O_M) F.subtype rfl c d).symm
  have hne_b : ∀ c : F, b - (c : M) ≠ 0 := fun c h ↦ hb (sub_eq_zero.mp h ▸ c.2)
  have hne_b' : ∀ c : F, b' - φ c ≠ 0 := fun c h ↦ by
    have h0 := (hball_le c 0).mpr (by simp [h])
    simp only [ZeroMemClass.coe_zero, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h0
    exact hne_b c h0
  refine acvf_qfEquiv_of_ringHom_val hfM hfN O_M O_N hO_M hO_N F.subtype φ fun p q ↦ ?_
  have hprod_ne : ∀ {L : Type} [Field L] (ψ : F →+* L) (O : ValuationSubring L) (y : L)
      (hy : ∀ c : F, y - ψ c ≠ 0) (f : F[X]), f ≠ 0 → (f.map ψ).eval y ≠ 0 :=
    fun ψ O y hy f hf h0 ↦ by
      have hv := acvf_val_eval_roots ψ O y f; rw [h0, map_zero] at hv
      rcases mul_eq_zero.mp hv.symm with hc | hp
      · exact Polynomial.leadingCoeff_ne_zero.mpr hf (by simpa using O.valuation.zero_iff.mp hc)
      · obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hp)
        exact hy r (O.valuation.zero_iff.mp hr)
  by_cases hp0 : p = 0; · subst hp0; simp
  by_cases hq0 : q = 0
  · subst hq0; simp [hprod_ne F.subtype O_M b hne_b p hp0, hprod_ne φ O_N b' hne_b' p hp0]
  let R : Finset F := p.roots.toFinset ∪ q.roots.toFinset
  by_cases hR : R = ∅
  · rw [acvf_val_eval_roots, acvf_val_eval_roots, acvf_val_eval_roots, acvf_val_eval_roots,
      Multiset.toFinset_eq_empty.mp (Finset.union_eq_empty.mp hR).1,
      Multiset.toFinset_eq_empty.mp (Finset.union_eq_empty.mp hR).2]
    simp [hφ_le]
  obtain ⟨r₀, hr₀R, hr₀_min⟩ := R.exists_min_image (fun r : F ↦ O_M.valuation (b - (r : M)))
    (Finset.nonempty_iff_ne_empty.mpr hR)
  have hroot_M : ∀ r ∈ R, O_M.valuation (b - (r : M)) = O_M.valuation (b - (r₀ : M)) ∨
      O_M.valuation (b - (r : M)) = O_M.valuation ((r₀ - r : F) : M) := fun r hr ↦ by
    rcases eq_or_lt_of_le (hr₀_min r hr) with h | h; · exact Or.inl h.symm
    right; have hlt : O_M.valuation (b - (r₀ : M)) < O_M.valuation ((r - r₀ : F) : M) := by
      rw [show ((r - r₀ : F) : M) = (b - (r₀ : M)) + -(b - (r : M)) by push_cast; ring,
        O_M.valuation.map_add_of_distinct_val (by rw [O_M.valuation.map_neg]; exact ne_of_lt h),
        O_M.valuation.map_neg, max_eq_right h.le]
      exact h
    rw [← O_M.valuation.map_neg ((r₀ - r : F) : M), ← Subfield.coe_neg,
      show -(r₀ - r : F) = r - r₀ by ring]
    exact val_sub_eq_right_of_lt_sub O_M hlt
  let Peq : F → Prop := fun r ↦ O_M.valuation (b - (r : M)) = O_M.valuation (b - (r₀ : M))
  have hfac_M : ∀ f : F[X], f.roots.toFinset ⊆ R →
      O_M.valuation ((f.map F.subtype).eval b) =
        O_M.valuation ((f.leadingCoeff *
          ((f.roots.filter fun r ↦ ¬ Peq r).map fun r ↦ r₀ - r).prod : F) : M) *
          O_M.valuation (b - (r₀ : M)) ^ (f.roots.filter Peq).card := fun f hfR ↦
    acvf_val_eval_roots_split F.subtype O_M b Peq r₀ f (fun _ _ h ↦ h) fun r hr hne ↦
      (hroot_M r (hfR (Multiset.mem_toFinset.mpr hr))).resolve_left hne
  have hfac_N : ∀ f : F[X], f.roots.toFinset ⊆ R →
      O_N.valuation ((f.map φ).eval b') =
        O_N.valuation (φ (f.leadingCoeff *
          ((f.roots.filter fun r ↦ ¬ Peq r).map fun r ↦ r₀ - r).prod)) *
          O_N.valuation (b' - φ r₀) ^ (f.roots.filter Peq).card := fun f hfR ↦
    acvf_val_eval_roots_split φ O_N b' Peq r₀ f
      (fun r _ heqM ↦ by
        have hle_d : O_M.valuation ((r - r₀ : F) : M) ≤ O_M.valuation (b - (r₀ : M)) := by
          rw [show ((r - r₀ : F) : M) = (b - (r₀ : M)) - (b - (r : M)) by push_cast; ring,
            sub_eq_add_neg]
          exact (O_M.valuation.map_add _ _).trans (by rw [O_M.valuation.map_neg, heqM, max_self])
        rcases eq_or_lt_of_le hle_d with hd | hd
        · have h1 := le_antisymm ((hball_le r₀ (r - r₀)).mp hd.ge) ((hball_ge r₀ (r - r₀)).mp hd.le)
          exact (le_antisymm ((hball_le r (r - r₀)).mp (heqM.trans hd.symm).le)
            ((hball_ge r (r - r₀)).mp (hd.trans heqM.symm).le)).trans h1.symm
        · exact val_sub_eq_left_of_lt_sub O_N (by
            rw [← map_sub]; exact lt_iff_not_ge.mpr ((mt (hball_le r₀ (r -
              r₀)).mpr) (not_le_of_gt hd))))
      (fun r hr hne ↦ by
        have hrR := hfR (Multiset.mem_toFinset.mpr hr)
        have hltM : O_M.valuation (b - (r₀ : M)) < O_M.valuation ((r₀ - r : F) : M) :=
          (hroot_M r hrR).resolve_left hne ▸ lt_of_le_of_ne (hr₀_min r hrR) (Ne.symm hne)
        rw [show (r₀ - r : F) = -(r - r₀) by ring, Subfield.coe_neg, O_M.valuation.map_neg] at hltM
        have hltN : O_N.valuation (b' - φ r₀) < O_N.valuation (φ r - φ r₀) := by
          rw [← map_sub, lt_iff_not_ge, ← hball_ge]; exact not_le_of_gt hltM
        rw [val_sub_eq_right_of_lt_sub O_N hltN, ← O_N.valuation.map_neg, neg_sub, ← map_sub])
  let c₁ : F := p.leadingCoeff * ((p.roots.filter fun r ↦ ¬ Peq r).map fun r ↦ r₀ - r).prod
  let c₂ : F := q.leadingCoeff * ((q.roots.filter fun r ↦ ¬ Peq r).map fun r ↦ r₀ - r).prod
  have hc_ne : ∀ {f : F[X]}, f ≠ 0 →
      f.leadingCoeff * ((f.roots.filter fun r ↦ ¬ Peq r).map fun r ↦ r₀ - r).prod ≠ 0 :=
    fun hf ↦ mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf) fun h0 ↦ by
      obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
      exact (Multiset.mem_filter.mp hr).2 (by dsimp [Peq]; rw [sub_eq_zero.mp hr0])
  rw [hfac_M p Finset.subset_union_left, hfac_M q Finset.subset_union_right,
    hfac_N p Finset.subset_union_left, hfac_N q Finset.subset_union_right]
  exact acvf_val_mul_pow_le_iff O_M O_N φ hφ_le r₀ c₁ c₂ (hc_ne hp0) (hc_ne hq0)
    (hne_b r₀) (hne_b' r₀) (hball_le r₀) (hball_ge r₀) _ _

private theorem acvf_ballType_finSat {M N : Type} [Field M] [Field N] [IsAlgClosed N]
    (O_M : ValuationSubring M) (O_N : ValuationSubring N) (hO_N_nt : O_N ≠ ⊤)
    {F : Subfield M} (φ : F →+* N) (hφ : O_N.comap φ = O_M.comap F.subtype)
    {b : M} (hb : b ∉ F) :
    ∀ (C D : Finset F), ∃ x' : N, ∀ c ∈ C, ∀ d ∈ D,
      (O_N.valuation (x' - φ c) ≤ O_N.valuation (φ d) ↔
        O_M.valuation (b - (c : M)) ≤ O_M.valuation (d : M)) ∧
      (O_N.valuation (φ d) ≤ O_N.valuation (x' - φ c) ↔
        O_M.valuation (d : M) ≤ O_M.valuation (b - (c : M))) := by
  classical
  intro C D; by_cases hC : C = ∅; · subst hC; exact ⟨0, fun _ hc ↦ by simp at hc⟩
  have hφ_le : ∀ x y : F,
      O_N.valuation (φ x) ≤ O_N.valuation (φ y) ↔ O_M.valuation (x : M) ≤ O_M.valuation (y : M) :=
    fun x y ↦ (val_le_of_comap φ hφ x y).trans
      (val_le_of_comap F.subtype rfl x y).symm
  have hφ_lt : ∀ x y : F,
      O_N.valuation (φ x) < O_N.valuation (φ y) ↔ O_M.valuation (x : M) < O_M.valuation (y : M) :=
    fun x y ↦ by rw [lt_iff_not_ge, lt_iff_not_ge, hφ_le]
  obtain ⟨c₀, hc₀C, hc₀_min⟩ := C.exists_min_image (fun c : F ↦ O_M.valuation (b - (c : M)))
    (Finset.nonempty_iff_ne_empty.mpr hC)
  have hγpos : 0 < O_M.valuation (b - (c₀ : M)) :=
    zero_lt_iff.mpr (O_M.valuation.ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hb (h ▸ c₀.2)))
  by_cases hex : ∃ d₀ : F, O_M.valuation (b - (c₀ : M)) = O_M.valuation (d₀ : M)
  · obtain ⟨d₀, hd₀⟩ := hex
    have hd₀0 : d₀ ≠ 0 := fun h0 ↦ by
      rw [h0, ZeroMemClass.coe_zero, map_zero] at hd₀; exact hγpos.ne' hd₀
    let S : Finset N := insert 0 ((C.filter fun c ↦ O_M.valuation ((c - c₀ : F) : M) =
      O_M.valuation (d₀ : M)).image fun c ↦ φ ((c - c₀) / d₀))
    let P : N[X] := (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) - 1
    have hdeg_eq : (∏ a ∈ S, (Polynomial.X - Polynomial.C a)).natDegree = S.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]; simp
    have hPdeg : P.degree ≠ 0 := by
      have hc0 : 0 < S.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 _⟩
      have hPmon : P.Monic :=
        (Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a).sub_of_left
          (Polynomial.degree_lt_degree (by rw [hdeg_eq, Polynomial.natDegree_one]; exact hc0))
      rw [Polynomial.degree_eq_natDegree hPmon.ne_zero]; apply Nat.cast_ne_zero.mpr
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
        rw [hdeg_eq, Polynomial.natDegree_one]; omega), hdeg_eq]; omega
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root P hPdeg
    have hprod1 : ∏ a ∈ S, (u - a) = 1 :=
      sub_eq_zero.mp (by simpa [P, Polynomial.IsRoot, Polynomial.eval_prod] using hu)
    have hS_le : ∀ a ∈ S, O_N.valuation a ≤ 1 := fun a ha ↦ by
      rcases Finset.mem_insert.mp ha with rfl | ha'; · simp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha'; rw [ValuationSubring.valuation_le_one_iff]
      change (c - c₀) / d₀ ∈ O_N.comap φ; rw [hφ]; change ((c - c₀) / d₀ : F).1 ∈ O_M
      rw [Subfield.coe_div, ← val_le_iff_div_mem O_M _ (by simpa using hd₀0),
        (Finset.mem_filter.mp hc).2]
    have hu_le : O_N.valuation u ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h1 : O_N.valuation (∏ a ∈ S, (u - a)) = O_N.valuation u ^ S.card := by
        rw [map_prod, Finset.prod_eq_pow_card]; intro a ha
        have hlt : O_N.valuation (-a) < O_N.valuation u :=
          (O_N.valuation.map_neg a).symm ▸ (hS_le a ha).trans_lt hgt
        rw [sub_eq_add_neg, O_N.valuation.map_add_of_distinct_val (ne_of_gt hlt),
          max_eq_left hlt.le]
      rw [hprod1, map_one] at h1
      exact ne_of_gt (one_lt_pow₀ hgt (Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 _⟩).ne')
        h1.symm
    have hu_diff : ∀ a ∈ S, O_N.valuation (u - a) = 1 := fun a ha ↦ by
      have hall : ∀ s ∈ S, O_N.valuation (u - s) ≤ 1 := fun s hs ↦ by
        rw [sub_eq_add_neg]
        exact (O_N.valuation.map_add u (-s)).trans
          (by rw [O_N.valuation.map_neg]; exact max_le hu_le (hS_le s hs))
      apply le_antisymm (hall a ha); by_contra hlt; push Not at hlt
      have hp : O_N.valuation (∏ s ∈ S, (u - s)) < 1 := by
        rw [map_prod, ← Finset.mul_prod_erase _ _ ha]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (Finset.prod_le_one fun s hs ↦ hall s (Finset.mem_of_mem_erase hs)) zero_le)
          (by simpa using hlt)
      rw [hprod1, map_one] at hp; exact lt_irrefl _ hp
    have hu0 : O_N.valuation (φ d₀ * u) = O_N.valuation (φ d₀) := by
      rw [map_mul, show u = u - 0 by ring, hu_diff 0 (Finset.mem_insert_self 0 _), mul_one]
    refine ⟨φ c₀ + φ d₀ * u, fun c hc d _ ↦ ?_⟩
    rcases lt_trichotomy (O_M.valuation ((c - c₀ : F) : M)) (O_M.valuation (d₀ : M)) with
      hlt | heq | hgt
    · rw [val_sub_eq_left_of_lt_sub O_M (hd₀ ▸ hlt : O_M.valuation ((c : M) - (c₀ : M)) < _), hd₀,
        val_sub_eq_left_of_lt_sub O_N (by
          rw [add_sub_cancel_left, hu0, ← map_sub]; exact (hφ_lt _ _).mpr hlt),
        add_sub_cancel_left, hu0, hφ_le, hφ_le]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have hM : O_M.valuation (b - (c : M)) = O_M.valuation (d₀ : M) := by
        apply le_antisymm _ (hd₀ ▸ hc₀_min c hc)
        rw [show b - (c : M) = (b - (c₀ : M)) + -((c - c₀ : F) : M) by push_cast; ring]
        exact (O_M.valuation.map_add _ _).trans (by rw [O_M.valuation.map_neg, hd₀, heq, max_self])
      have hN : O_N.valuation (φ c₀ + φ d₀ * u - φ c) = O_N.valuation (φ d₀) := by
        have hmemS : φ ((c - c₀) / d₀) ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, heq⟩, rfl⟩)
        rw [show φ c₀ + φ d₀ * u - φ c = φ d₀ * (u - φ ((c - c₀) / d₀)) by
            rw [map_div₀, map_sub]; field_simp [(map_ne_zero φ).mpr hd₀0]; ring,
          map_mul, hu_diff _ hmemS, mul_one]
      rw [hM, hN, hφ_le, hφ_le]; exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [val_sub_eq_right_of_lt_sub O_M (hd₀ ▸ hgt : O_M.valuation (b - (c₀ : M)) < _),
        val_sub_eq_right_of_lt_sub O_N (by
          rw [add_sub_cancel_left, hu0, ← map_sub]; exact (hφ_lt _ _).mpr hgt),
        ← map_sub, hφ_le, hφ_le]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · push Not at hex
    let E : Finset F := insert 0 (D ∪ C.image (fun c ↦ c - c₀))
    let Elo := E.filter fun e : F ↦ O_M.valuation (e : M) < O_M.valuation (b - (c₀ : M))
    let Ehi := E.filter fun e : F ↦ O_M.valuation (b - (c₀ : M)) < O_M.valuation (e : M)
    have hElo_ne : Elo.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, by simpa using hγpos⟩⟩
    obtain ⟨elo, helo, helo_max⟩ := Elo.exists_max_image (fun e : F ↦ O_M.valuation (e : M)) hElo_ne
    obtain ⟨t, ht⟩ : ∃ t : N, 1 < O_N.valuation t := by
      have hex' : ∃ t : N, t ∉ O_N := by
        by_contra h; push Not at h; exact hO_N_nt (top_unique fun x _ ↦ h x)
      obtain ⟨t, ht⟩ := hex'
      exact ⟨t, lt_of_not_ge fun hle ↦ ht ((ValuationSubring.valuation_le_one_iff O_N t).mp hle)⟩
    have hy_ex : ∃ y : N, (∀ e ∈ Elo, O_N.valuation (φ e) < O_N.valuation y) ∧
        (∀ e ∈ Ehi, O_N.valuation y < O_N.valuation (φ e)) := by
      by_cases hEhi : Ehi.Nonempty <;> by_cases helo0 : elo = 0
      · obtain ⟨ehi, hehi, hehi_min⟩ :=
        Ehi.exists_min_image (fun e : F ↦ O_M.valuation (e : M)) hEhi
        have hlo_lt_hi := (Finset.mem_filter.mp helo).2.trans (Finset.mem_filter.mp hehi).2
        have hehi_pos : 0 < O_N.valuation (φ ehi) := zero_lt_iff.mpr fun h0 ↦ not_lt_of_ge
          ((by simpa using (hφ_le ehi 0).mp (by simp [h0]) : O_M.valuation (ehi : M) ≤ 0).trans
            zero_le) hlo_lt_hi
        refine ⟨φ ehi / t, fun e he ↦ ?_, fun e he ↦ lt_of_lt_of_le (by
          rw [map_div₀, div_eq_mul_inv, mul_lt_iff_lt_one_right hehi_pos]
          exact inv_lt_one_of_one_lt₀ ht) ((hφ_le ehi e).mpr (hehi_min e he))⟩
        have he0 : O_M.valuation (e : M) ≤ 0 := by
          have h := helo_max e he; rwa [helo0, ZeroMemClass.coe_zero, map_zero] at h
        rw [show O_N.valuation (φ e) = 0 by simpa using (hφ_le e 0).mpr (by simpa using he0)]
        exact zero_lt_iff.mpr (O_N.valuation.ne_zero_iff.mpr (div_ne_zero
          (O_N.valuation.ne_zero_iff.mp hehi_pos.ne')
          fun h0 ↦ by rw [h0, map_zero] at ht; exact not_lt_of_ge zero_le_one ht))
      · obtain ⟨ehi, hehi, hehi_min⟩ :=
        Ehi.exists_min_image (fun e : F ↦ O_M.valuation (e : M)) hEhi
        obtain ⟨y, hy⟩ := isAlgClosed_exists_pow_eq (φ elo * φ ehi) (by omega : 0 < 2)
        have hlo_lt_hiN : O_N.valuation (φ elo) < O_N.valuation (φ ehi) :=
          (hφ_lt _ _).mpr ((Finset.mem_filter.mp helo).2.trans (Finset.mem_filter.mp hehi).2)
        have hvy2 : O_N.valuation y ^ 2 = O_N.valuation (φ elo) * O_N.valuation (φ ehi) := by
          rw [← map_pow, hy, map_mul]
        have hpos_lo : 0 < O_N.valuation (φ elo) :=
          zero_lt_iff.mpr (O_N.valuation.ne_zero_iff.mpr (by simpa using helo0))
        exact ⟨y, fun e he ↦ lt_of_le_of_lt ((hφ_le e elo).mpr (helo_max e he)) (by
            rw [← pow_lt_pow_iff_left₀ zero_le zero_le (by omega : 2 ≠ 0), hvy2, sq]
            exact (mul_lt_mul_iff_right₀ hpos_lo).mpr hlo_lt_hiN),
          fun e he ↦ lt_of_lt_of_le (by
            rw [← pow_lt_pow_iff_left₀ zero_le zero_le (by omega : 2 ≠ 0), hvy2, sq]
            exact (mul_lt_mul_iff_left₀ (hpos_lo.trans hlo_lt_hiN)).mpr hlo_lt_hiN)
            ((hφ_le ehi e).mpr (hehi_min e he))⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hEhi
        refine ⟨1, fun e he ↦ ?_, fun e he ↦ by simp [hEhi] at he⟩
        rw [show O_N.valuation (φ e) = 0 by
          simpa using (hφ_le e 0).mpr (by simpa [helo0] using helo_max e he), map_one]
        exact zero_lt_one
      · rw [Finset.not_nonempty_iff_eq_empty] at hEhi
        refine ⟨φ elo * t, fun e he ↦ lt_of_le_of_lt ((hφ_le e elo).mpr (helo_max e he)) ?_,
          fun e he ↦ by simp [hEhi] at he⟩
        rw [map_mul]; exact lt_mul_of_one_lt_right
          (zero_lt_iff.mpr (O_N.valuation.ne_zero_iff.mpr (by simpa using helo0))) ht
    obtain ⟨y, hy_lo, hy_hi⟩ := hy_ex
    refine ⟨φ c₀ + y, fun c hc d hd ↦ ?_⟩
    have hcd_E : c - c₀ ∈ E :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩))
    have hd_E : d ∈ E := Finset.mem_insert_of_mem (Finset.mem_union_left _ hd)
    rcases lt_or_gt_of_ne (Ne.symm (hex (c - c₀))) with hlt | hgt
    · have hM := val_sub_eq_left_of_lt_sub O_M (hlt : O_M.valuation ((c : M) - (c₀ : M)) < _)
      have hltN : O_N.valuation (φ c - φ c₀) < O_N.valuation (φ c₀ + y - φ c₀) := by
        rw [add_sub_cancel_left, ← map_sub]; exact hy_lo _ (Finset.mem_filter.mpr ⟨hcd_E, hlt⟩)
      rw [hM, val_sub_eq_left_of_lt_sub O_N hltN, add_sub_cancel_left]
      rcases lt_or_gt_of_ne (Ne.symm (hex d)) with hdlt | hdgt
      · have hdN := hy_lo d (Finset.mem_filter.mpr ⟨hd_E, hdlt⟩)
        exact ⟨⟨fun h ↦ absurd h (not_le_of_gt hdN), fun h ↦ absurd h (not_le_of_gt hdlt)⟩,
          ⟨fun _ ↦ hdlt.le, fun _ ↦ hdN.le⟩⟩
      · have hdN := hy_hi d (Finset.mem_filter.mpr ⟨hd_E, hdgt⟩)
        exact ⟨⟨fun _ ↦ hdgt.le, fun _ ↦ hdN.le⟩,
          ⟨fun h ↦ absurd h (not_le_of_gt hdN), fun h ↦ absurd h (not_le_of_gt hdgt)⟩⟩
    · have hM := val_sub_eq_right_of_lt_sub O_M
        (hgt : O_M.valuation (b - (c₀ : M)) < O_M.valuation ((c : M) - (c₀ : M)))
      have hgtN : O_N.valuation (φ c₀ + y - φ c₀) < O_N.valuation (φ c - φ c₀) := by
        rw [add_sub_cancel_left, ← map_sub]; exact hy_hi _ (Finset.mem_filter.mpr ⟨hcd_E, hgt⟩)
      rw [hM, val_sub_eq_right_of_lt_sub O_N hgtN, ← map_sub, ← Subfield.coe_sub, hφ_le, hφ_le]
      exact ⟨Iff.rfl, Iff.rfl⟩

private theorem acvf_one_step_extension {M N : Type} [acvfLang.Structure M] [acvfLang.Structure N]
    [M ⊨ acvfTheory] [N ⊨ acvfTheory] {I : Type} (a₁ : I → M) (a₂ : I → N)
    (hQF : acvfLang.QFEquivalentOnTuples a₁ a₂) (b : M) :
    ∃ (N' : Type) (_ : acvfLang.Structure N') (e : N ↪ₑ[acvfLang] N') (b' : N'),
      acvfLang.QFEquivalentOnTuples (Sum.elim a₁ (fun _ : Unit ↦ b))
        (Sum.elim (e ∘ a₂) (fun _ : Unit ↦ b')) := by
  classical
  let _ : Field M := acvfField M; let _ : Field N := acvfField N
  let _ : IsAlgClosed M := acvf_isAlgClosed M; let _ : IsAlgClosed N := acvf_isAlgClosed N
  let _ : Language.ring.Structure M := acvfRingStruct M
  let _ : Language.ring.Structure N := acvfRingStruct N
  let _ : FirstOrder.Ring.CompatibleRing M := acvfCompatRing M
  let _ : FirstOrder.Ring.CompatibleRing N := acvfCompatRing N
  have hfM : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → M),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs := fun _ _ ↦ rfl
  have hfN : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → N),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs := fun _ _ ↦ rfl
  obtain ⟨O_M, _, hO_M⟩ := acvf_extract_valSubring M
  obtain ⟨O_N, hO_N_nt, hO_N⟩ := acvf_extract_valSubring N
  obtain ⟨F, hFac, φ, hφ_a, hφ_comap⟩ :=
    acvf_extend_to_algClosed hfM hfN O_M O_N hO_M hO_N a₁ a₂ hQF
  by_cases hb : b ∈ F
  · refine ⟨N, inferInstance, ElementaryEmbedding.refl acvfLang N, φ ⟨b, hb⟩, ?_⟩
    have hφ_le : ∀ x y : F,
        O_M.valuation (x : M) ≤ O_M.valuation (y : M) ↔ O_N.valuation (φ x) ≤ O_N.valuation (φ y) :=
      fun x y ↦ (val_le_of_comap (O₂ := O_M) F.subtype rfl x y).trans
        (val_le_of_comap φ hφ_comap x y).symm
    have hF_emb := acvf_qfEquiv_of_ringHom_val hfM hfN O_M O_N hO_M hO_N F.subtype φ
      (b := (0 : M)) (b' := (0 : N)) fun p q ↦ by
        have h1 : ∀ r : F[X], (r.map F.subtype).eval 0 = ((r.eval 0 : F) : M) := fun r ↦ by
          rw [← map_zero F.subtype, Polynomial.eval_map_apply]; rfl
        have h2 : ∀ r : F[X], (r.map φ).eval 0 = φ (r.eval 0) := fun r ↦ by
          rw [← map_zero φ, Polynomial.eval_map_apply]
        rw [h1 p, h1 q, h2 p, h2 q]; exact hφ_le (p.eval 0) (q.eval 0)
    let idx : I ⊕ Unit → F ⊕ Unit :=
      Sum.elim (fun i ↦ Sum.inl ⟨a₁ i, (hφ_a i).choose⟩) (fun _ ↦ Sum.inl ⟨b, hb⟩)
    convert hF_emb.comp_right idx using 1
    · ext x; rcases x with i | u <;> rfl
    · ext x; rcases x with i | u <;> [exact (hφ_a i).choose_spec.symm; rfl]
  · let subT (c : F) : acvfLang.Term (F ⊕ Unit) := acvfSubTerm (Sum.inr ()) (Sum.inl c)
    let p : Set (acvfLang.Formula (F ⊕ Unit)) :=
      {ψ | ∃ c d : F,
        (ψ = acvfDivRelSym.formula₂ (subT c) (Term.var (Sum.inl d)) ∧
          O_M.valuation (b - (c : M)) ≤ O_M.valuation (d : M)) ∨
        (ψ = ∼(acvfDivRelSym.formula₂ (subT c) (Term.var (Sum.inl d))) ∧
          O_M.valuation (d : M) < O_M.valuation (b - (c : M))) ∨
        (ψ = acvfDivRelSym.formula₂ (Term.var (Sum.inl d)) (subT c) ∧
          O_M.valuation (d : M) ≤ O_M.valuation (b - (c : M))) ∨
        (ψ = ∼(acvfDivRelSym.formula₂ (Term.var (Sum.inl d)) (subT c)) ∧
          O_M.valuation (b - (c : M)) < O_M.valuation (d : M))}
    have hfinSat : acvfLang.IsFinitelySatisfiableOver (φ : F → N) p := by
      rw [FirstOrder.Language.isFinitelySatisfiableOver_iff]; intro s hs
      let cOf (ψ : acvfLang.Formula (F ⊕ Unit)) : F := if h : ψ ∈ p then h.choose else 0
      let dOf (ψ : acvfLang.Formula (F ⊕ Unit)) : F := if h : ψ ∈ p then h.choose_spec.choose else 0
      obtain ⟨x', hx'⟩ :=
        acvf_ballType_finSat O_M O_N hO_N_nt φ hφ_comap hb (s.image cOf) (s.image dOf)
      refine ⟨fun _ ↦ x', fun ψ hψs ↦ ?_⟩
      have hψp : ψ ∈ p := hs hψs; have hspec := hψp.choose_spec.choose_spec
      have hpair := hx' (cOf ψ) (Finset.mem_image_of_mem cOf hψs) (dOf ψ)
        (Finset.mem_image_of_mem dOf hψs)
      simp only [cOf, dOf, hψp, ↓reduceDIte] at hpair
      have hsub := acvfSubTerm_realize hfN (Sum.elim φ fun _ : Unit ↦ x') (Sum.inr ())
        (Sum.inl hψp.choose)
      simp only [Sum.elim_inr, Sum.elim_inl] at hsub
      rcases hspec with ⟨hψeq, hle⟩ | ⟨hψeq, hgt⟩ | ⟨hψeq, hle⟩ | ⟨hψeq, hlt⟩
      · rw [hψeq, Formula.realize_rel₂, hsub, Term.realize_var, Sum.elim_inl, hO_N]
        exact hpair.1.mpr hle
      · rw [hψeq, Formula.realize_not, Formula.realize_rel₂, hsub, Term.realize_var, Sum.elim_inl,
          hO_N, not_le, lt_iff_not_ge]
        exact fun hge ↦ not_lt_of_ge (hpair.1.mp hge) hgt
      · rw [hψeq, Formula.realize_rel₂, hsub, Term.realize_var, Sum.elim_inl, hO_N]
        exact hpair.2.mpr hle
      · rw [hψeq, Formula.realize_not, Formula.realize_rel₂, hsub, Term.realize_var, Sum.elim_inl,
          hO_N, not_le, lt_iff_not_ge]
        exact fun hge ↦ not_lt_of_ge (hpair.2.mp hge) hlt
    let κ : Cardinal.{0} := Order.succ (Cardinal.mk F)
    let N' := acvfLang.KappaOneStepExtension κ N
    let e : N ↪ₑ[acvfLang] N' := acvfLang.kappaOneStepEmbedding κ N
    have hN'_mod : N' ⊨ acvfTheory := (e.theory_model_iff acvfTheory).mp inferInstance
    obtain ⟨b', hb'⟩ := acvfLang.exists_realize_kappaOneStepExtension κ N
      (Order.lt_succ (Cardinal.mk F)) (φ : F → N) p hfinSat
    let _ : Field N' := acvfField N'; let _ : Language.ring.Structure N' := acvfRingStruct N'
    let _ : FirstOrder.Ring.CompatibleRing N' := acvfCompatRing N'
    have hfN' : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → N'),
        funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs := fun _ _ ↦ rfl
    obtain ⟨O_N', _, hO_N'⟩ := acvf_extract_valSubring N'
    let eRing : N →+* N' := acvfEmbRingHom hfN hfN' e.toEmbedding
    have heRing_comap : O_N'.comap eRing = O_N := by
      ext x; change e x ∈ O_N' ↔ x ∈ O_N
      rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff,
        ← map_one O_N'.valuation, ← map_one O_N.valuation, ← hO_N', ← hO_N]
      have hrel := e.map_rel acvfDivRelSym ![x, 1]
      have harg : (⇑e ∘ ![x, 1]) = ![e x, 1] := by ext i; fin_cases i <;> [rfl; exact eRing.map_one]
      rwa [harg] at hrel
    have hsubN' : ∀ c : F,
        (subT c).realize (Sum.elim (⇑e ∘ ⇑φ) fun _ ↦ b') = b' - (eRing.comp φ) c :=
      fun c ↦ acvfSubTerm_realize hfN' (Sum.elim (⇑e ∘ ⇑φ) fun _ ↦ b') (Sum.inr ()) (Sum.inl c)
    have hball_le : ∀ c d : F, O_M.valuation (b - (c : M)) ≤ O_M.valuation (d : M) ↔
        O_N'.valuation (b' - (eRing.comp φ) c) ≤ O_N'.valuation ((eRing.comp φ) d) := fun c d ↦
      ⟨fun hle ↦ by
        have hr := hb' _ ⟨c, d, Or.inl ⟨rfl, hle⟩⟩
        rwa [Formula.realize_rel₂, hsubN', Term.realize_var, Sum.elim_inl, hO_N'] at hr,
       fun hle ↦ by
        by_contra hgt; push Not at hgt
        have hr := hb' _ ⟨c, d, Or.inr (Or.inl ⟨rfl, hgt⟩)⟩
        rw [Formula.realize_not, Formula.realize_rel₂, hsubN', Term.realize_var, Sum.elim_inl,
          hO_N'] at hr
        exact hr hle⟩
    have hball_ge : ∀ c d : F, O_M.valuation (d : M) ≤ O_M.valuation (b - (c : M)) ↔
        O_N'.valuation ((eRing.comp φ) d) ≤ O_N'.valuation (b' - (eRing.comp φ) c) := fun c d ↦
      ⟨fun hle ↦ by
        have hr := hb' _ ⟨c, d, Or.inr (Or.inr (Or.inl ⟨rfl, hle⟩))⟩
        rwa [Formula.realize_rel₂, hsubN', Term.realize_var, Sum.elim_inl, hO_N'] at hr,
       fun hle ↦ by
        by_contra hlt; push Not at hlt
        have hr := hb' _ ⟨c, d, Or.inr (Or.inr (Or.inr ⟨rfl, hlt⟩))⟩
        rw [Formula.realize_not, Formula.realize_rel₂, hsubN', Term.realize_var, Sum.elim_inl,
          hO_N'] at hr
        exact hr hle⟩
    have hQF_F := acvf_qfEquiv_of_ballType hfM hfN' O_M O_N' hO_M hO_N' (eRing.comp φ)
      (by rw [← hφ_comap, ← heRing_comap]; rfl) hb hball_le hball_ge
    let idx : I ⊕ Unit → F ⊕ Unit := Sum.elim (fun i ↦ Sum.inl ⟨a₁ i, (hφ_a i).choose⟩) Sum.inr
    refine ⟨N', inferInstance, e, b', ?_⟩
    convert hQF_F.comp_right idx using 1
    · ext x; rcases x with i | u <;> rfl
    · ext x; rcases x with i | u <;> [exact congrArg e (hφ_a i).choose_spec.symm; rfl]

private theorem isQF_toFormula_relabel {L : Language} {α β : Type*} {n : ℕ}
    {ψ : L.BoundedFormula α n} (h : ψ.IsQF) (g : α ⊕ Fin n → β) : (ψ.toFormula.relabel g).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | of_isAtomic hA => cases hA with
    | equal _ _ => exact BoundedFormula.IsAtomic.equal _ _ |>.isQF
    | rel r _ => exact BoundedFormula.IsAtomic.rel r _ |>.isQF

/-- **Robinson's Quantifier Elimination Theorem for `ACVF`**. -/
theorem robinson_acvf_quantifierElim : acvfTheory.HasQuantifierElimination := by
  rw [Theory.hasQuantifierElimination_iff_ex_isQF]; intro α n ψ hψ_qf
  let I := α ⊕ Fin n; let σ : acvfLang[[I]].Sentence := Formula.equivSentence ψ.ex.toFormula
  let Δ_QF : Set acvfLang[[I]].Sentence := {δ | δ.IsQF}
  have hex : ∃ δ ∈ Δ_QF, (acvfLang.lhomWithConstants I).onTheory acvfTheory ⊨ᵇ σ.iff δ := by
    rw [Theory.exists_mem_iff_of_completeType_sep (Δ := Δ_QF) BoundedFormula.IsQF.top
      BoundedFormula.isQF_bot (fun _ ha _ hb ↦ ha.inf hb) (fun _ ha _ hb ↦ ha.sup hb)]
    intro p q hpq hσp
    obtain ⟨M₁, a₁, rfl⟩ := Theory.exists_modelType_is_realized_in (T := acvfTheory) p
    obtain ⟨M₂, a₂, rfl⟩ := Theory.exists_modelType_is_realized_in (T := acvfTheory) q
    have hqf := Theory.CompleteType.qfEquivalentOnTuples_of_isQF_imp hpq
    have hreal₁ : ψ.ex.toFormula.Realize a₁ := Theory.CompleteType.formula_mem_typeOf.mp hσp
    rw [BoundedFormula.realize_toFormula, BoundedFormula.realize_ex] at hreal₁
    obtain ⟨b, hb⟩ := hreal₁
    obtain ⟨N', _, e, b', hqf'⟩ := acvf_one_step_extension a₁ a₂ hqf b
    let relab : α ⊕ Fin (n + 1) → I ⊕ Unit := fun x ↦ match x with
      | .inl a => Sum.inl (Sum.inl a)
      | .inr j => Fin.lastCases (Sum.inr ()) (fun k ↦ Sum.inl (Sum.inr k)) j
    have hreal_N' : ψ.Realize ((e ∘ a₂) ∘ Sum.inl) (Fin.snoc ((e ∘ a₂) ∘ Sum.inr) b') := by
      have hiff := (FirstOrder.Language.qfEquivalentOnTuples_iff.mp hqf') _
        (isQF_toFormula_relabel hψ_qf relab)
      have hL : (ψ.toFormula.relabel relab).Realize (Sum.elim a₁ fun _ : Unit ↦ b) := by
        rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
        rwa [show ((Sum.elim a₁ fun _ : Unit ↦ b) ∘ relab) ∘ Sum.inl = a₁ ∘ Sum.inl from rfl,
          show ((Sum.elim a₁ fun _ : Unit ↦ b) ∘ relab) ∘ Sum.inr = Fin.snoc (a₁ ∘ Sum.inr) b by
            ext j; refine Fin.lastCases ?_ ?_ j <;> simp [relab] ]
      have hR := hiff.mp hL; rw [Formula.realize_relabel, BoundedFormula.realize_toFormula] at hR
      rwa [show ((Sum.elim (e ∘ a₂) fun _ : Unit ↦ b') ∘ relab) ∘ Sum.inl =
            (e ∘ a₂) ∘ Sum.inl from rfl,
          show ((Sum.elim (e ∘ a₂) fun _ : Unit ↦ b') ∘ relab) ∘ Sum.inr =
            Fin.snoc ((e ∘ a₂) ∘ Sum.inr) b' by
              ext j; refine Fin.lastCases ?_ ?_ j <;> simp [relab] ] at hR
    exact Theory.CompleteType.formula_mem_typeOf.mpr (by
      rw [BoundedFormula.realize_toFormula]
      exact (e.map_boundedFormula ψ.ex (a₂ ∘ Sum.inl) (a₂ ∘ Sum.inr)).mp
        (BoundedFormula.realize_ex.mpr ⟨b', hreal_N'⟩))
  obtain ⟨δ, hδ_qf, hmod⟩ := hex
  refine ⟨BoundedFormula.unshiftFormula (Formula.equivSentence.symm δ),
    hδ_qf.equivSentence_symm.unshiftFormula, ?_⟩
  have hiff₀ : ψ.ex.toFormula ⇔[acvfTheory] Formula.equivSentence.symm δ := by
    rw [Theory.iff_iff_typesWith_eq, _root_.Equiv.apply_symm_apply]
    exact (Theory.onTheory_models_iff_typesWith_eq _ δ).mp hmod
  intro M v xs
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_unshiftFormula,
    ← hiff₀.realize_iff (M := M) (v := Sum.elim v xs),
    BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]

private theorem acvf_natEqZero_iff {K : Type*} [Field K] [FirstOrder.Ring.CompatibleRing K]
    [acvfLang.Structure K] [acvfLHomRing.IsExpansionOn K] (n : ℕ) :
    K ⊨ (acvfRingTerm (acvfNatRingTerm n) ='
      acvfRingTerm (0 : Language.ring.Term (Empty ⊕ Fin 0))) ↔ (n : K) = 0 := by
  rw [acvfRingTerm_def, acvfRingTerm_def]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
    LHom.realize_onTerm, acvf_realize_natRingTerm, FirstOrder.Ring.realize_zero]

private theorem acvf_oneDivNat_iff {K : Type*} [Field K] [FirstOrder.Ring.CompatibleRing K]
    [acvfLang.Structure K] [acvfLHomRing.IsExpansionOn K] (O : ValuationSubring K)
    (hO : ∀ x y : K, RelMap acvfDivRelSym ![x, y] ↔ O.valuation x ≤ O.valuation y) (n : ℕ) :
    K ⊨ acvfDivF (acvfRingTerm (1 : Language.ring.Term (Empty ⊕ Fin 0)))
      (acvfRingTerm (acvfNatRingTerm n)) ↔ 1 ≤ O.valuation (n : K) := by
  rw [acvfDivF_def, acvfRingTerm_def, acvfRingTerm_def]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel₂, LHom.realize_onTerm,
    acvf_realize_natRingTerm, FirstOrder.Ring.realize_one]
  change RelMap acvfDivRelSym ![(1 : K), (n : K)] ↔ _; rw [hO, map_one]

private theorem acvf_models_char_of_valSubring {K : Type*} [Field K] [IsAlgClosed K]
    (O : ValuationSubring K) (hO : O ≠ ⊤) (p q : ℕ)
    (hp0 : p = 0 → CharZero K) (hppos : p ≠ 0 → (p : K) = 0)
    (hq0 : q = 0 → ∀ n : ℕ, 1 ≤ O.valuation ((n + 1 : ℕ) : K))
    (hqpos : q ≠ 0 → ¬ 1 ≤ O.valuation (q : K)) :
    @Theory.Model acvfLang K (acvfStructure O) (acvfTheoryChar p q) := by
  let _ := acvfStructure O
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Ring.compatibleRingOfRing K
  let _ : acvfLHomRing.IsExpansionOn K := ⟨fun _ _ ↦ rfl, fun r _ ↦ r.elim⟩
  have hO_rel : ∀ x y : K, RelMap acvfDivRelSym ![x, y] ↔ O.valuation x ≤ O.valuation y :=
    fun _ _ ↦ Iff.rfl
  rw [acvfTheoryChar_def, Theory.model_union_iff, Theory.model_union_iff]
  refine ⟨⟨acvf_models_of_valSubring O hO, ?_⟩, ?_⟩
  · split_ifs with hp <;> rw [Theory.model_iff]
    · rintro _ ⟨n, rfl⟩; have : CharZero K := hp0 hp
      rw [Sentence.realize_not, acvf_natEqZero_iff]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    · intro φ hφ; rw [Set.mem_singleton_iff.mp hφ, acvf_natEqZero_iff]; exact hppos hp
  · split_ifs with hq <;> rw [Theory.model_iff]
    · rintro _ ⟨n, rfl⟩; rw [acvf_oneDivNat_iff O hO_rel]; exact hq0 hq n
    · intro φ hφ; rw [Set.mem_singleton_iff.mp hφ]
      rw [Sentence.realize_not, acvf_oneDivNat_iff O hO_rel]; exact hqpos hq

private noncomputable def acvfTrivAddVal (F : Type*) [Field F] : AddValuation F (WithTop ℤ) := by
  classical
  exact AddValuation.of (fun x : F ↦ if x = 0 then (⊤ : WithTop ℤ) else 0) (by simp) (by simp)
    (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      by_cases hxy : x + y = 0 <;> simp [hx, hy, hxy])
    (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, mul_eq_zero])

private theorem acvf_ratFunc_algClosure_val (F : Type) [Field F] :
    ∃ (O : ValuationSubring (AlgebraicClosure (RatFunc F))), O ≠ ⊤ ∧
      ∀ c : F, algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) (RatFunc.C c) ∈ O := by
  let w₀ := AddValuation.monomialRatFunc (acvfTrivAddVal F) (0 : F) (1 : ℤ)
  obtain ⟨O, hO_comap⟩ := ValuationSubring.exists_comap_eq
    (L := AlgebraicClosure (RatFunc F)) w₀.valuationSubring
  refine ⟨O, fun htop ↦ ?_, fun c ↦ by
    rw [← ValuationSubring.mem_comap (f := algebraMap (RatFunc F) _), hO_comap,
      AddValuation.mem_valuationSubring_iff, AddValuation.monomialRatFunc_C]
    by_cases hc : c = 0 <;> simp [acvfTrivAddVal, hc]⟩
  have hmem : (RatFunc.X : RatFunc F)⁻¹ ∈ w₀.valuationSubring := by
    rw [← hO_comap, ValuationSubring.mem_comap, htop]; trivial
  rw [AddValuation.mem_valuationSubring_iff, AddValuation.map_inv] at hmem
  have hx : w₀ (RatFunc.X : RatFunc F) = ((1 : ℤ) : WithTop ℤ) := by
    simpa using AddValuation.monomialRatFunc_X_sub_C (acvfTrivAddVal F) (0 : F) (1 : ℤ)
  rw [hx] at hmem
  exact absurd (WithTop.coe_le_coe.mp (hmem : (0 : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ)))
    (by decide)

private theorem acvf_char_satisfiable (p q : ℕ)
    (hpq : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q.Prime) ∨ (p.Prime ∧ q = p)) :
    (acvfTheoryChar p q).IsSatisfiable := by
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, hq⟩ | ⟨hp, hqp⟩
  · let K := AlgebraicClosure (RatFunc ℚ)
    obtain ⟨O, hO, hC⟩ := acvf_ratFunc_algClosure_val ℚ; let _ := acvfStructure O
    have : K ⊨ acvfTheoryChar 0 0 := acvf_models_char_of_valSubring O hO 0 0
      (fun _ ↦ inferInstance) (fun h ↦ absurd rfl h) (fun _ n ↦ by
        have hinv : ((n + 1 : ℕ) : K)⁻¹ ∈ O := by
          rw [show ((n + 1 : ℕ) : K)⁻¹ = algebraMap (RatFunc ℚ) K
            (RatFunc.C ((n + 1 : ℚ)⁻¹)) by rw [← RatFunc.algebraMap_eq_C]; push_cast; simp]
          exact hC _
        rwa [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr
          (O.valuation.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))))] at hinv)
      (fun h ↦ absurd rfl h)
    exact Theory.Model.isSatisfiable K
  · have : Fact q.Prime := ⟨hq⟩; let K := AlgebraicClosure ℚ
    let O₀ := (Rat.padicValuation q).valuationSubring
    obtain ⟨O, hO_comap⟩ := ValuationSubring.exists_comap_eq (L := K) O₀
    have hqinv : (q⁻¹ : ℚ) ∉ O₀ := by
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, Rat.padicValuation_self,
        inv_le_one₀ (zero_lt_iff.mpr WithZero.coe_ne_zero), not_le, ← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr (by omega)
    have hO : O ≠ ⊤ := fun ht ↦ hqinv (by rw [← hO_comap, ValuationSubring.mem_comap, ht]; trivial)
    let _ := acvfStructure O
    have : K ⊨ acvfTheoryChar 0 q := acvf_models_char_of_valSubring O hO 0 q
      (fun _ ↦ inferInstance) (fun h ↦ absurd rfl h) (fun h ↦ absurd h hq.ne_zero) (fun _ ↦ by
        have hqK : ((q : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
        rw [← inv_le_one₀ (zero_lt_iff.mpr (O.valuation.ne_zero_iff.mpr hqK)), ← map_inv₀,
          ValuationSubring.valuation_le_one_iff,
          show ((q : ℕ) : K)⁻¹ = algebraMap ℚ K q⁻¹ by simp,
          ← ValuationSubring.mem_comap (f := algebraMap ℚ K), hO_comap]
        exact hqinv)
    exact Theory.Model.isSatisfiable K
  · have : Fact p.Prime := ⟨hp⟩; let K := AlgebraicClosure (RatFunc (ZMod p))
    obtain ⟨O, hO, _⟩ := acvf_ratFunc_algClosure_val (ZMod p)
    have hpK : (p : K) = 0 := by
      rw [show (p : K) = algebraMap (ZMod p) K (p : ZMod p) by simp, ZMod.natCast_self, map_zero]
    let _ := acvfStructure O
    have : K ⊨ acvfTheoryChar p p := acvf_models_char_of_valSubring O hO p p
      (fun h ↦ absurd h hp.ne_zero) (fun _ ↦ hpK) (fun h ↦ absurd h hp.ne_zero)
      (fun _ ↦ by rw [hpK, map_zero]; exact not_le.mpr (zero_lt_one' O.ValueGroup))
    rw [hqp]; exact Theory.Model.isSatisfiable K

private theorem acvf_int_val_le_one {M : Type} [Field M] (O : ValuationSubring M) (z : ℤ) :
    O.valuation (z : M) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff]
  have hnat : ∀ n : ℕ, (n : M) ∈ O := fun n ↦ by
    induction n with | zero => simp | succ k ih => rw [Nat.cast_succ]; exact add_mem ih O.one_mem
  rcases Int.natAbs_eq z with h | h
  · rw [h, Int.cast_natCast]; exact hnat _
  · rw [h, Int.cast_neg, Int.cast_natCast]; exact neg_mem (hnat _)

private theorem acvf_int_val_eq_one_of_not_dvd {L : Type} [Field L] (O : ValuationSubring L)
    {p : ℕ} (hp : p.Prime) (hp_lt : O.valuation (p : L) < 1) {z : ℤ} (hnd : ¬ (p : ℤ) ∣ z) :
    O.valuation (z : L) = 1 := by
  have hgcd : Int.gcd z p = 1 :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦ hnd (Int.natCast_dvd.mpr h)).symm
  have hcast : (z : L) * (z.gcdA p : L) + (p : L) * (z.gcdB p : L) = 1 := by
    have h := Int.gcd_eq_gcd_ab z p; rw [hgcd] at h
    simpa using congrArg (Int.cast : ℤ → L) h.symm
  have hpterm : O.valuation ((p : L) * (z.gcdB p : L)) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (acvf_int_val_le_one O _) zero_le).trans_lt
      (by simpa using hp_lt)
  have hzunit : 1 ≤ O.valuation ((z : L) * (z.gcdA p : L)) := by
    by_contra hlt; push Not at hlt
    have h1 : O.valuation (1 : L) < 1 :=
      hcast ▸ (O.valuation.map_add _ _).trans_lt (max_lt hlt hpterm)
    rw [map_one] at h1; exact lt_irrefl 1 h1
  exact le_antisymm (acvf_int_val_le_one O z) (hzunit.trans ((map_mul O.valuation _ _).trans_le
    (by simpa using mul_le_mul_of_nonneg_left (acvf_int_val_le_one O (z.gcdA p)) zero_le)))

private theorem acvf_model_char_props (M : Type) [acvfLang.Structure M] [M ⊨ acvfTheory]
    (p q : ℕ) [M ⊨ acvfTheoryChar p q]
    (hpq : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q.Prime) ∨ (p.Prime ∧ q = p)) :
    let _ : Field M := acvfField M
    ringChar M = p ∧
    (∀ O : ValuationSubring M,
      (∀ x y : M, RelMap acvfDivRelSym ![x, y] ↔ O.valuation x ≤ O.valuation y) →
      (q = 0 → ∀ z : ℤ, z ≠ 0 → O.valuation (z : M) = 1) ∧
      (q.Prime → O.valuation (q : M) < 1)) := by
  let _ : Field M := acvfField M; let _ : Language.ring.Structure M := acvfRingStruct M
  let _ : FirstOrder.Ring.CompatibleRing M := acvfCompatRing M
  let _ : acvfLHomRing.IsExpansionOn M := acvf_lhom_ring_exp M
  have hmem : ∀ φ ∈ acvfTheoryChar p q, M ⊨ φ := fun φ hφ ↦ Theory.realize_sentence_of_mem _ hφ
  have hrc : ringChar M = p := by
    by_cases hp0 : p = 0
    · subst hp0; refine (CharP.ringChar_zero_iff_CharZero M).mpr ⟨fun a b hab ↦ ?_⟩
      wlog hlt : a < b
      · rcases lt_or_eq_of_le (not_lt.mp hlt) with hba | rfl
        · exact (this M q hpq hmem b a hab.symm hba).symm
        · rfl
      exfalso; let n := b - a - 1
      have hs := hmem (∼(acvfRingTerm (acvfNatRingTerm (n + 1)) ='
        acvfRingTerm (0 : Language.ring.Term (Empty ⊕ Fin 0)))) (by
        rw [acvfTheoryChar_def]; split_ifs <;> simp_all [Set.mem_range])
      rw [Sentence.realize_not, acvf_natEqZero_iff] at hs
      exact hs (by
        calc ((n + 1 : ℕ) : M) = ((n + 1 + a : ℕ) : M) - (a : M) := by push_cast; ring
          _ = (b : M) - (a : M) := by rw [show n + 1 + a = b by omega]
          _ = 0 := sub_eq_zero.mpr hab.symm)
    · have hp_pr : p.Prime := by rcases hpq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
      have hs := hmem (acvfRingTerm (acvfNatRingTerm p) ='
        acvfRingTerm (0 : Language.ring.Term (Empty ⊕ Fin 0))) (by
        rw [acvfTheoryChar_def]; split_ifs <;> simp_all)
      rw [acvf_natEqZero_iff] at hs; exact CharP.ringChar_of_prime_eq_zero hp_pr hs
  refine ⟨hrc, fun O hO ↦ ⟨fun hq0 z hz ↦ ?_, fun hq_pr ↦ ?_⟩⟩
  · have hnat : 1 ≤ O.valuation (z.natAbs : M) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hz)
      have hs := hmem (acvfDivF (acvfRingTerm (1 : Language.ring.Term (Empty ⊕ Fin 0)))
        (acvfRingTerm (acvfNatRingTerm (k + 1)))) (by
        rw [acvfTheoryChar_def]; split_ifs <;> simp_all [Set.mem_range])
      rw [acvf_oneDivNat_iff O hO] at hs; exact hk ▸ hs
    apply le_antisymm (acvf_int_val_le_one O z)
    rcases Int.natAbs_eq z with h | h
    · rw [h, Int.cast_natCast]; exact hnat
    · rw [h, Int.cast_neg, Int.cast_natCast, O.valuation.map_neg]; exact hnat
  · have hs := hmem (∼(acvfDivF (acvfRingTerm (1 : Language.ring.Term (Empty ⊕ Fin 0)))
      (acvfRingTerm (acvfNatRingTerm q)))) (by
      rw [acvfTheoryChar_def]; split_ifs <;> simp_all [hq_pr.ne_zero])
    rw [Sentence.realize_not, acvf_oneDivNat_iff O hO, not_le] at hs; exact hs

private def acvfRingFuncEval : ∀ {k}, FirstOrder.ringFunc k → (Fin k → ℤ) → ℤ
  | _, .zero, _ => 0 | _, .one, _ => 1 | _, .neg, z => -(z 0)
  | _, .add, z => z 0 + z 1 | _, .mul, z => z 0 * z 1

private theorem acvf_funMap_int {L : Type*} [Field L] [FirstOrder.Ring.CompatibleRing L]
    [acvfLang.Structure L]
    (hfL : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → L),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs)
    {k} (g : FirstOrder.ringFunc k) (zs : Fin k → ℤ) :
    funMap (L := acvfLang) (Sum.inl g) (fun i ↦ (zs i : L)) =
      ((acvfRingFuncEval g zs : ℤ) : L) := by
  rw [hfL]; cases g <;> simp [FirstOrder.Ring.CompatibleRing.funMap_zero,
    FirstOrder.Ring.CompatibleRing.funMap_one, FirstOrder.Ring.CompatibleRing.funMap_neg,
    FirstOrder.Ring.CompatibleRing.funMap_add, FirstOrder.Ring.CompatibleRing.funMap_mul,
    acvfRingFuncEval]

/-- **Completeness of `ACVF_{p,q}`**: fixing `(char K, char k) = (p, q)` gives a complete
theory. -/
theorem robinson_acvf_complete_char (p q : ℕ)
    (hpq : (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q.Prime) ∨ (p.Prime ∧ q = p)) :
    (acvfTheoryChar p q).IsComplete := by
  classical
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  refine ⟨acvf_char_satisfiable p q hpq, fun M N ↦ ?_⟩
  let _ : (M : Type) ⊨ acvfTheory := Theory.Model.mono inferInstance (acvfTheory_subset_char p q)
  let _ : (N : Type) ⊨ acvfTheory := Theory.Model.mono inferInstance (acvfTheory_subset_char p q)
  let _ : Field M := acvfField M; let _ : Field N := acvfField N
  let _ : Language.ring.Structure M := acvfRingStruct M
  let _ : Language.ring.Structure N := acvfRingStruct N
  let _ : FirstOrder.Ring.CompatibleRing M := acvfCompatRing M
  let _ : FirstOrder.Ring.CompatibleRing N := acvfCompatRing N
  have hfM : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → M),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs := fun _ _ ↦ rfl
  have hfN : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → N),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs := fun _ _ ↦ rfl
  obtain ⟨O_M, _, hO_M⟩ := acvf_extract_valSubring M
  obtain ⟨O_N, _, hO_N⟩ := acvf_extract_valSubring N
  obtain ⟨hrcM, hvalM⟩ := acvf_model_char_props M p q hpq
  obtain ⟨hrcN, hvalN⟩ := acvf_model_char_props N p q hpq
  have hcpM : CharP M p := by have h := ringChar.charP M; rwa [hrcM] at h
  have hcpN : CharP N p := by have h := ringChar.charP N; rwa [hrcN] at h
  have hint_eq : ∀ z₁ z₂ : ℤ, (z₁ : M) = (z₂ : M) ↔ (z₁ : N) = (z₂ : N) := fun z₁ z₂ ↦ by
    rw [← sub_eq_zero, ← sub_eq_zero (a := (z₁ : N)), ← Int.cast_sub, ← Int.cast_sub,
      CharP.intCast_eq_zero_iff M p, CharP.intCast_eq_zero_iff N p]
  have hint_val : ∀ z₁ z₂ : ℤ,
      O_M.valuation (z₁ : M) ≤ O_M.valuation (z₂ : M) ↔
        O_N.valuation (z₁ : N) ≤ O_N.valuation (z₂ : N) := fun z₁ z₂ ↦ by
    by_cases h1 : z₁ = 0; · subst h1; simp
    by_cases h2 : z₂ = 0; · subst h2; simpa using hint_eq z₁ 0
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, hq_pr⟩ | ⟨hp_pr, _⟩
    · rw [(hvalM O_M hO_M).1 rfl z₁ h1, (hvalM O_M hO_M).1 rfl z₂ h2,
        (hvalN O_N hO_N).1 rfl z₁ h1, (hvalN O_N hO_N).1 rfl z₂ h2]; simp
    · have hq_pow : ∀ {L : Type} [Field L] (O : ValuationSubring L)
          (hqlt : O.valuation (q : L) < 1) (z : ℤ), z ≠ 0 →
          O.valuation (z : L) = O.valuation (q : L) ^ padicValInt q z := fun O hqlt z hz ↦ by
        obtain ⟨m, hm⟩ := padicValInt_dvd (p := q) z
        have hm_nd : ¬ (q : ℤ) ∣ m := fun ⟨t, ht⟩ ↦ by
          have hdvd : (q : ℤ) ^ (padicValInt q z + 1) ∣ z := by
            refine ⟨t, ?_⟩; (conv_lhs => rw [hm, ht]); rw [pow_succ]; ring
          rcases (padicValInt_dvd_iff_of_ne_one hq_pr.ne_one _ z).mp hdvd with hz0 | hle
          · exact hz hz0
          · omega
        conv_lhs => rw [hm, Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_pow,
          acvf_int_val_eq_one_of_not_dvd O hq_pr hqlt hm_nd, mul_one]
      have hqM_lt := (hvalM O_M hO_M).2 hq_pr; have hqN_lt := (hvalN O_N hO_N).2 hq_pr
      have hqM_pos : 0 < O_M.valuation (q : M) := zero_lt_iff.mpr (O_M.valuation.ne_zero_iff.mpr
        ((CharP.cast_eq_zero_iff M 0 q).not.mpr (by simpa using hq_pr.ne_zero)))
      have hqN_pos : 0 < O_N.valuation (q : N) := zero_lt_iff.mpr (O_N.valuation.ne_zero_iff.mpr
        ((CharP.cast_eq_zero_iff N 0 q).not.mpr (by simpa using hq_pr.ne_zero)))
      have hpow : ∀ {L : Type} [Field L] (O : ValuationSubring L) (h0 : 0 < O.valuation (q : L))
          (h1 : O.valuation (q : L) < 1) (a b : ℕ),
          O.valuation (q : L) ^ a ≤ O.valuation (q : L) ^ b ↔ b ≤ a := fun _ h0 h1 a b ↦
        ⟨fun h ↦ le_of_not_gt fun hab ↦ not_le_of_gt (pow_lt_pow_right_of_lt_one₀ h0 h1 hab) h,
          fun h ↦ pow_le_pow_of_le_one h0.le h1.le h⟩
      rw [hq_pow O_M hqM_lt z₁ h1, hq_pow O_M hqM_lt z₂ h2, hq_pow O_N hqN_lt z₁ h1,
        hq_pow O_N hqN_lt z₂ h2, hpow O_M hqM_pos hqM_lt, hpow O_N hqN_pos hqN_lt]
    · have hpM : O_M.valuation (p : M) < 1 := by
        rw [CharP.cast_eq_zero, map_zero]; exact zero_lt_one' _
      have hpN : O_N.valuation (p : N) < 1 := by
        rw [CharP.cast_eq_zero, map_zero]; exact zero_lt_one' _
      by_cases hd1 : (p : ℤ) ∣ z₁
      · simp [(CharP.intCast_eq_zero_iff M p z₁).mpr hd1,
        (CharP.intCast_eq_zero_iff N p z₁).mpr hd1]
      · rw [acvf_int_val_eq_one_of_not_dvd O_M hp_pr hpM hd1,
          acvf_int_val_eq_one_of_not_dvd O_N hp_pr hpN hd1]
        by_cases hd2 : (p : ℤ) ∣ z₂
        · simp [(CharP.intCast_eq_zero_iff M p z₂).mpr hd2,
            (CharP.intCast_eq_zero_iff N p z₂).mpr hd2]
        · rw [acvf_int_val_eq_one_of_not_dvd O_M hp_pr hpM hd2,
            acvf_int_val_eq_one_of_not_dvd O_N hp_pr hpN hd2]; simp
  let S : acvfLang.Substructure M := Substructure.closure acvfLang ∅
  have hS_int : ∀ x : S, ∃ z : ℤ, (z : M) = x := fun ⟨x, hx⟩ ↦
    Substructure.closure_induction (p := fun y : M ↦ ∃ z : ℤ, (z : M) = y) hx
      (fun _ h ↦ False.elim h) fun {k} f xs hxs ↦ by
        rcases f with f | f; swap; · exact f.elim
        let f' : FirstOrder.ringFunc k := f; let zs : Fin k → ℤ := fun i ↦ (hxs i).choose
        have hxs_eq : xs = fun i ↦ (zs i : M) := funext fun i ↦ (hxs i).choose_spec.symm
        exact ⟨acvfRingFuncEval f' zs, by
          change _ = funMap (L := acvfLang) (Sum.inl f') xs; rw [hxs_eq, acvf_funMap_int hfM]⟩
  let fMap : S → N := fun x ↦ ((hS_int x).choose : N)
  have hfMap_eq : ∀ (x : S) (z : ℤ), (z : M) = x → fMap x = (z : N) := fun x z hz ↦
    (hint_eq _ z).mp ((hS_int x).choose_spec.trans hz.symm)
  let emb : S ↪[acvfLang] N :=
    { toFun := fMap
      inj' := fun x y hxy ↦ by
        obtain ⟨z₁, hz₁⟩ := hS_int x; obtain ⟨z₂, hz₂⟩ := hS_int y
        rw [hfMap_eq x z₁ hz₁, hfMap_eq y z₂ hz₂] at hxy
        exact Subtype.ext (hz₁.symm.trans (((hint_eq z₁ z₂).mpr hxy).trans hz₂))
      map_fun' := fun {k} g xs ↦ by
        rcases g with g | g; swap; · exact g.elim
        let g' : FirstOrder.ringFunc k := g; let zs : Fin k → ℤ := fun i ↦ (hS_int (xs i)).choose
        have hxs_eq : (fun i ↦ ((xs i : S) : M)) = fun i ↦ (zs i : M) :=
          funext fun i ↦ (hS_int (xs i)).choose_spec.symm
        have hM : ((funMap (L := acvfLang) (Sum.inl g') xs : S) : M) =
            ((acvfRingFuncEval g' zs : ℤ) : M) := by
          change funMap (L := acvfLang) (Sum.inl g') (fun i ↦ ((xs i : S) : M)) = _
          rw [hxs_eq, acvf_funMap_int hfM]
        rw [hfMap_eq _ _ hM.symm]; exact (acvf_funMap_int hfN g' zs).symm
      map_rel' := fun {k} r xs ↦ by
        rcases r with r | r; · exact r.elim
        cases r; obtain ⟨z₁, hz₁⟩ := hS_int (xs 0); obtain ⟨z₂, hz₂⟩ := hS_int (xs 1)
        have h1 : (fun i ↦ fMap (xs i)) = ![(z₁ : N), (z₂ : N)] := by
          ext i; fin_cases i <;> [exact hfMap_eq _ _ hz₁; exact hfMap_eq _ _ hz₂]
        have h2 : (fun i ↦ ((xs i : S) : M)) = ![(z₁ : M), (z₂ : M)] := by
          ext i; fin_cases i <;> [exact hz₁.symm; exact hz₂.symm]
        change RelMap acvfDivRelSym (fun i ↦ fMap (xs i)) ↔
          RelMap acvfDivRelSym (fun i ↦ ((xs i : S) : M))
        rw [h1, h2, hO_N, hO_M, hint_val] }
  have hpe :=
    (robinson_acvf_quantifierElim.mono (acvfTheory_subset_char p q)).isPartialElementaryMap emb
  rw [FirstOrder.Language.isPartialElementaryMap_iff] at hpe
  rw [FirstOrder.Language.elementarilyEquivalent_iff]; intro φ
  have h := hpe 0 (φ.relabel Empty.elim) Fin.elim0
  change (φ.relabel Empty.elim).Realize (Subtype.val ∘ Fin.elim0) ↔
    (φ.relabel Empty.elim).Realize (emb ∘ Fin.elim0) at h
  rw [Formula.realize_relabel, Formula.realize_relabel, Function.comp_assoc,
    Function.comp_assoc] at h
  exact (iff_of_eq (congrArg (Formula.Realize φ) (Subsingleton.elim _ _))).trans
    (h.trans (iff_of_eq (congrArg (Formula.Realize φ) (Subsingleton.elim _ _))))

private theorem acvf_qf_formula_isFiniteUnionOfSwissCheeses {K : Type*} [Field K] [IsAlgClosed K]
    (O : ValuationSubring K) (ψ : acvfLang.Formula ((Set.univ : Set K) ⊕ Fin 1)) (hψ : ψ.IsQF) :
    let _ := acvfStructure O
    IsFiniteUnionOfSwissCheeses O {x : K | ψ.Realize (Sum.elim Subtype.val fun _ : Fin 1 ↦ x)} := by
  let _ := acvfStructure O
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Ring.compatibleRingOfRing K
  have hfK : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → K),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs := fun _ _ ↦ rfl
  let reIdx : ((Set.univ : Set K) ⊕ Fin 1) ⊕ Fin 0 → (Set.univ : Set K) ⊕ Unit :=
    Sum.elim (Sum.elim Sum.inl fun _ ↦ Sum.inr ()) Fin.elim0
  let pOf (t : acvfLang.Term (((Set.univ : Set K) ⊕ Fin 1) ⊕ Fin 0)) : K[X] :=
    acvfTermToPoly (Subtype.val : ↥(Set.univ : Set K) → K) (t.relabel reIdx)
  have hpoly : ∀ t x,
      t.realize (Sum.elim (Sum.elim Subtype.val fun _ : Fin 1 ↦ x) default) = (pOf t).eval x := by
    intro t x
    have h := acvfTermToPoly_realize hfK (RingHom.id K)
      (Subtype.val : ↥(Set.univ : Set K) → K) x (t.relabel reIdx)
    rw [Term.realize_relabel] at h
    have hc : Sum.elim (RingHom.id K ∘ (Subtype.val : ↥(Set.univ : Set K) → K)) (fun _ ↦ x) ∘
        reIdx = Sum.elim (Sum.elim Subtype.val fun _ : Fin 1 ↦ x) default := by
      ext u; rcases u with (c | i) | j <;> first | rfl | exact j.elim0
    rw [hc, Polynomial.map_id] at h; exact h
  induction hψ with
  | falsum => exact swissCheese_empty O
  | @imp ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    have hEq : {x : K | Formula.Realize (ψ₁.imp ψ₂) (Sum.elim Subtype.val fun _ : Fin 1 ↦ x)} =
        {x : K | Formula.Realize ψ₁ (Sum.elim Subtype.val fun _ : Fin 1 ↦ x)}ᶜ ∪
          {x : K | Formula.Realize ψ₂ (Sum.elim Subtype.val fun _ : Fin 1 ↦ x)} := by
      ext x; simp [Formula.Realize, BoundedFormula.realize_imp, imp_iff_not_or]
    change IsFiniteUnionOfSwissCheeses O _
    rw [hEq]; exact swissCheese_union (swissCheese_compl ih₁) ih₂
  | of_isAtomic hA => cases hA with
    | equal t₁ t₂ =>
      have hEq : {x : K | (t₁.bdEqual t₂).Realize
          (Sum.elim Subtype.val fun _ : Fin 1 ↦ x) default} =
          {x : K | (pOf t₁).eval x = (pOf t₂).eval x} := by
        ext x; simp only [Set.mem_ofPred_eq, BoundedFormula.realize_bdEqual, hpoly]
      change IsFiniteUnionOfSwissCheeses O {x : K | (t₁.bdEqual t₂).Realize _ default}
      rw [hEq]; exact acvf_atomic_eq_isFiniteUnionOfSwissCheeses O _ _
    | rel r ts =>
      rcases r with r | r; · exact r.elim
      cases r
      have hEq : {x : K | (BoundedFormula.rel (Sum.inr AcvfDivRel.div : acvfLang.Relations 2)
          ts).Realize (Sum.elim Subtype.val fun _ : Fin 1 ↦ x) default} =
          {x : K | O.valuation ((pOf (ts 0)).eval x) ≤ O.valuation ((pOf (ts 1)).eval x)} := by
        ext x; simp only [Set.mem_ofPred_eq]
        have hts : (fun i ↦ (ts i).realize (Sum.elim (Sum.elim Subtype.val fun _ : Fin 1 ↦ x)
            default)) = ![(pOf (ts 0)).eval x, (pOf (ts 1)).eval x] := by
          ext i; fin_cases i <;> [exact hpoly (ts 0) x; exact hpoly (ts 1) x]
        change RelMap acvfDivRelSym (fun i ↦ (ts i).realize _) ↔ _; rw [hts]; rfl
      change IsFiniteUnionOfSwissCheeses O {x : K | (BoundedFormula.rel _ ts).Realize _ default}
      rw [hEq]; exact acvf_atomic_div_isFiniteUnionOfSwissCheeses O _ _

private theorem acvf_definable_biUnion {K α : Type*} [acvfLang.Structure K]
    (t : Finset α) (f : α → Set K)
    (hf : ∀ i ∈ t, (Set.univ : Set K).Definable acvfLang {v : Fin 1 → K | v 0 ∈ f i}) :
    (Set.univ : Set K).Definable acvfLang {v : Fin 1 → K | v 0 ∈ ⋃ i ∈ t, f i} := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [show {v : Fin 1 → K | v 0 ∈ ⋃ i ∈ (∅ : Finset α), f i} = ∅ by ext; simp]
    exact Set.definable_empty
  | @insert a t _ ih =>
    rw [show {v : Fin 1 → K | v 0 ∈ ⋃ i ∈ insert a t, f i} =
      {v : Fin 1 → K | v 0 ∈ f a} ∪ {v : Fin 1 → K | v 0 ∈ ⋃ i ∈ t, f i} by ext; simp]
    exact (hf a (Finset.mem_insert_self a t)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Holly's Swiss-Cheese Theorem**: 1-variable definable sets in `ACVF` are finite unions of
Swiss cheeses. -/
theorem robinson_acvf_swissCheese_definable {K : Type*} [Field K] [IsAlgClosed K]
    (O : ValuationSubring K) (hO : O ≠ ⊤) (A : Set K) :
    let _ := acvfStructure O
    (Set.univ : Set K).Definable acvfLang {v : Fin 1 → K | v 0 ∈ A} ↔
      IsFiniteUnionOfSwissCheeses O A := by
  classical
  let _ := acvfStructure O
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Ring.compatibleRingOfRing K
  let _ : K ⊨ acvfTheory := acvf_models_of_valSubring O hO
  have hfK : ∀ {k} (g : FirstOrder.ringFunc k) (xs : Fin k → K),
      funMap (L := acvfLang) (Sum.inl g) xs = funMap (L := Language.ring) g xs := fun _ _ ↦ rfl
  constructor
  · intro hdef; rw [Set.definable_iff_exists_formula_sum] at hdef; obtain ⟨φ, hφ_eq⟩ := hdef
    obtain ⟨ψ, hψ_qf, hψ_iff⟩ := (robinson_acvf_quantifierElim.structure_of_model K).exists_isQF φ
    have hEq : A = {x : K | Formula.Realize ψ (Sum.elim Subtype.val fun _ : Fin 1 ↦ x)} := by
      ext x; change (fun _ : Fin 1 ↦ x) ∈ {v : Fin 1 → K | v 0 ∈ A} ↔ _
      rw [hφ_eq]; simp only [Set.mem_ofPred_eq]
      exact hψ_iff (Sum.elim Subtype.val fun _ : Fin 1 ↦ x) default
    rw [hEq]; exact acvf_qf_formula_isFiniteUnionOfSwissCheeses O ψ hψ_qf
  · intro hA
    obtain ⟨s, rfl⟩ := (isFiniteUnionOfSwissCheeses_iff O A).mp hA
    have hball : ∀ B : ValBall O,
        (Set.univ : Set K).Definable acvfLang {v : Fin 1 → K | v 0 ∈ B.carrier} := fun B ↦ by
      have hsubT : ∀ (a : K) (v : Fin 1 → K),
          (acvfSubTerm (Sum.inr (0 : Fin 1))
            (Sum.inl (⟨a, trivial⟩ : (Set.univ : Set K)))).realize (Sum.elim Subtype.val v) =
            v 0 - a := fun a v ↦
        acvfSubTerm_realize hfK (Sum.elim Subtype.val v) (Sum.inr 0)
          (Sum.inl (⟨a, trivial⟩ : (Set.univ : Set K)))
      cases B with
      | univ =>
        simp only [valBall_carrier_univ, Set.mem_univ, Set.ofPred_true]
        exact Set.definable_univ
      | closed a γ =>
        obtain ⟨d, rfl⟩ := O.valuation_surjective γ; rw [Set.definable_iff_exists_formula_sum]
        refine ⟨acvfDivRelSym.formula₂
          (acvfSubTerm (Sum.inr (0 : Fin 1)) (Sum.inl (⟨a, trivial⟩ : (Set.univ : Set K))))
          (Term.var (Sum.inl ⟨d, trivial⟩)), ?_⟩
        ext v; simp only [Set.mem_ofPred_eq, valBall_carrier_closed, Formula.realize_rel₂, hsubT,
          Term.realize_var, Sum.elim_inl]; rfl
      | openB a γ =>
        obtain ⟨d, rfl⟩ := O.valuation_surjective γ; rw [Set.definable_iff_exists_formula_sum]
        refine ⟨∼(acvfDivRelSym.formula₂ (Term.var (Sum.inl ⟨d, trivial⟩))
          (acvfSubTerm (Sum.inr (0 : Fin 1)) (Sum.inl (⟨a, trivial⟩ : (Set.univ : Set K))))), ?_⟩
        ext v; simp only [Set.mem_ofPred_eq, valBall_carrier_openB, Formula.realize_not,
          Formula.realize_rel₂, hsubT, Term.realize_var, Sum.elim_inl]; exact lt_iff_not_ge
    refine acvf_definable_biUnion s _ fun S _ ↦ ?_
    have hEq : {v : Fin 1 → K | v 0 ∈ S.carrier} =
        {v : Fin 1 → K | v 0 ∈ S.outer.carrier} \
          {v : Fin 1 → K | v 0 ∈ ⋃ H ∈ S.holes, H.carrier} := by
      ext v; simp [swissCheese_carrier_def]
    rw [hEq]; exact (hball S.outer).sdiff (acvf_definable_biUnion S.holes _ fun H _ ↦ hball H)

/-- **Robinson QE, Completeness of `ACVF_{p,q}`, and Holly's Swiss-Cheese Theorem**. -/
theorem robinson_acvf_swissCheese_quantifierElim.{u} :
    acvfTheory.HasQuantifierElimination ∧
    (∀ p q : ℕ, (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q.Prime) ∨ (p.Prime ∧ q = p) →
      (acvfTheoryChar p q).IsComplete) ∧
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (O : ValuationSubring K), O ≠ ⊤ →
      ∀ A : Set K,
        let _ := acvfStructure O
        (Set.univ : Set K).Definable acvfLang {v : Fin 1 → K | v 0 ∈ A} ↔
          IsFiniteUnionOfSwissCheeses O A) :=
  ⟨robinson_acvf_quantifierElim, robinson_acvf_complete_char,
    fun _ _ _ O hO A ↦ robinson_acvf_swissCheese_definable O hO A⟩

/-- Every valuation subring `O` of an algebraically closed field `K` is Henselian (via degree-1
minimal polynomials in finite extensions), hence satisfies
`henselianValuedField_newtonPolygon_lift`, combined with Robinson QE, completeness of
`ACVF_{p,q}`, and Swiss-cheese definability. -/
theorem acvf_henselian_newtonLift_and_qe.{u, v} :
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (O : ValuationSubring K), HenselianLocalRing O) ∧
    (∀ (K : Type u) (Γ₀ : Type v) [Field K] [IsAlgClosed K]
      [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
      (f : v.valuationSubring[X]) (a₀ : v.valuationSubring),
      v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2 →
      let fK := f.map v.valuationSubring.subtype
      let d₀ : K := (f.derivative.eval a₀ : v.valuationSubring)
      ∃! a : v.valuationSubring,
        f.IsRoot a ∧ v ((a : K) - (a₀ : K)) < v d₀ ∧
        v ((a : K) - (a₀ : K)) * v d₀ = v ((f.eval a₀ : v.valuationSubring) : K) ∧
        v ((f.derivative.eval a : v.valuationSubring) : K) = v d₀ ∧
        ∀ n : ℕ,
          newtonIter fK (a₀ : K) n ∈ v.valuationSubring ∧
          v (fK.derivative.eval (newtonIter fK (a₀ : K) n)) = v d₀ ∧
          v (fK.eval (newtonIter fK (a₀ : K) (n + 1))) * v d₀ ^ 2 ≤
            v (fK.eval (newtonIter fK (a₀ : K) n)) ^ 2 ∧
          v ((a : K) - newtonIter fK (a₀ : K) n) * v d₀ =
            v (fK.eval (newtonIter fK (a₀ : K) n))) ∧
    acvfTheory.HasQuantifierElimination ∧
    (∀ p q : ℕ, (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q.Prime) ∨ (p.Prime ∧ q = p) →
      (acvfTheoryChar p q).IsComplete) ∧
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (O : ValuationSubring K), O ≠ ⊤ →
      ∀ A : Set K,
        let _ := acvfStructure O
        (Set.univ : Set K).Definable acvfLang {v : Fin 1 → K | v 0 ∈ A} ↔
          IsFiniteUnionOfSwissCheeses O A) := by
  have hHens : ∀ (K : Type u) [Field K] [IsAlgClosed K] (O : ValuationSubring K),
      HenselianLocalRing O := fun K _ _ O ↦
    (ValuationSubring.henselianLocalRing_iff_forall_finite_comap_eq O).mpr
      fun L _ _ _ O₁ O₂ h₁ h₂ ↦ by
        have hsurj : Function.Surjective (algebraMap K L) := fun x ↦ by
          have hint : IsIntegral K x := (Algebra.IsIntegral.of_finite K L).isIntegral x
          have hdeg1 : (minpoly K x).degree = 1 :=
            IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint)
          have hmin : minpoly K x = Polynomial.X + Polynomial.C ((minpoly K x).coeff 0) := by
            have heq := Polynomial.eq_X_add_C_of_degree_eq_one hdeg1
            rwa [(minpoly.monic hint).leadingCoeff, map_one, one_mul] at heq
          refine ⟨-((minpoly K x).coeff 0), ?_⟩
          have haev := minpoly.aeval K x
          rw [hmin, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_comm] at haev
          rw [map_neg]
          exact neg_eq_of_add_eq_zero_right haev
        ext x
        obtain ⟨k, rfl⟩ := hsurj x
        rw [← ValuationSubring.mem_comap (f := algebraMap K L), h₁, ← h₂,
          ValuationSubring.mem_comap]
  exact ⟨hHens,
    fun K Γ₀ _ _ _ v f a₀ hlt ↦
      let _ : HenselianLocalRing v.valuationSubring := hHens K v.valuationSubring
      henselianValuedField_newtonPolygon_lift v f a₀ hlt,
    robinson_acvf_quantifierElim, robinson_acvf_complete_char,
    fun _ _ _ O hO A ↦ robinson_acvf_swissCheese_definable O hO A⟩

end ACVFQuantifierElimination

end ModelTheory.MorleyKPTValued
