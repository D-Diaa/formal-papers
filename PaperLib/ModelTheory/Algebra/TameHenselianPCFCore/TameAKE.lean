module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.TameAKESat
public import PaperLib.RingTheory.Valuation.Defectless

import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.AnscombeFehmPreservation
import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.OstrowskiTame
import PaperLib.RingTheory.Henselization.Valuation
import PaperLib.RingTheory.Valuation.GaloisDefect
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology

/-!
# Henselization Lifting, Relative Algebraic Closure, and Elementary Subfields for AKE

This module develops Henselization isomorphism lifting, relative algebraic closure criteria,
elementary substructures of fields and countable elementary embeddings between coefficient fields,
and preservation of value-group divisibility and Henselianity under countable monotone unions,
all under standard Lean axioms. It publicly re-exports `TameAKESat`.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open IsLocalRing Polynomial ValuationSubring
open scoped Pointwise

open FirstOrder.ValuedField
open PaperLib.ValuationSubring PaperLib.Field

namespace PaperLib.FirstOrder.ValuedField

/-! ### Relative Algebraic Closure, Henselization Lifting, and Elementary Subfields -/

section HenselizationAndAlgebraic

private abbrev RStr (R : Type*) [_root_.CommRing R] : Language.ring.Structure R :=
  (FirstOrder.Ring.compatibleRingOfRing R).toStructure

private abbrev REq {R₁ : Type u} {R₂ : Type v} [_root_.CommRing R₁] [_root_.CommRing R₂]
    {I : Type*} (v₁ : I → R₁) (v₂ : I → R₂) : Prop :=
  @Language.ElementarilyEquivalentOnTuples Language.ring R₁ R₂ (RStr R₁) (RStr R₂) I v₁ v₂

private def powRingTerm {α : Type*} : ℕ → Language.ring.Term α → Language.ring.Term α
  | 0, _ => 1 | n + 1, t => t * powRingTerm n t

private lemma realize_powRingTerm {K : Type*} [_root_.CommRing K] {α : Type*}
    (n : ℕ) (t : Language.ring.Term α) (v : α → K) :
    @Term.realize _ K (RStr K) _ v (powRingTerm n t) = (@Term.realize _ K (RStr K) _ v t) ^ n := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K; induction n with
  | zero => simp [powRingTerm]
  | succ n ih => simp [powRingTerm, FirstOrder.Ring.realize_mul, ih, pow_succ']

private def polyTermFin {α : Type*} (c : ℕ → α) (x : Language.ring.Term (α ⊕ Fin 1)) :
    ℕ → Language.ring.Term (α ⊕ Fin 1)
  | 0 => 0 | n + 1 => polyTermFin c x n + Term.var (Sum.inl (c n)) * powRingTerm n x

private lemma realize_polyTermFin {R : Type*} [_root_.CommRing R] {α : Type*} (v : α → R)
    (c : ℕ → α) (r : R) (n : ℕ) :
    @Term.realize _ R (RStr R) _ (Sum.elim v (fun _ : Fin 1 ↦ r)) (polyTermFin c (&0) n) =
      ∑ i ∈ Finset.range n, v (c i) * r ^ i := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R; induction n with
  | zero => simp [polyTermFin]
  | succ n ih =>
    rw [polyTermFin, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul, ih,
      realize_powRingTerm, Finset.sum_range_succ]; rfl

/-- A ring homomorphism into a characteristic-zero semiring forces characteristic zero on
the domain. -/
theorem charZero_of_ringHom {R S : Type*} [_root_.Semiring R] [_root_.Semiring S]
    [CharZero S] (f : R →+* S) : CharZero R :=
  ⟨fun m n h ↦ Nat.cast_injective (R := S) (by simpa only [map_natCast] using congrArg f h)⟩

/-- Henselianity of a valuation subring transfers along a valuation-preserving ring isomorphism. -/
theorem henselianLocalRing_of_ringEquiv_comap {K L : Type*} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} [HenselianLocalRing A]
    (e : K ≃+* L) (he : B.comap e.toRingHom = A) : HenselianLocalRing B := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  have _ : Algebra.IsAlgebraic K L := ⟨fun x ↦ IsIntegral.isAlgebraic
    ⟨Polynomial.X - Polynomial.C (e.symm x), Polynomial.monic_X_sub_C _, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact sub_eq_zero.mpr (e.apply_symm_apply x).symm⟩⟩
  exact ValuationSubring.henselianLocalRing_of_comap_eq (O := A) he

/-- The relative algebraic closure of a subfield `E` inside `K`. -/
def relAlgClosure (K : Type u) [_root_.Field K] (E : Subfield K) : Subfield K where
  carrier := { x : K | IsIntegral E x }
  mul_mem' ha hb := ha.mul hb; one_mem' := isIntegral_one; add_mem' ha hb := ha.add hb
  zero_mem' := isIntegral_zero; neg_mem' ha := ha.neg
  inv_mem' {x} hx := by
    let L := IntermediateField.adjoin E ({x} : Set K)
    have _ : FiniteDimensional E L := IntermediateField.adjoin.finiteDimensional hx
    have hinv : x⁻¹ ∈ L :=
      inv_mem (IntermediateField.subset_adjoin E ({x} : Set K) (Set.mem_singleton x))
    exact (Algebra.IsIntegral.isIntegral (R := E) (⟨x⁻¹, hinv⟩ : L)).map L.val

/-- Membership characterization for `FirstOrder.ValuedField.relAlgClosure`. -/
@[simp] theorem mem_relAlgClosure_iff {K : Type u} [_root_.Field K] {E : Subfield K} {x : K} :
    x ∈ relAlgClosure K E ↔ IsIntegral E x := Iff.rfl

/-- Every subfield is contained in its relative algebraic closure. -/
theorem le_relAlgClosure {K : Type u} [_root_.Field K] (E : Subfield K) :
    E ≤ relAlgClosure K E := fun x hx ↦ isIntegral_algebraMap (x := (⟨x, hx⟩ : E))

/-- The relative algebraic closure of a subfield is relatively algebraically closed in `K`. -/
theorem relAlgClosure_relAlgClosed {K : Type u} [_root_.Field K] (E : Subfield K) :
    ∀ x : K, IsIntegral (relAlgClosure K E) x → x ∈ relAlgClosure K E := fun x hx ↦ by
  let _ : Algebra E (relAlgClosure K E) := (Subfield.inclusion (le_relAlgClosure E)).toAlgebra
  have _ : IsScalarTower E (relAlgClosure K E) K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsIntegral E (relAlgClosure K E) := ⟨fun y ↦ by
    obtain ⟨P, hPm, hPy⟩ := y.2
    refine ⟨P, hPm, (map_eq_zero_iff (relAlgClosure K E).subtype
      (relAlgClosure K E).subtype.injective).mp ?_⟩
    rw [Polynomial.hom_eval₂]; exact hPy⟩
  exact isIntegral_trans (R := E) (A := relAlgClosure K E) x hx

/-- The relative algebraic closure of a countable subfield is countable. -/
theorem countable_relAlgClosure {K : Type u} [_root_.Field K] (E : Subfield K)
    [Countable E] : Countable (relAlgClosure K E) := by
  classical
  have _ : Countable E[X] := countable_poly
  let f : relAlgClosure K E → E[X] := fun x ↦ minpoly E x.1
  have _ : ∀ P : E[X], Countable { x : relAlgClosure K E // f x = P } := fun P ↦ by
    have _ : Finite { x : relAlgClosure K E // f x = P } := Set.Finite.to_subtype
      (s := { x | f x = P }) (by
        by_cases hP : P = 0
        · exact Set.finite_empty.subset fun x (hx : f x = P) ↦ (minpoly.ne_zero x.2) (hx.trans hP)
        · refine Set.Finite.of_finite_image ((Finset.finite_toSet _).subset
            (s := ((P.map E.subtype).roots.toFinset : Set K)) ?_) Subtype.val_injective.injOn
          rintro _ ⟨x, hx, rfl⟩
          rw [Finset.mem_coe, Multiset.mem_toFinset,
            Polynomial.mem_roots (Polynomial.map_ne_zero hP),
            Polynomial.IsRoot, Polynomial.eval_map, ← hx]
          exact minpoly.aeval E x.1)
    exact inferInstance
  exact Countable.of_equiv (Σ P : E[X], { x : relAlgClosure K E // f x = P })
    { toFun := fun p ↦ p.2.1, invFun := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩,
      left_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl, right_inv := fun _ ↦ rfl }

private lemma exists_henselization_embed {E : Type u} {K : Type v} [_root_.Field E] [_root_.Field K]
    [CharZero E] {A₀ : ValuationSubring E} {A : ValuationSubring K} [HenselianLocalRing A]
    (ι : E →+* K) (hι : A.comap ι = A₀) :
    ∃ φ : A₀.henselizationField →+* K,
      (∀ c : E, φ (algebraMap E A₀.henselizationField c) = ι c) ∧
      A.comap φ = A₀.henselizationSubring := by
  let E_alg : Subfield K := relAlgClosure K ι.fieldRange
  let A_alg : ValuationSubring E_alg := A.comap E_alg.subtype
  have _ : HenselianLocalRing A_alg :=
    henselianLocalRing_comap_of_relAlgClosed A E_alg (relAlgClosure_relAlgClosed ι.fieldRange)
  let ι_alg : E →+* E_alg := ι.codRestrict E_alg fun c ↦ le_relAlgClosure ι.fieldRange ⟨c, rfl⟩
  let _ : Algebra E E_alg := ι_alg.toAlgebra
  have _ : Algebra.IsAlgebraic E E_alg := ⟨fun x ↦ by
    obtain ⟨P, hPm, hPx⟩ := x.2
    let eR : E ≃+* ι.fieldRange := RingEquiv.ofBijective
      (ι.codRestrict ι.fieldRange fun c ↦ ⟨c, rfl⟩)
      ⟨fun a b h ↦ ι.injective (congrArg Subtype.val h), fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩
    refine IsIntegral.isAlgebraic ⟨P.map eR.symm.toRingHom, hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    refine (map_eq_zero_iff E_alg.subtype E_alg.subtype.injective).mp ?_
    rw [Polynomial.hom_eval₂,
      show E_alg.subtype.comp ((algebraMap E E_alg).comp eR.symm.toRingHom) =
      ι.fieldRange.subtype by ext ⟨_, c, rfl⟩; change ι (eR.symm (eR c)) = ι c; simp]
    exact hPx⟩
  have _ : Algebra.IsSeparable E E_alg := inferInstance
  let S := SeparableClosure E; let j₀ : E_alg →ₐ[E] S := IsSepClosed.lift
  obtain ⟨B_sep, hB_sepA₀, hH_eq, hHs_eq⟩ := A₀.exists_sepClosure_henselization_spec
  let _ : Algebra E_alg S := j₀.toRingHom.toAlgebra
  obtain ⟨V, hV⟩ := ValuationSubring.exists_comap_eq (L := S) A_alg
  have hVj : V.comap j₀.toRingHom = A_alg := hV
  have hVA₀ : V.comap (algebraMap E S) = A₀ := by
    have hcomp : j₀.toRingHom.comp (algebraMap E E_alg) = algebraMap E S :=
      RingHom.ext fun c ↦ j₀.commutes c
    rw [← hcomp, ← ValuationSubring.comap_comap, hVj, ValuationSubring.comap_comap]; exact hι
  have hconj : ∃ σ : S ≃ₐ[E] S, V.comap (σ : S →+* S) = B_sep := by
    let C : FiniteGaloisIntermediateField E S → Set (S ≃ₐ[E] S) := fun N ↦
      { σ | (V.comap (σ : S →+* S)).comap N.val.toRingHom = B_sep.comap N.val.toRingHom }
    have hclosed : ∀ N, IsClosed (C N) := fun N ↦ by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro σ hσ
      refine mem_nhds_iff.mpr ⟨σ • (N.toIntermediateField.fixingSubgroup : Set (S ≃ₐ[E] S)),
        fun _ hτ hτC ↦ hσ ?_,
          (IntermediateField.fixingSubgroup_isOpen N.toIntermediateField).smul σ,
        ⟨1, N.toIntermediateField.fixingSubgroup.one_mem, mul_one σ⟩⟩
      rcases hτ with ⟨g, hg, rfl⟩; ext ⟨y, hy⟩; have h1 := SetLike.ext_iff.mp hτC ⟨y, hy⟩
      have hgy : g y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg y hy
      simpa [ValuationSubring.mem_comap, AlgEquiv.mul_apply, hgy] using h1
    have hne : ∀ s : Finset (FiniteGaloisIntermediateField E S), (⋂ N ∈ s, C N).Nonempty := by
      intro s; let M : FiniteGaloisIntermediateField E S := s.sup id
      have hM_eq : (B_sep.comap M.val.toRingHom).comap (algebraMap E M) =
          (V.comap M.val.toRingHom).comap (algebraMap E M) := by
        rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap]
        exact hB_sepA₀.trans hVA₀.symm
      obtain ⟨σ₀, hσ₀⟩ := ValuationSubring.exists_algEquiv_comap_eq (K := E) (L := M) hM_eq
      let σ : S ≃ₐ[E] S := σ₀.liftNormal S; refine ⟨σ, Set.mem_iInter₂.mpr fun N hN ↦ ?_⟩
      have hNM : N.toIntermediateField ≤ M.toIntermediateField := Finset.le_sup (f := id) hN
      ext ⟨y, hy⟩; have h1 := SetLike.ext_iff.mp hσ₀ ⟨y, hNM hy⟩
      have h2 : σ y = (σ₀ ⟨y, hNM hy⟩ : S) := AlgEquiv.liftNormal_commutes σ₀ S ⟨y, hNM hy⟩
      simpa [ValuationSubring.mem_comap, h2] using h1
    obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
      (fun N₁ N₂ ↦ ⟨N₁ ⊔ N₂,
        fun τ hτ ↦ by
          ext ⟨y, hy⟩
          exact SetLike.ext_iff.mp hτ
            ⟨y, (le_sup_left : N₁.toIntermediateField ≤ (N₁ ⊔ N₂).toIntermediateField) hy⟩,
        fun τ hτ ↦ by
          ext ⟨y, hy⟩
          exact SetLike.ext_iff.mp hτ
            ⟨y, (le_sup_right : N₂.toIntermediateField ≤ (N₁ ⊔ N₂).toIntermediateField) hy⟩⟩)
      (fun N ↦ by simpa using hne {N}) (fun N ↦ (hclosed N).isCompact) hclosed
    refine ⟨σ, SetLike.ext fun x ↦ ?_⟩
    exact SetLike.ext_iff.mp (Set.mem_iInter.mp hσ (FiniteGaloisIntermediateField.adjoin E {x}))
      ⟨x, FiniteGaloisIntermediateField.subset_adjoin E {x} (Set.mem_singleton x)⟩
  obtain ⟨σ, hσ⟩ := hconj; let j : E_alg →ₐ[E] S := σ.symm.toAlgHom.comp j₀
  have hB_sep_j : B_sep.comap j.toRingHom = A_alg := by
    rw [show j.toRingHom = (σ.symm : S →+* S).comp j₀.toRingHom from rfl,
      ← ValuationSubring.comap_comap, show B_sep.comap (σ.symm : S →+* S) = V from by
        rw [← hσ, ValuationSubring.comap_comap]; ext x; simp, hVj]
  have hsub : A₀.henselizationField ≤ j.fieldRange := by
    rw [hH_eq, ← InfiniteGalois.fixedField_fixingSubgroup j.fieldRange]
    rintro x hx ⟨τ, hτ⟩; refine hx ⟨τ, ?_⟩
    let _ : Algebra j.fieldRange S := j.fieldRange.val.toAlgebra
    have _ : IsScalarTower E j.fieldRange S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : Algebra.IsAlgebraic j.fieldRange S := Algebra.IsAlgebraic.tower_top (K := E) _
    let ej : E_alg ≃+* j.fieldRange := RingEquiv.ofBijective
      (j.toRingHom.codRestrict j.fieldRange fun y ↦ ⟨y, rfl⟩)
      ⟨fun a b h ↦ j.injective (congrArg Subtype.val h), fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
    have _ : HenselianLocalRing (B_sep.comap j.fieldRange.val.toRingHom) :=
      henselianLocalRing_of_ringEquiv_comap (A := A_alg) ej
        (by rw [ValuationSubring.comap_comap]; exact hB_sep_j)
    refine ValuationSubring.eq_of_comap_eq (O := B_sep.comap j.fieldRange.val.toRingHom) ?_ rfl
    ext ⟨y, hy⟩
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def]
    have hτy : τ⁻¹ y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).mp
      (j.fieldRange.fixingSubgroup.inv_mem hτ) y hy
    change τ⁻¹ y ∈ B_sep ↔ y ∈ B_sep; rw [hτy]
  have hpre : ∀ x : A₀.henselizationField, ∃ y : E_alg, j y = x.1 := fun x ↦ hsub x.2
  let φ_alg : A₀.henselizationField →+* E_alg :=
    { toFun := fun x ↦ Classical.choose (hpre x)
      map_one' := j.injective <| by
        change j _ = j 1; rw [Classical.choose_spec (hpre 1), map_one]; rfl
      map_zero' := j.injective <| by
        change j _ = j 0; rw [Classical.choose_spec (hpre 0), map_zero]; rfl
      map_mul' := fun a b ↦ j.injective <| by
        change j _ = j (_ * _); rw [Classical.choose_spec (hpre (a * b)), map_mul,
          Classical.choose_spec (hpre a), Classical.choose_spec (hpre b)]; rfl
      map_add' := fun a b ↦ j.injective <| by
        change j _ = j (_ + _); rw [Classical.choose_spec (hpre (a + b)), map_add,
          Classical.choose_spec (hpre a), Classical.choose_spec (hpre b)]; rfl }
  refine ⟨E_alg.subtype.comp φ_alg, fun c ↦ congrArg Subtype.val (j.injective (by
      change j (Classical.choose (hpre (algebraMap E A₀.henselizationField c))) = j (ι_alg c)
      rw [Classical.choose_spec (hpre _), show j (ι_alg c) = algebraMap E S c from j.commutes c]
      rfl)), ?_⟩
  rw [← ValuationSubring.comap_comap, hHs_eq]; ext x
  simp only [ValuationSubring.mem_comap]; change φ_alg x ∈ A_alg ↔ (x : S) ∈ B_sep
  rw [← hB_sep_j, ValuationSubring.mem_comap]; change j (Classical.choose (hpre x)) ∈ B_sep ↔ _
  rw [Classical.choose_spec (hpre x)]

/-- Lifting a valuation-preserving isomorphism `g₀ : E₀ ≃+* F₀` between characteristic-zero
subfields of Henselian valued fields to an isomorphism between their Henselizations. -/
theorem exists_henselization_iso {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} [HenselianLocalRing A] [HenselianLocalRing B]
    [CharZero K] {E₀ : Subfield K} {F₀ : Subfield L} (g₀ : E₀ ≃+* F₀)
    (hg₀ : (B.comap F₀.subtype).comap g₀.toRingHom = A.comap E₀.subtype) :
    ∃ (E_h : Subfield K) (F_h : Subfield L) (g_h : E_h ≃+* F_h)
      (hE : E₀ ≤ E_h), F₀ ≤ F_h ∧
      E_h ≤ relAlgClosure K E₀ ∧ F_h ≤ relAlgClosure L F₀ ∧
      (∀ c : E₀, (g_h ⟨c.1, hE c.2⟩ : L) = (g₀ c : L)) ∧
      (B.comap F_h.subtype).comap g_h.toRingHom = A.comap E_h.subtype ∧
      HenselianLocalRing (A.comap E_h.subtype) ∧
      (∀ z : E_h, ∃ c : E₀, A.valuation (z : K) = A.valuation (c : K)) ∧
      (∀ z : E_h, (z : K) ∈ A → ∃ c : E₀, (c : K) ∈ A ∧ A.valuation ((z : K) - c) < 1) := by
  let A₀ : ValuationSubring E₀ := A.comap E₀.subtype
  have _ : CharZero E₀ := charZero_of_ringHom E₀.subtype
  obtain ⟨φK, hφK_c, hφK_v⟩ := exists_henselization_embed (A₀ := A₀) (A := A) E₀.subtype rfl
  obtain ⟨φL, hφL_c, hφL_v⟩ := exists_henselization_embed (A₀ := A₀) (A := B)
    (F₀.subtype.comp g₀.toRingHom) (by rw [← ValuationSubring.comap_comap, hg₀])
  let E_h := φK.fieldRange; let F_h := φL.fieldRange
  let eK : A₀.henselizationField ≃+* E_h := RingEquiv.ofBijective
    (φK.codRestrict E_h fun x ↦ ⟨x, rfl⟩)
    ⟨fun a b h ↦ φK.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let eL : A₀.henselizationField ≃+* F_h := RingEquiv.ofBijective
    (φL.codRestrict F_h fun x ↦ ⟨x, rfl⟩)
    ⟨fun a b h ↦ φL.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let g_h : E_h ≃+* F_h := eK.symm.trans eL
  have heK_val : ∀ x, (eK x : K) = φK x := fun _ ↦ rfl
  have heL_val : ∀ x, (eL x : L) = φL x := fun _ ↦ rfl
  have hE : E₀ ≤ E_h := fun c hc ↦ ⟨algebraMap E₀ A₀.henselizationField ⟨c, hc⟩, hφK_c ⟨c, hc⟩⟩
  have hF : F₀ ≤ F_h := fun c hc ↦
    ⟨algebraMap E₀ A₀.henselizationField (g₀.symm ⟨c, hc⟩), by simpa using hφL_c (g₀.symm ⟨c, hc⟩)⟩
  have hE_alg : E_h ≤ relAlgClosure K E₀ := by
    rintro _ ⟨x, rfl⟩; obtain ⟨P, hPm, hPx⟩ := Algebra.IsIntegral.isIntegral (R := E₀) x
    refine ⟨P, hPm, ?_⟩
    have hcomp : φK.comp (algebraMap E₀ A₀.henselizationField) = algebraMap E₀ K :=
      RingHom.ext fun c ↦ hφK_c c
    rw [← hcomp, ← Polynomial.hom_eval₂, hPx, map_zero]
  have hF_alg : F_h ≤ relAlgClosure L F₀ := by
    rintro _ ⟨x, rfl⟩; obtain ⟨P, hPm, hPx⟩ := Algebra.IsIntegral.isIntegral (R := E₀) x
    refine ⟨P.map g₀.toRingHom, hPm.map _, ?_⟩; rw [Polynomial.eval₂_map]
    have hcomp : φL.comp (algebraMap E₀ A₀.henselizationField) =
        (algebraMap F₀ L).comp g₀.toRingHom := RingHom.ext fun c ↦ hφL_c c
    rw [← hcomp, ← Polynomial.hom_eval₂, hPx, map_zero]
  have hmemK : ∀ z : E_h, eK.symm z ∈ A₀.henselizationSubring ↔ (z : K) ∈ A := fun z ↦ by
    rw [← hφK_v, ValuationSubring.mem_comap, ← heK_val, eK.apply_symm_apply]
  have hH_Eh : HenselianLocalRing (A.comap E_h.subtype) :=
    henselianLocalRing_of_ringEquiv_comap (A := A₀.henselizationSubring)
      (B := A.comap E_h.subtype) eK (by rw [ValuationSubring.comap_comap]; exact hφK_v)
  refine ⟨E_h, F_h, g_h, hE, hF, hE_alg, hF_alg, fun c ↦ ?_, ?_, hH_Eh, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · have hpre : eK.symm ⟨c.1, hE c.2⟩ = algebraMap E₀ A₀.henselizationField c :=
      eK.injective (Subtype.ext (by rw [eK.apply_symm_apply, heK_val, hφK_c c]; rfl))
    change (eL (eK.symm ⟨c.1, hE c.2⟩) : L) = _; rw [hpre, heL_val]; exact hφL_c c
  · ext z; change (eL (eK.symm z) : L) ∈ B ↔ (z : K) ∈ A
    rw [heL_val, ← show eK.symm z ∈ A₀.henselizationSubring ↔ φL (eK.symm z) ∈ B from by
      rw [← hφL_v]; rfl, hmemK]
  · obtain ⟨c, hc⟩ := A₀.exists_valuation_algebraMap_eq_henselizationSubring (eK.symm z)
    refine ⟨c, ?_⟩
    rw [show (z : K) = φK (eK.symm z) from by rw [← heK_val, eK.apply_symm_apply],
      show (c : K) = φK (algebraMap E₀ A₀.henselizationField c) from (hφK_c c).symm,
      ← valuation_eq_iff_of_comap_eq hφK_v, hc]
  · have hx_mem : eK.symm z ∈ A₀.henselizationSubring := (hmemK z).mpr hz
    obtain ⟨r, hr⟩ := (A₀.residueField_henselizationSubring_bijective).2
      (residue A₀.henselizationSubring ⟨eK.symm z, hx_mem⟩)
    obtain ⟨c, rfl⟩ := residue_surjective r; refine ⟨c.1, c.2, ?_⟩
    have hsub_max : (⟨eK.symm z, hx_mem⟩ - ⟨algebraMap E₀ A₀.henselizationField c.1,
        A₀.algebraMap_mem_henselizationSubring_iff.mpr c.2⟩ :
        A₀.henselizationSubring) ∈ maximalIdeal A₀.henselizationSubring := by
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact hr.symm.trans (ResidueField.map_residue _ c)
    have hlt := (A₀.henselizationSubring.mem_nonunits_iff).mp (coe_mem_nonunits_iff.mpr hsub_max)
    have h1 := (valuation_lt_iff_of_comap_eq hφK_v
      (x := eK.symm z - algebraMap E₀ A₀.henselizationField c.1) (y := 1)).mp (by simpa using hlt)
    rw [map_sub, map_one, hφK_c c.1, ← heK_val, eK.apply_symm_apply] at h1; exact h1

/-- A Henselian subfield with divisible value group and residue-closed relative algebraic closure
in a residue-characteristic-zero valued field is relatively algebraically closed. -/
theorem relAlgClosed_of_henselian_divisible_res {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {M : Subfield K} (hM_h : HenselianLocalRing (A.comap M.subtype))
    (hM_div : (A.comap M.subtype).IsDivisibleValueGroup)
    (hM_res : ∀ x ∈ relAlgClosure K M, x ∈ A → ∃ c : M, (c : K) ∈ A ∧ A.valuation (x - c) < 1) :
    ∀ x : K, IsIntegral M x → x ∈ M := by
  intro x hx; let A_M : ValuationSubring M := A.comap M.subtype
  have _ : CharZero (ResidueField A_M) :=
    charZero_of_ringHom (residueMapOfComap (rfl : A.comap M.subtype = A_M))
  have hdef : A_M.IsDefectless := isDefectless_of_charZero_residueField A_M
  let L : IntermediateField M K := IntermediateField.adjoin M ({x} : Set K)
  have _ : FiniteDimensional M L := IntermediateField.adjoin.finiteDimensional hx
  let B : ValuationSubring L := A_M.algebraicExtension L
  have hBL : A.comap L.val.toRingHom = B := (A_M.eq_algebraicExtension_iff).mpr (by ext c; rfl)
  have he1 : A_M.ramificationIndex B = 1 := by
    rw [A_M.ramificationIndex_eq_one_iff]; ext g; simp only [Subgroup.mem_top, iff_true]
    have _ : (B.valueGroupSubgroup M).FiniteIndex := B.finiteIndex_valueGroupSubgroup
    have hpos : 0 < (B.valueGroupSubgroup M).index :=
      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    obtain ⟨u, hu⟩ := pow_index_mem_range_unitMap (A := A_M) (B := B) g
    obtain ⟨v, hv⟩ := (isDivisibleValueGroup_iff.mp hM_div) _ hpos.ne' u
    have hpow_eq : (ValuationSubring.ValueGroup.unitMap A_M B v) ^
        (B.valueGroupSubgroup M).index = g ^ (B.valueGroupSubgroup M).index := by
      rw [← map_pow, hv]; exact hu
    have hvg : ValuationSubring.ValueGroup.unitMap A_M B v = g := le_antisymm
      ((pow_le_pow_iff_le_of_pos hpos).mp hpow_eq.le)
      ((pow_le_pow_iff_le_of_pos hpos).mp hpow_eq.ge)
    rw [← ValuationSubring.ValueGroup.range_unitMap_eq_valueGroupSubgroup (A := A_M) (B := B)]
    exact ⟨v, hvg⟩
  have hf1 : A_M.residueDegree B = 1 := by
    have _ : FiniteDimensional (ResidueField A_M) (ResidueField B) :=
      A_M.finiteDimensional_residueField B
    rw [A_M.residueDegree_eq_one_iff_surjective]; intro r; obtain ⟨b, rfl⟩ := residue_surjective r
    have hb_int : (b.1 : K) ∈ relAlgClosure K M :=
      (Algebra.IsIntegral.isIntegral (R := M) b.1).map L.val
    have hbA : (b.1 : K) ∈ A := (SetLike.ext_iff.mp hBL b.1).mpr b.2
    obtain ⟨c, hcA, hlt⟩ := hM_res b.1 hb_int hbA; refine ⟨residue A_M ⟨c, hcA⟩, ?_⟩
    rw [ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      ← coe_mem_nonunits_iff]
    change (algebraMap M L c - (b.1 : L)) ∈ B.nonunits
    rw [B.mem_nonunits_iff, ← Valuation.map_neg, neg_sub]
    simpa using (valuation_lt_iff_of_comap_eq hBL (x := (b.1 : L) - algebraMap M L c) (y := 1)).mpr
      (by rw [map_sub, map_one]; exact hlt)
  have hfin := (isDefectless_iff_ramificationIndex_mul_residueDegree_eq A_M).mp hdef L
  rw [he1, hf1, mul_one] at hfin
  have hxL : x ∈ L := IntermediateField.subset_adjoin M {x} (Set.mem_singleton x)
  rw [IntermediateField.finrank_eq_one_iff.mp hfin.symm] at hxL; obtain ⟨c, hc⟩ :=
    hxL; exact hc ▸ c.2

/-- Convert a ring isomorphism into an isomorphism of `Language.ring`-structures. -/
@[expose] def ringEquivToLEquiv {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    (e : R ≃+* S) : @Language.Equiv Language.ring R S
      (FirstOrder.Ring.compatibleRingOfRing R).toStructure
      (FirstOrder.Ring.compatibleRingOfRing S).toStructure := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R; let _ := FirstOrder.Ring.compatibleRingOfRing S
  exact { toEquiv := e.toEquiv, map_rel' := fun r _ ↦ Empty.elim r
          map_fun' := fun {n} f x ↦ by
            cases f with
            | add => simp [FirstOrder.Ring.CompatibleRing.funMap_add]
            | mul => simp [FirstOrder.Ring.CompatibleRing.funMap_mul]
            | neg => simp [FirstOrder.Ring.CompatibleRing.funMap_neg]
            | zero => simp [FirstOrder.Ring.CompatibleRing.funMap_zero]
            | one => simp [FirstOrder.Ring.CompatibleRing.funMap_one] }

/-- Evaluation of `FirstOrder.ValuedField.ringEquivToLEquiv`. -/
@[simp] theorem ringEquivToLEquiv_apply {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    (e : R ≃+* S) (x : R) : ringEquivToLEquiv e x = e x := rfl

/-- An elementary substructure of a field `R` in the language of rings. -/
abbrev ElemSub (R : Type*) [_root_.Field R] :=
  @Language.ElementarySubstructure Language.ring R
    (FirstOrder.Ring.compatibleRingOfRing R).toStructure

/-- Underlying subfield of an elementary substructure of a field in the language of rings. -/
def elemSubToSubfield {R : Type*} [_root_.Field R] (S : ElemSub R) : Subfield R where
  carrier := (S : Set R)
  zero_mem' := by
    let _ := FirstOrder.Ring.compatibleRingOfRing R; change (0 : R) ∈ S.toSubstructure
    simpa [FirstOrder.Ring.CompatibleRing.funMap_zero] using
      S.toSubstructure.fun_mem (n := 0) .zero Fin.elim0
  one_mem' := by
    let _ := FirstOrder.Ring.compatibleRingOfRing R; change (1 : R) ∈ S.toSubstructure
    simpa [FirstOrder.Ring.CompatibleRing.funMap_one] using
      S.toSubstructure.fun_mem (n := 0) .one Fin.elim0
  add_mem' {a b} ha hb := by
    let _ := FirstOrder.Ring.compatibleRingOfRing R; change a + b ∈ S.toSubstructure
    have h := S.toSubstructure.fun_mem (n := 2) .add ![a, b] (fun i ↦ by fin_cases i <;> assumption)
    simpa [FirstOrder.Ring.CompatibleRing.funMap_add] using h
  mul_mem' {a b} ha hb := by
    let _ := FirstOrder.Ring.compatibleRingOfRing R; change a * b ∈ S.toSubstructure
    have h := S.toSubstructure.fun_mem (n := 2) .mul ![a, b] (fun i ↦ by fin_cases i <;> assumption)
    simpa [FirstOrder.Ring.CompatibleRing.funMap_mul] using h
  neg_mem' {a} ha := by
    let _ := FirstOrder.Ring.compatibleRingOfRing R; change -a ∈ S.toSubstructure
    have h := S.toSubstructure.fun_mem (n := 1) .neg ![a] (fun i ↦ by fin_cases i; exact ha)
    simpa [FirstOrder.Ring.CompatibleRing.funMap_neg] using h
  inv_mem' {a} ha := by
    by_cases h0 : a = 0
    · subst h0; rw [inv_zero]; let _ := FirstOrder.Ring.compatibleRingOfRing R
      change (0 : R) ∈ S.toSubstructure
      simpa [FirstOrder.Ring.CompatibleRing.funMap_zero] using
        S.toSubstructure.fun_mem (n := 0) .zero Fin.elim0
    · let _ := FirstOrder.Ring.compatibleRingOfRing R
      let φ : Language.ring.Formula Unit :=
        ∃' (((Term.var (Sum.inl ()) : Language.ring.Term (Unit ⊕ Fin 1)) * &0) =' 1)
      have hR : @Formula.Realize _ R (RStr R) _ φ (fun _ ↦ a) := by
        rw [Formula.Realize, BoundedFormula.realize_ex]; refine ⟨a⁻¹, ?_⟩
        change a * a⁻¹ = 1; exact mul_inv_cancel₀ h0
      have hS := (@Language.ElementaryEmbedding.map_formula _ _ _ _ (RStr R) S.subtype _ φ
        (fun _ ↦ ⟨a, ha⟩)).mp hR
      rw [Formula.Realize, BoundedFormula.realize_ex] at hS; obtain ⟨⟨b, hb⟩, hmul⟩ := hS
      rwa [show a⁻¹ = b from inv_eq_of_mul_eq_one_right (congrArg Subtype.val hmul)]

/-- Membership characterization for `FirstOrder.ValuedField.elemSubToSubfield`. -/
@[simp] theorem mem_elemSubToSubfield_iff {R : Type*} [_root_.Field R] {S : ElemSub R} {x : R} :
    x ∈ elemSubToSubfield S ↔ x ∈ S := Iff.rfl

/-- Every elementary substructure of a field is relatively algebraically closed in it. -/
theorem elemSub_relAlgClosed {R : Type*} [_root_.Field R] (S : ElemSub R) :
    ∀ x : R, IsIntegral (elemSubToSubfield S) x → x ∈ elemSubToSubfield S := by
  have haux : ∀ (d : ℕ) (P : (elemSubToSubfield S)[X]) (x : R),
      P ≠ 0 → P.natDegree ≤ d → P.eval₂ (elemSubToSubfield S).subtype x = 0 →
      x ∈ elemSubToSubfield S := fun d ↦ by
    induction d with
    | zero =>
      intro P x hP0 hdeg hPx
      have hP_eq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
      rw [hP_eq, Polynomial.eval₂_C] at hPx
      exact (hP0 (by rw [hP_eq, show P.coeff 0 = 0 from Subtype.ext hPx, map_zero])).elim
    | succ d ih =>
      intro P x hP0 hdeg hPx; let _ := FirstOrder.Ring.compatibleRingOfRing R
      let φ : Language.ring.Formula (elemSubToSubfield S) :=
        ∃' (polyTermFin (fun i ↦ P.coeff i) (&0) (P.natDegree + 1) =' 0)
      have hR : @Formula.Realize _ R (RStr R) _ φ (elemSubToSubfield S).subtype := by
        rw [Formula.Realize, BoundedFormula.realize_ex]; refine ⟨x, ?_⟩
        change @Term.realize _ R (RStr R) _ _ (polyTermFin (fun i ↦ P.coeff i) (&0)
          (P.natDegree + 1)) = 0
        rw [show Fin.snoc (default : Fin 0 → R) x = fun _ : Fin 1 ↦ x by ext i; fin_cases i; rfl,
          realize_polyTermFin, ← Polynomial.eval₂_eq_sum_range]; exact hPx
      have hS := (@Language.ElementaryEmbedding.map_formula _ _ _ _ (RStr R) S.subtype _ φ
        (fun c : elemSubToSubfield S ↦ (⟨c.1, c.2⟩ : S))).mp hR
      rw [Formula.Realize, BoundedFormula.realize_ex] at hS; obtain ⟨⟨c, hc⟩, hc0⟩ := hS
      have hPc : P.eval (⟨c, hc⟩ : elemSubToSubfield S) = 0 := by
        have hcR := (S.subtype.map_boundedFormula
          (polyTermFin (fun i ↦ P.coeff i) (&0) (P.natDegree + 1) =' 0)
          (fun a : elemSubToSubfield S ↦ (⟨a.1, a.2⟩ : S)) (Fin.snoc default ⟨c, hc⟩)).mpr hc0
        have h2 : P.eval₂ (elemSubToSubfield S).subtype c = 0 := by
          change @Term.realize _ R (RStr R) _ _ (polyTermFin (fun i ↦ P.coeff i) (&0)
            (P.natDegree + 1)) = 0 at hcR
          rw [show (S.subtype ∘ Fin.snoc (default : Fin 0 → S) ⟨c, hc⟩) = fun _ : Fin 1 ↦ c by
              ext i; fin_cases i; rfl,
            show (S.subtype ∘ fun a : elemSubToSubfield S ↦ (⟨a.1, a.2⟩ : S)) =
              (elemSubToSubfield S).subtype from rfl,
            realize_polyTermFin, ← Polynomial.eval₂_eq_sum_range] at hcR; exact hcR
        exact (elemSubToSubfield S).subtype.injective
          (by rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]; exact h2)
      by_cases hxc : x = c; · exact hxc ▸ hc
      · obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hPc
        have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 (by rw [hQ, h0, mul_zero])
        have hQx : Q.eval₂ (elemSubToSubfield S).subtype x = 0 := by
          rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C] at hPx
          exact (mul_eq_zero.mp hPx).resolve_left (sub_ne_zero.mpr hxc)
        have hQdeg : Q.natDegree ≤ d := by
          have h1 : P.natDegree =
              (Polynomial.X - Polynomial.C (⟨c, hc⟩ : elemSubToSubfield S)).natDegree +
              Q.natDegree := by
            rw [hQ]; exact Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hQ0
          rw [Polynomial.natDegree_X_sub_C] at h1; omega
        exact ih Q x hQ0 hQdeg hQx
  intro x ⟨P, hPm, hPx⟩; exact haux P.natDegree P x hPm.ne_zero le_rfl hPx

/-- Union of a countable increasing chain of elementary subfields (Tarski–Vaught chain theorem). -/
noncomputable def elemSubISupNat {R : Type*} [_root_.Field R]
    (S : ℕ → ElemSub R) (hmono : Monotone S) : ElemSub R := by
  let _ := RStr R
  let S_sup : Language.ring.Substructure R :=
    { carrier := ⋃ k, (S k : Set R)
      fun_mem := fun {n} fn xs hxs ↦ by
        choose idx hidx using fun i : Fin n ↦ Set.mem_iUnion.mp (hxs i)
        let N := Finset.univ.sup idx
        refine Set.mem_iUnion.mpr ⟨N, (S N).toSubstructure.fun_mem fn xs fun i ↦
          hmono (Finset.le_sup (Finset.mem_univ i)) (hidx i)⟩ }
  refine S_sup.toElementarySubstructure fun n φ xs a hφ ↦ ?_
  choose idx hidx using fun i : Fin n ↦ Set.mem_iUnion.mp (xs i).2
  let N : ℕ := Finset.univ.sup idx
  let xsN : Fin n → S N := fun i ↦ ⟨(xs i : R), hmono (Finset.le_sup (Finset.mem_univ i)) (hidx i)⟩
  have h1 : @BoundedFormula.Realize _ R (RStr R) _ _ (∃' φ) ((S N).subtype ∘ Empty.elim)
      ((S N).subtype ∘ xsN) := by
    rw [BoundedFormula.realize_ex]; refine ⟨a, ?_⟩; convert hφ using 1
    ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [xsN]) i
  obtain ⟨b, hb⟩ := (BoundedFormula.realize_ex).mp
    (((S N).subtype.map_boundedFormula (∃' φ) Empty.elim xsN).mp h1)
  refine ⟨⟨b.1, Set.mem_iUnion.mpr ⟨N, b.2⟩⟩, ?_⟩
  have h2 := ((S N).subtype.map_boundedFormula φ Empty.elim (Fin.snoc xsN b)).mpr hb
  convert h2 using 1; ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [xsN]) i

/-- Membership characterization for `FirstOrder.ValuedField.elemSubISupNat`. -/
theorem mem_elemSubISupNat_iff {R : Type*} [_root_.Field R]
    {S : ℕ → ElemSub R} {hmono : Monotone S} {x : R} :
    x ∈ elemSubISupNat S hmono ↔ ∃ k : ℕ, x ∈ S k := Set.mem_iUnion

/-- Extending a countable elementary partial map between coefficient fields of valued fields to a
countable elementary substructure into an `ℵ₁`-saturated target valued field. -/
theorem exists_elemEmbed_of_REq {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B)
      (Order.succ Cardinal.aleph0))
    {kA : Subfield K} {kB : Subfield L}
    (eA : kA ≃+* ResidueField A) (eB : kB ≃+* ResidueField B)
    (k₁ : ElemSub kA) [Countable k₁] {I : Type v} [Countable I]
    (r : I → k₁) (s : I → kB)
    (hrs : @Language.ElementarilyEquivalentOnTuples Language.ring kA kB
      (FirstOrder.Ring.compatibleRingOfRing kA).toStructure
      (FirstOrder.Ring.compatibleRingOfRing kB).toStructure I (Subtype.val ∘ r) s) :
    ∃ (l₁ : ElemSub kB) (e₁ : elemSubToSubfield k₁ ≃+* elemSubToSubfield l₁),
      ∀ i : I, (e₁ ⟨(r i).1, mem_elemSubToSubfield_iff.mpr (r i).2⟩ : kB) = s i := by
  classical
  let _ := RStr kA; let _ := RStr kB; let _ := RStr (ResidueField A); let _ := RStr (ResidueField B)
  let leA := ringEquivToLEquiv eA; let leB := ringEquivToLEquiv eB
  have htr : ∀ {J : Type v} (u : J → kA) (v : J → kB), REq u v ↔ REq (eA ∘ u) (eB ∘ v) :=
    fun u v ↦
      ⟨fun h φ ↦ (leA.toElementaryEmbedding.map_formula φ u).trans
          ((h φ).trans (leB.toElementaryEmbedding.map_formula φ v).symm),
       fun h φ ↦ (leA.toElementaryEmbedding.map_formula φ u).symm.trans
          ((h φ).trans (leB.toElementaryEmbedding.map_formula φ v))⟩
  have hstep : ∀ (n : ℕ) (sn : I ⊕ Fin n → kB) (u : ℕ → k₁),
      REq (Sum.elim (Subtype.val ∘ r) (fun i : Fin n ↦ (u i.1 : kA))) sn →
      ∃ b : kB, REq (Sum.elim (Subtype.val ∘ r) (fun i : Fin (n + 1) ↦ (u i.1 : kA)))
        (Sum.elim (fun i ↦ sn (Sum.inl i)) (Fin.snoc (fun i ↦ sn (Sum.inr i)) b)) :=
    fun n sn u hsn ↦ by
      obtain ⟨sb, hsb⟩ := exists_residue_elemEquiv_extend hsatB
        (eA ∘ Sum.elim (Subtype.val ∘ r) (fun i : Fin n ↦ (u i.1 : kA))) (eB ∘ sn)
        ((htr _ _).mp hsn) (eA (u n).1)
      refine ⟨eB.symm sb, (htr _ _).mpr fun φ ↦ ?_⟩
      let eqv : (I ⊕ Fin (n + 1)) ≃ ((I ⊕ Fin n) ⊕ Unit) :=
        { toFun := Sum.elim (fun i ↦ Sum.inl (Sum.inl i))
            (Fin.lastCases (Sum.inr ()) (fun j ↦ Sum.inl (Sum.inr j)))
          invFun := Sum.elim (Sum.elim Sum.inl (fun j ↦ Sum.inr j.castSucc))
            (fun _ ↦ Sum.inr (Fin.last n))
          left_inv := fun x ↦ by
            cases x with
            | inl _ => rfl
            | inr j => refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
          right_inv := fun x ↦ by rcases x with (i | j) | ⟨⟩ <;> simp }
      have hL : Sum.elim (eA ∘ Sum.elim (Subtype.val ∘ r) (fun i : Fin n ↦ (u i.1 : kA)))
          (fun _ ↦ eA (u n).1) ∘ eqv = eA ∘ Sum.elim (Subtype.val ∘ r)
          (fun i : Fin (n + 1) ↦ (u i.1 : kA)) := by
        ext x; cases x with
        | inl _ => rfl
        | inr j => refine Fin.lastCases (by simp [eqv]) (fun _ ↦ by simp [eqv]) j
      have hR : Sum.elim (eB ∘ sn) (fun _ ↦ sb) ∘ eqv = eB ∘ Sum.elim (fun i ↦ sn (Sum.inl i))
          (Fin.snoc (fun i ↦ sn (Sum.inr i)) (eB.symm sb)) := by
        ext x; cases x with
        | inl _ => rfl
        | inr j => refine Fin.lastCases (by simp [eqv]) (fun _ ↦ by simp [eqv]) j
      have hφ2 := hsb (φ.mapFreeVar eqv)
      simp only [Formula.Realize, BoundedFormula.realize_mapFreeVar, hL, hR] at hφ2; exact hφ2
  have hne : Nonempty k₁ := ⟨⟨0, (elemSubToSubfield k₁).zero_mem⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat k₁
  let State (n : ℕ) := { sn : I ⊕ Fin n → kB //
    REq (Sum.elim (Subtype.val ∘ r) (fun i : Fin n ↦ (u i.1 : kA))) sn }
  let seq : ∀ n, State n := Nat.rec
    ⟨Sum.elim s Fin.elim0, fun φ ↦ by
      let eqv : (I ⊕ Fin 0) ≃ I := Equiv.sumEmpty I (Fin 0)
      have hL : (Subtype.val ∘ r) ∘ eqv =
          Sum.elim (Subtype.val ∘ r) (fun i : Fin 0 ↦ (u i.1 : kA)) := by
        funext x; cases x with | inl _ => rfl | inr j => exact j.elim0
      have hR : s ∘ eqv = Sum.elim s Fin.elim0 := by
        funext x; cases x with | inl _ => rfl | inr j => exact j.elim0
      have hφ3 := hrs (φ.mapFreeVar eqv)
      simp only [Formula.Realize, BoundedFormula.realize_mapFreeVar, hL, hR] at hφ3; exact hφ3⟩
    fun n st ↦ let h := hstep n st.1 u st.2
      ⟨Sum.elim (fun i ↦ st.1 (Sum.inl i))
        (Fin.snoc (fun i ↦ st.1 (Sum.inr i)) (Classical.choose h)), Classical.choose_spec h⟩
  have hseq_inl : ∀ n (i : I), (seq n).1 (Sum.inl i) = s i := fun n ↦ by
    induction n with | zero => intro _; rfl | succ n ih => intro i; exact ih i
  have hseq_inr : ∀ {m n} (hmn : m ≤ n) (j : Fin m),
      (seq n).1 (Sum.inr ⟨j.1, j.2.trans_le hmn⟩) = (seq m).1 (Sum.inr j) := fun {m n} hmn ↦ by
    induction hmn with
    | refl => intro _; rfl
    | @step k hle ih =>
      intro j
      exact (Fin.snoc_castSucc (α := fun _ ↦ kB)
        (Classical.choose (hstep k (seq k).1 u (seq k).2))
        (fun i ↦ (seq k).1 (Sum.inr i)) ⟨j.1, j.2.trans_le hle⟩).trans (ih j)
  let g : ℕ → kB := fun n ↦ (seq (n + 1)).1 (Sum.inr (Fin.last n))
  have hg_eq : ∀ n (j : Fin n), (seq n).1 (Sum.inr j) = g j.1 := fun n j ↦ by
    simpa [g] using hseq_inr (m := j.1 + 1) (n := n) j.2 (Fin.last j.1)
  let idx : k₁ → ℕ := fun x ↦ Classical.choose (hu x)
  have hidx : ∀ x : k₁, u (idx x) = x := fun x ↦ Classical.choose_spec (hu x)
  let f : k₁ → kB := fun x ↦ g (idx x)
  have hf_elem : ∀ {m : ℕ} (φ : Language.ring.Formula (Fin m)) (xs : Fin m → k₁),
      @Formula.Realize _ k₁ k₁.toSubstructure.inducedStructure _ φ xs ↔
      @Formula.Realize _ kB (RStr kB) _ φ (f ∘ xs) := fun {m} φ xs ↦ by
    let N : ℕ := (Finset.univ.sup fun j : Fin m ↦ idx (xs j)) + 1
    let mp : Fin m → I ⊕ Fin N := fun j ↦ Sum.inr ⟨idx (xs j),
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ idx (xs j)) (Finset.mem_univ j))⟩
    have h1 := (seq N).2 (φ.mapFreeVar mp)
    simp only [Formula.Realize, BoundedFormula.realize_mapFreeVar] at h1
    have hL : Sum.elim (Subtype.val ∘ r) (fun i : Fin N ↦ (u i.1 : kA)) ∘ mp =
        Subtype.val ∘ xs := by ext j; simp [mp, hidx]
    have hR : (seq N).1 ∘ mp = f ∘ xs := by ext j; simp [mp, f, hg_eq]
    rw [hL, hR] at h1
    exact ((@Language.ElementaryEmbedding.map_formula _ _ _ _ (RStr kA)
      k₁.subtype _ φ xs).symm).trans h1
  let emb : @Language.ElementaryEmbedding Language.ring k₁ kB
      k₁.toSubstructure.inducedStructure (RStr kB) := ⟨f, fun _ φ xs ↦ (hf_elem φ xs).symm⟩
  have hfr : ∀ i : I, f (r i) = s i := fun i ↦ by
    let N : ℕ := idx (r i) + 1
    have h1 := (seq N).2
      ((Term.var (Sum.inl (Sum.inl i)) : Language.ring.Term ((I ⊕ Fin N) ⊕ Fin 0)) ='
        Term.var (Sum.inl (Sum.inr (Fin.last (idx (r i))))))
    simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr] at h1
    have hR := h1.mp (congrArg Subtype.val (hidx (r i)).symm : ((r i : k₁) : kA) = _)
    rw [hseq_inl N i, hg_eq N (Fin.last (idx (r i)))] at hR; exact hR.symm
  have hf_hom : ∀ (n : ℕ) (fn : Language.ring.Functions n) (xs : Fin n → k₁),
      f (@Structure.funMap _ k₁ k₁.toSubstructure.inducedStructure n fn xs) =
      @Structure.funMap _ kB (RStr kB) n fn (f ∘ xs) := fun _ fn xs ↦ emb.toEmbedding.map_fun fn xs
  have hf_inj : Function.Injective f := emb.injective
  let S_rng : Language.ring.Substructure kB :=
    { carrier := Set.range f
      fun_mem := fun {n} fn xs hxs ↦ by
        choose a ha using hxs
        exact ⟨@Structure.funMap _ k₁ k₁.toSubstructure.inducedStructure n fn a, by
          rw [hf_hom]; congr 1; funext i; exact ha i⟩ }
  let l₁ : ElemSub kB := S_rng.toElementarySubstructure fun n φ xs b hφ ↦ by
    choose a ha using fun i : Fin n ↦ (xs i).2
    have hB : @BoundedFormula.Realize _ kB (RStr kB) _ _ (∃' φ) (emb ∘ Empty.elim) (emb ∘ a) := by
      rw [BoundedFormula.realize_ex]; refine ⟨b, ?_⟩; convert hφ using 1
      funext i; refine Fin.lastCases (by simp) (fun j ↦ by
        simp only [Fin.snoc_castSucc, Function.comp_apply]; exact ha j) i
    obtain ⟨c, hc⟩ :=
      (BoundedFormula.realize_ex).mp ((emb.map_boundedFormula (∃' φ) Empty.elim a).mp hB)
    refine ⟨⟨f c, c, rfl⟩, ?_⟩
    have hcB := (emb.map_boundedFormula φ Empty.elim (Fin.snoc a c)).mpr hc; convert hcB using 1
    funext i; refine Fin.lastCases (by simp; rfl) (fun j ↦ by
      simp only [Fin.snoc_castSucc, Function.comp_apply]; exact (ha j).symm) i
  let e₁ : elemSubToSubfield k₁ ≃+* elemSubToSubfield l₁ :=
    { toFun := fun x ↦ ⟨f ⟨x.1, x.2⟩, ⟨x.1, x.2⟩, rfl⟩
      invFun := fun y ↦ ⟨(Classical.choose y.2).1, (Classical.choose y.2).2⟩
      left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val
        (hf_inj (Classical.choose_spec (⟨⟨x.1, x.2⟩, rfl⟩ : f ⟨x.1, x.2⟩ ∈ Set.range f))))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2)
      map_mul' := fun a b ↦ Subtype.ext (by
        let _ := FirstOrder.Ring.compatibleRingOfRing kA
        let _ := FirstOrder.Ring.compatibleRingOfRing kB
        have h := hf_hom 2 .mul ![⟨a.1, a.2⟩, ⟨b.1, b.2⟩]
        have hm : @Structure.funMap _ k₁ k₁.toSubstructure.inducedStructure 2 .mul
            ![⟨a.1, a.2⟩, ⟨b.1, b.2⟩] = ⟨a.1 * b.1, (elemSubToSubfield k₁).mul_mem a.2 b.2⟩ := by
          have h1 := k₁.subtype.toEmbedding.map_fun
            (.mul : Language.ring.Functions 2) ![⟨a.1, a.2⟩, ⟨b.1, b.2⟩]
          exact Subtype.ext (by simpa [FirstOrder.Ring.CompatibleRing.funMap_mul] using h1)
        rw [hm] at h; simpa [FirstOrder.Ring.CompatibleRing.funMap_mul] using h)
      map_add' := fun a b ↦ Subtype.ext (by
        let _ := FirstOrder.Ring.compatibleRingOfRing kA
        let _ := FirstOrder.Ring.compatibleRingOfRing kB
        have h := hf_hom 2 .add ![⟨a.1, a.2⟩, ⟨b.1, b.2⟩]
        have ha' : @Structure.funMap _ k₁ k₁.toSubstructure.inducedStructure 2 .add
            ![⟨a.1, a.2⟩, ⟨b.1, b.2⟩] = ⟨a.1 + b.1, (elemSubToSubfield k₁).add_mem a.2 b.2⟩ := by
          have h1 := k₁.subtype.toEmbedding.map_fun
            (.add : Language.ring.Functions 2) ![⟨a.1, a.2⟩, ⟨b.1, b.2⟩]
          exact Subtype.ext (by simpa [FirstOrder.Ring.CompatibleRing.funMap_add] using h1)
        rw [ha'] at h; simpa [FirstOrder.Ring.CompatibleRing.funMap_add] using h) }
  exact ⟨l₁, e₁, fun i ↦ hfr i⟩

/-- Value-group divisibility transfers to a larger subfield having the same value group. -/
theorem isDivisibleValueGroup_of_exists_val_eq {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} {E E' : Subfield K} (hE : E ≤ E')
    (hdiv : (A.comap E.subtype).IsDivisibleValueGroup)
    (hval : ∀ z : E', ∃ c : E, A.valuation (z : K) = A.valuation (c : K)) :
    (A.comap E'.subtype).IsDivisibleValueGroup := by
  rw [isDivisibleValueGroup_iff]; intro n hn g
  obtain ⟨z, hz⟩ := (A.comap E'.subtype).valuation_surjective (g : (A.comap E'.subtype).ValueGroup)
  obtain ⟨c, hc⟩ := hval z
  have hc0 : c ≠ 0 := fun h0 ↦ g.ne_zero (by
    rw [← hz, Valuation.zero_iff]; exact Subtype.ext (A.valuation.zero_iff.mp (by simp [hc, h0])))
  obtain ⟨u, hu⟩ := (isDivisibleValueGroup_iff.mp hdiv) n hn
    (Units.mk0 ((A.comap E.subtype).valuation c)
      ((A.comap E.subtype).valuation.ne_zero_iff.mpr hc0))
  obtain ⟨w, hw⟩ := (A.comap E.subtype).valuation_surjective (u : (A.comap E.subtype).ValueGroup)
  have hw0 : w ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hw, h0, map_zero])
  let w' : E' := ⟨w.1, hE w.2⟩
  refine ⟨Units.mk0 ((A.comap E'.subtype).valuation w')
    ((A.comap E'.subtype).valuation.ne_zero_iff.mpr fun h0 ↦
      hw0 (Subtype.ext (congrArg (fun x : E' ↦ (x : K)) h0))), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hz,
    valuation_eq_iff_of_comap_eq (rfl : A.comap E'.subtype = A.comap E'.subtype)]
  change A.valuation ((w' ^ n : E') : K) = A.valuation (z : K); rw [hc]
  have hwn : A.valuation (E.subtype (w ^ n)) = A.valuation (E.subtype c) := by
    rw [← valuation_eq_iff_of_comap_eq (rfl : A.comap E.subtype = A.comap E.subtype), map_pow, hw]
    exact congrArg Units.val hu
  simpa [w'] using hwn

/-- The union of a countable increasing chain of Henselian subfields of `(K, A)` is Henselian. -/
theorem henselianLocalRing_iSup_nat {K : Type u} [_root_.Field K] {A : ValuationSubring K}
    {E : ℕ → Subfield K} (hmono : Monotone E)
    (hH : ∀ n, HenselianLocalRing (A.comap (E n).subtype)) :
    HenselianLocalRing (A.comap (⨆ n, E n).subtype) := by
  classical
  let E_sup := ⨆ n, E n; let A_sup := A.comap E_sup.subtype
  refine ⟨fun P hPm a₀ ha₀ hda₀ ↦ ?_⟩
  choose idx hidx using fun z : E_sup ↦ (Subfield.mem_iSup_of_directed hmono.directed_le).mp z.2
  let N : ℕ := max (idx a₀.1) ((Finset.range (P.natDegree + 1)).sup fun i ↦ idx (P.coeff i).1)
  have hEN : E N ≤ E_sup := le_iSup E N
  let incl : A.comap (E N).subtype →+* A_sup :=
    { toFun := fun x ↦ ⟨⟨x.1.1, hEN x.1.2⟩, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let a₀' : A.comap (E N).subtype := ⟨⟨a₀.1.1, hmono (le_max_left _ _) (hidx a₀.1)⟩, a₀.2⟩
  have hcN : ∀ i, (P.coeff i).1.1 ∈ E N := fun i ↦ by
    by_cases hi : i < P.natDegree + 1
    · exact hmono ((Finset.le_sup (f := fun j ↦ idx (P.coeff j).1)
        (Finset.mem_range.mpr hi)).trans (le_max_right _ _)) (hidx (P.coeff i).1)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact (E N).zero_mem
  let cN : ℕ → A.comap (E N).subtype := fun i ↦ ⟨⟨(P.coeff i).1.1, hcN i⟩, (P.coeff i).2⟩
  let PN : (A.comap (E N).subtype)[X] :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (cN i)
  have hPN_coeff : ∀ i, PN.coeff i = if i < P.natDegree + 1 then cN i else 0 := fun i ↦ by
    change (Polynomial.lcoeff _ i) (∑ j ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial j (cN j)) = _
    simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
  have hPN_map : PN.map incl = P := by
    ext i; rw [Polynomial.coeff_map, hPN_coeff]; by_cases hi : i < P.natDegree + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hPN_deg : PN.natDegree = P.natDegree := le_antisymm
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    (by rw [← hPN_map]; exact Polynomial.natDegree_map_le)
  have hPN_monic : PN.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hPN_deg]; apply Subtype.ext; apply Subtype.ext
    simpa [Polynomial.coeff_map, incl, hPm.leadingCoeff] using
      congrArg (fun Q : A_sup[X] ↦ (Q.coeff P.natDegree).1.1) hPN_map
  have hincl_max : ∀ u : A.comap (E N).subtype,
      incl u ∈ maximalIdeal A_sup ↔ u ∈ maximalIdeal (A.comap (E N).subtype) := fun u ↦ by
    rw [← coe_mem_nonunits_iff, ← coe_mem_nonunits_iff]
    change (Subfield.inclusion hEN u.1) ∈ A_sup.nonunits ↔ u.1 ∈ (A.comap (E N).subtype).nonunits
    rw [A_sup.mem_nonunits_iff, (A.comap (E N).subtype).mem_nonunits_iff]
    have hcomap : A_sup.comap (Subfield.inclusion hEN) = A.comap (E N).subtype := rfl
    simpa using (valuation_lt_iff_of_comap_eq hcomap (x := u.1) (y := 1)).symm
  have hev : incl (Polynomial.eval a₀' PN) = Polynomial.eval a₀ P := by
    rw [show a₀ = incl a₀' from rfl, ← hPN_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  have hdev : incl (Polynomial.eval a₀' (Polynomial.derivative PN)) =
      Polynomial.eval a₀ (Polynomial.derivative P) := by
    rw [show a₀ = incl a₀' from rfl, ← hPN_map, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval₂_hom]
  have hunit : IsUnit (Polynomial.eval a₀' (Polynomial.derivative PN)) := by
    by_contra hnu; have h1 := (hincl_max _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    rw [hdev] at h1; exact ((IsLocalRing.mem_maximalIdeal _).mp h1) hda₀
  have _ := hH N; obtain ⟨r, hr_root, hr_sub⟩ := HenselianLocalRing.is_henselian PN hPN_monic a₀'
    ((hincl_max _).mp (hev.symm ▸ ha₀)) hunit
  refine ⟨incl r, ?_, (hincl_max (r - a₀')).mpr hr_sub⟩
  rw [Polynomial.IsRoot, ← hPN_map, Polynomial.eval_map, Polynomial.eval₂_hom, hr_root, map_zero]

end HenselizationAndAlgebraic

end PaperLib.FirstOrder.ValuedField
