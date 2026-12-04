module

public import PaperLib.FieldTheory.Galois.PClosedField
public import PaperLib.NumberTheory.ClassFieldTheory.GlobalBrauerAdmissibility.SchurIndex

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Algebra.CentralSimple.Centralizer.Basic
import TauCeti.FieldTheory.Minpoly.Lifts

/-!
# $p$-Special Closures, Universal Embedding, and Brauer Schur Index

An extension $L / F$ of fields is a *$p$-special closure* (`Field.IsPSpecialClosure p F L`) if
$L / F$ is algebraic, $L$ is $p$-closed (`Field.IsPClosed p L`), and no finite-dimensional
intermediate extension $E$ of $L / F$ has degree $[E : F]$ divisible by $p$. This module develops
existence via `Field.pClosure`, rigidity over $p$-closed fields, scalar-tower permanence, classical
witnesses, universal embedding and uniqueness up to $F$-algebra isomorphism, $p$-group Galois
groups, central simple algebra indices over $p$-closed fields, algebraic descent, and the primary
Schur index formula $\mathrm{ind}(L \otimes_F A) = p^{v_p(\mathrm{ind}(A))}$.

## Main declarations

* `Field.IsPSpecialClosure`, `Field.isPSpecialClosure_iff`, `Field.isPSpecialClosure_iff_coprime`,
  `Field.isPSpecialClosure_pClosure`, `Field.IsPSpecialClosure.tower_top`,
  `Field.IsPSpecialClosure.of_finiteDimensional_not_dvd`: $p$-special closures, existence, and
  scalar-tower permanence.
* `Field.IsPClosed.nonempty_algHom_of_forall_not_dvd_finrank`,
  `Field.IsPSpecialClosure.bijective_algHom`, `Field.IsPSpecialClosure.algEquivOfAlgHom`,
  `Field.IsPSpecialClosure.nonempty_algEquiv`: universal embedding and uniqueness.
* `Field.IsPClosed.exists_index_eq_pow`, `TauCeti.Algebra.mul_index_dvd_deg_of_algHom_matrix`,
  `TauCeti.Algebra.padicValNat_index_baseChange_of_not_dvd`,
  `TauCeti.Algebra.exists_intermediateField_finiteDimensional_index_eq`,
  `TauCeti.Algebra.index_baseChange_of_isPSpecialClosure`,
  `TauCeti.BrauerGroup.index_baseChange_of_isPSpecialClosure`: Schur indices over $p$-closed fields
  and $p$-special closures.
-/

@[expose] public section

open scoped IntermediateField TensorProduct
open Polynomial IntermediateField

/-- In an algebraic field extension $M / F$, for every intermediate field $E$ of $M / F$ and every
$\alpha \in M$, the minimal polynomial of $\alpha$ over $E$ has degree dividing $[E_1 : F]$ for
some finite-dimensional intermediate field $E_1$ of $M / F$. -/
theorem IntermediateField.exists_finiteDimensional_natDegree_minpoly_dvd {F M : Type*}
    [Field F] [Field M] [Algebra F M] [Algebra.IsAlgebraic F M] (E : IntermediateField F M)
    (α : M) :
    ∃ E₁ : IntermediateField F M, FiniteDimensional F E₁ ∧
      (minpoly E α).natDegree ∣ Module.finrank F E₁ := by
  classical
  let S₀ : Finset M := Finset.image (fun n ↦ ((minpoly E α).coeff n : M)) (minpoly E α).support
  let E₀ : IntermediateField F M := IntermediateField.adjoin F (S₀ : Set M)
  have hE₀_le : E₀ ≤ E := IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨n, -, rfl⟩; exact ((minpoly E α).coeff n).2
  have : FiniteDimensional F E₀ :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let _ : Algebra E₀ E := (IntermediateField.inclusion hE₀_le).toRingHom.toAlgebra
  have : IsScalarTower E₀ E M := IsScalarTower.of_algebraMap_eq' rfl
  have hlifts : minpoly E α ∈ lifts (algebraMap E₀ E) := (lifts_iff_coeff_lifts _).mpr fun n ↦ by
    by_cases hn : n ∈ (minpoly E α).support
    · exact ⟨⟨((minpoly E α).coeff n : M),
        IntermediateField.subset_adjoin F _ (Finset.mem_image_of_mem _ hn)⟩, rfl⟩
    · exact ⟨0, by simpa using (notMem_support_iff.mp hn).symm⟩
  have hα_intE : IsIntegral E α := Algebra.IsIntegral.isIntegral α
  have hα_int₀ : IsIntegral E₀ α := Algebra.IsIntegral.isIntegral α
  have : FiniteDimensional E₀ E₀⟮α⟯ := adjoin.finiteDimensional hα_int₀
  refine ⟨(E₀⟮α⟯).restrictScalars F, FiniteDimensional.trans F E₀ E₀⟮α⟯, ?_⟩
  rw [← adjoin.finrank hα_intE,
    ← IntermediateField.finrank_adjoin_simple_eq_of_minpoly_mem_lifts hlifts]
  exact (Module.finrank_mul_finrank F E₀ E₀⟮α⟯).symm ▸ dvd_mul_left _ _

section PSpecialClosure

namespace Field

/-- An extension $L / F$ of fields is a *$p$-special closure* of $F$ if $L / F$ is algebraic, $L$
is $p$-closed (`Field.IsPClosed`), and no finite-dimensional intermediate extension $E$ of $L / F$
has degree $[E : F]$ divisible by $p$. -/
def IsPSpecialClosure (p : ℕ) (F L : Type*) [Field F] [Field L] [Algebra F L] : Prop :=
  Algebra.IsAlgebraic F L ∧ IsPClosed p L ∧
    ∀ E : IntermediateField F L, FiniteDimensional F E → ¬ p ∣ Module.finrank F E

/-- Characterization of `Field.IsPSpecialClosure` by its three defining properties. -/
@[simp, grind =]
theorem isPSpecialClosure_iff (p : ℕ) (F L : Type*) [Field F] [Field L] [Algebra F L] :
    IsPSpecialClosure p F L ↔ Algebra.IsAlgebraic F L ∧ IsPClosed p L ∧
      ∀ E : IntermediateField F L, FiniteDimensional F E → ¬ p ∣ Module.finrank F E := Iff.rfl

/-- A $p$-special closure $L / F$ is an algebraic field extension. -/
theorem IsPSpecialClosure.isAlgebraic {p : ℕ} {F L : Type*} [Field F] [Field L] [Algebra F L]
    (h : IsPSpecialClosure p F L) : Algebra.IsAlgebraic F L := h.1

/-- The top field of a $p$-special closure $L / F$ is $p$-closed. -/
theorem IsPSpecialClosure.isPClosed {p : ℕ} {F L : Type*} [Field F] [Field L] [Algebra F L]
    (h : IsPSpecialClosure p F L) : IsPClosed p L := h.2.1

/-- Every finite-dimensional intermediate extension $E$ of a $p$-special closure $L / F$ has degree
$[E : F]$ not divisible by $p$. -/
theorem IsPSpecialClosure.not_dvd_finrank {p : ℕ} {F L : Type*} [Field F] [Field L] [Algebra F L]
    (h : IsPSpecialClosure p F L) (E : IntermediateField F L) [hE : FiniteDimensional F E] :
    ¬ p ∣ Module.finrank F E := h.2.2 E hE

/-- For a prime $p$, every finite-dimensional intermediate extension $E$ of a $p$-special closure
$L / F$ has degree $[E : F]$ coprime to $p$. -/
theorem IsPSpecialClosure.coprime_finrank {p : ℕ} [Fact p.Prime] {F L : Type*} [Field F] [Field L]
    [Algebra F L] (h : IsPSpecialClosure p F L) (E : IntermediateField F L)
    [FiniteDimensional F E] : (Module.finrank F E).Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr (h.not_dvd_finrank E)).symm

/-- Any finite field extension $E / F$ admitting an $F$-algebra homomorphism into a $p$-special
closure $L / F$ has degree $[E : F]$ not divisible by $p$. -/
theorem IsPSpecialClosure.not_dvd_finrank_of_algHom {p : ℕ} {F L E : Type*} [Field F] [Field L]
    [Field E] [Algebra F L] [Algebra F E] [FiniteDimensional F E] (h : IsPSpecialClosure p F L)
    (ι : E →ₐ[F] L) : ¬ p ∣ Module.finrank F E := by
  let e : E ≃ₐ[F] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional F ι.fieldRange := Module.Finite.equiv e.toLinearEquiv
  exact e.toLinearEquiv.finrank_eq ▸ h.not_dvd_finrank ι.fieldRange

/-- For a prime $p$, an extension $L / F$ is a $p$-special closure if and only if $L / F$ is
algebraic, $L$ is $p$-closed, and every finite-dimensional intermediate extension $E$ of $L / F$
has degree $[E : F]$ coprime to $p$. -/
theorem isPSpecialClosure_iff_coprime (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F] [Field L]
    [Algebra F L] :
    IsPSpecialClosure p F L ↔ Algebra.IsAlgebraic F L ∧ IsPClosed p L ∧
      ∀ E : IntermediateField F L, FiniteDimensional F E → (Module.finrank F E).Coprime p :=
  ⟨fun h ↦ ⟨h.1, h.2.1, fun E _ ↦ h.coprime_finrank E⟩, fun ⟨halg, hpc, hcop⟩ ↦
    ⟨halg, hpc, fun E hE ↦ (Nat.Prime.coprime_iff_not_dvd Fact.out).mp (hcop E hE).symm⟩⟩

end Field

namespace AlgEquiv

/-- Being a $p$-special closure of $F$ transfers along an $F$-algebra isomorphism. -/
theorem isPSpecialClosure {p : ℕ} {F L₁ L₂ : Type*} [Field F] [Field L₁] [Field L₂]
    [Algebra F L₁] [Algebra F L₂] (e : L₁ ≃ₐ[F] L₂) (h : Field.IsPSpecialClosure p F L₁) :
    Field.IsPSpecialClosure p F L₂ := by
  have := h.isAlgebraic
  have halg₂ : Algebra.IsAlgebraic F L₂ := ⟨fun x ↦ by
    obtain ⟨q, hq0, hqx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) (e.symm x)
    exact ⟨q, hq0, e.symm.injective (by simpa [aeval_algEquiv] using hqx)⟩⟩
  exact ⟨halg₂, e.isPClosed_iff.mp h.isPClosed,
    fun E _ ↦ h.not_dvd_finrank_of_algHom (e.symm.toAlgHom.comp E.val)⟩

/-- Being a $p$-special closure of $F$ is invariant under $F$-algebra isomorphism. -/
theorem isPSpecialClosure_iff {p : ℕ} {F L₁ L₂ : Type*} [Field F] [Field L₁] [Field L₂]
    [Algebra F L₁] [Algebra F L₂] (e : L₁ ≃ₐ[F] L₂) :
    Field.IsPSpecialClosure p F L₁ ↔ Field.IsPSpecialClosure p F L₂ :=
  ⟨e.isPSpecialClosure, e.symm.isPSpecialClosure⟩

end AlgEquiv

namespace Field

/-- For every field $F$ and prime $p$, `Field.pClosure` is a $p$-special closure of $F$. -/
theorem isPSpecialClosure_pClosure (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] :
    IsPSpecialClosure p F (pClosure p F) :=
  ⟨isAlgebraic_pClosure p F, isPClosed_pClosure p F,
    fun E _ ↦ not_dvd_finrank_of_le_pClosure p E⟩

/-- For every field $F$ and prime $p$, there exists an intermediate field $L$ of $\overline{F} / F$
that is a $p$-special closure of $F$. -/
theorem exists_isPSpecialClosure (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] :
    ∃ L : IntermediateField F (AlgebraicClosure F), IsPSpecialClosure p F L :=
  ⟨pClosure p F, isPSpecialClosure_pClosure p F⟩

/-- If $F$ is $p$-closed and $p \ne 1$, then $F$ is a $p$-special closure of itself. -/
theorem IsPClosed.isPSpecialClosure_self {p : ℕ} (hp : p ≠ 1) {F : Type*} [Field F]
    (hF : IsPClosed p F) : IsPSpecialClosure p F F := by
  refine ⟨inferInstance, hF, fun E _ ↦ ?_⟩
  have h1 : Module.finrank F E = 1 := Nat.dvd_one.mp <| by
    rw [← Module.finrank_self F]
    exact ⟨Module.finrank E F, (Module.finrank_mul_finrank F E F).symm⟩
  exact h1 ▸ fun hdvd ↦ hp (Nat.dvd_one.mp hdvd)

/-- If $F$ is $p$-closed and $L / F$ is a $p$-special closure of $F$, then `algebraMap F L` is
bijective. -/
theorem IsPClosed.algebraMap_bijective_of_isPSpecialClosure {p : ℕ} {F L : Type*} [Field F]
    [Field L] [Algebra F L] (hF : IsPClosed p F) (hL : IsPSpecialClosure p F L) :
    Function.Bijective (algebraMap F L) := by
  have := hL.isAlgebraic
  refine ⟨(algebraMap F L).injective, fun x ↦ ?_⟩
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional hx
  obtain ⟨k, hk⟩ := hF.exists_finrank_eq_pow F⟮x⟯
  have hk0 : k = 0 := by
    by_contra hk_ne; exact hL.not_dvd_finrank F⟮x⟯ (hk ▸ dvd_pow_self p hk_ne)
  rw [hk0, pow_zero] at hk
  obtain ⟨c, hc⟩ :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hk).2 ⟨x, mem_adjoin_simple_self F x⟩
  exact ⟨c, congr_arg Subtype.val hc⟩

/-- If $F$ is $p$-closed and $L / F$ is a $p$-special closure of $F$, then `Algebra.ofId` promotes
to the canonical $F$-algebra isomorphism $F \simeq_F L$. -/
noncomputable def IsPClosed.algEquivOfIsPSpecialClosure {p : ℕ} {F L : Type*} [Field F] [Field L]
    [Algebra F L] (hF : IsPClosed p F) (hL : IsPSpecialClosure p F L) : F ≃ₐ[F] L :=
  AlgEquiv.ofBijective (Algebra.ofId F L) (hF.algebraMap_bijective_of_isPSpecialClosure hL)

/-- Evaluation formula for `Field.IsPClosed.algEquivOfIsPSpecialClosure`. -/
@[simp, grind =]
theorem IsPClosed.algEquivOfIsPSpecialClosure_apply {p : ℕ} {F L : Type*} [Field F] [Field L]
    [Algebra F L] (hF : IsPClosed p F) (hL : IsPSpecialClosure p F L) (c : F) :
    hF.algEquivOfIsPSpecialClosure hL c = algebraMap F L c := rfl

/-- If $F$ is $p$-closed and $L / F$ is a $p$-special closure of $F$, then $F$ and $L$ are
isomorphic as $F$-algebras. -/
theorem IsPClosed.nonempty_algEquiv_of_isPSpecialClosure {p : ℕ} {F L : Type*} [Field F] [Field L]
    [Algebra F L] (hF : IsPClosed p F) (hL : IsPSpecialClosure p F L) : Nonempty (F ≃ₐ[F] L) :=
  ⟨hF.algEquivOfIsPSpecialClosure hL⟩

/-- In a field tower $F / E / L$, if $L$ is a $p$-special closure of $F$, then $L$ is also a
$p$-special closure of $E$. -/
theorem IsPSpecialClosure.tower_top {p : ℕ} {F L : Type*} (E : Type*) [Field F] [Field E]
    [Field L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (hL : IsPSpecialClosure p F L) : IsPSpecialClosure p E L := by
  have := hL.isAlgebraic
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := F) E
  refine ⟨inferInstance, hL.isPClosed, fun M _ ↦ ?_⟩
  classical
  let jE : E →ₐ[F] L := IsScalarTower.toAlgHom F E L
  let n := Module.finrank E M
  let bn : Module.Basis (Fin n) E M := Module.finBasis E M
  let S₁ : Finset L := Finset.univ.biUnion fun i : Fin n ↦
    Finset.univ.biUnion fun j : Fin n ↦
      Finset.univ.image fun k : Fin n ↦ jE (bn.repr (bn i * bn j) k)
  let S₀ : Finset L := Finset.univ.image fun k : Fin n ↦ jE (bn.repr 1 k)
  let E₀ : IntermediateField F L := IntermediateField.adjoin F ((S₀ ∪ S₁ : Finset L) : Set L)
  have : FiniteDimensional F E₀ :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : Algebra.IsAlgebraic E₀ L := Algebra.IsAlgebraic.tower_top (K := F) E₀
  let W_sub : Submodule E₀ L := Submodule.span E₀ (Set.range fun i : Fin n ↦ (bn i : L))
  have h_exp : ∀ x : M, (x : L) = ∑ k : Fin n, jE (bn.repr x k) * (bn k : L) := fun x ↦ by
    have hrepr := congr_arg Subtype.val (bn.sum_repr x)
    rw [AddSubmonoidClass.coe_finsetSum] at hrepr
    exact hrepr.symm.trans (Finset.sum_congr rfl fun k _ ↦ by
      rw [IntermediateField.coe_smul, Algebra.smul_def]; rfl)
  have h1_mem : (1 : L) ∈ W_sub := by
    change ((1 : M) : L) ∈ W_sub
    rw [h_exp 1]
    refine W_sub.sum_mem fun k _ ↦ ?_
    have hc : jE (bn.repr 1 k) ∈ E₀ := IntermediateField.subset_adjoin F _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    simpa [Algebra.smul_def] using W_sub.smul_mem ⟨_, hc⟩ (Submodule.subset_span ⟨k, rfl⟩)
  have hmul_mem : ∀ x ∈ W_sub, ∀ y ∈ W_sub, x * y ∈ W_sub := fun x hx ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv y hy ↦ by rw [add_mul]; exact W_sub.add_mem (hu y hy) (hv y hy))
      (fun c _ _ hu y hy ↦ by
        rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]; exact W_sub.smul_mem c (hu y hy)) hx
    rintro _ ⟨i, rfl⟩ y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact W_sub.add_mem hu hv)
      (fun c _ _ hu ↦ by
        rw [Algebra.smul_def, ← mul_assoc, mul_comm (bn i : L), mul_assoc, ← Algebra.smul_def]
        exact W_sub.smul_mem c hu) hy
    rintro _ ⟨j, rfl⟩
    change ((bn i * bn j : M) : L) ∈ W_sub
    rw [h_exp (bn i * bn j)]
    refine W_sub.sum_mem fun k _ ↦ ?_
    have hc : jE (bn.repr (bn i * bn j) k) ∈ E₀ := IntermediateField.subset_adjoin F _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩⟩))
    simpa [Algebra.smul_def] using W_sub.smul_mem ⟨_, hc⟩ (Submodule.subset_span ⟨k, rfl⟩)
  let R₀ : Subalgebra E₀ L :=
    { W_sub with
      one_mem' := h1_mem
      mul_mem' := fun {x y} hx hy ↦ hmul_mem x hx y hy
      algebraMap_mem' := fun c ↦ by
        simpa [Algebra.algebraMap_eq_smul_one] using W_sub.smul_mem c h1_mem }
  let W_int : IntermediateField E₀ L :=
    IntermediateField.adjoin E₀ (Set.range fun i : Fin n ↦ (bn i : L))
  have : FiniteDimensional E₀ W_int :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have hW_le : ∀ x ∈ W_int, x ∈ W_sub := by
    have hsub : W_int.toSubalgebra ≤ R₀ := by
      rw [IntermediateField.adjoin_toSubalgebra]
      exact Algebra.adjoin_le fun _ hx ↦ Submodule.subset_span hx
    exact fun x hx ↦ hsub hx
  have hli : LinearIndependent E₀
      (fun i : Fin n ↦ (⟨(bn i : L), IntermediateField.subset_adjoin E₀ _ ⟨i, rfl⟩⟩ : W_int)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hgL : ∑ k : Fin n, ((g k : E₀) : L) * (bn k : L) = 0 := by
      simpa [Algebra.smul_def] using congr_arg Subtype.val hg
    have hE₀_le : E₀ ≤ jE.fieldRange := IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
      rcases Finset.mem_union.mp hz with hz0 | hz1
      · rcases Finset.mem_image.mp hz0 with ⟨k, -, rfl⟩; exact ⟨bn.repr 1 k, rfl⟩
      · rcases Finset.mem_biUnion.mp hz1 with ⟨i', -, hzi⟩
        rcases Finset.mem_biUnion.mp hzi with ⟨j', -, hzij⟩
        rcases Finset.mem_image.mp hzij with ⟨k, -, rfl⟩
        exact ⟨bn.repr (bn i' * bn j') k, rfl⟩
    choose c hc using fun k : Fin n ↦ hE₀_le (g k).2
    have hgM : ∑ k : Fin n, c k • bn k = 0 := Subtype.ext <| by
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hgL
      rw [IntermediateField.coe_smul, Algebra.smul_def]; exact congr_arg (· * (bn k : L)) (hc k)
    exact Subtype.ext (by
      rw [← hc i, Fintype.linearIndependent_iff.mp bn.linearIndependent c hgM i, map_zero]; rfl)
  have hsub_le : W_sub ≤ W_int.toSubmodule :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ IntermediateField.subset_adjoin E₀ _ ⟨i, rfl⟩
  let b₀ : Module.Basis (Fin n) E₀ W_int := Module.Basis.mk hli fun ⟨x, hx⟩ _ ↦
    Submodule.span_induction (p := fun y hy ↦ (⟨y, hsub_le hy⟩ : W_int) ∈ _)
      (fun _ ⟨i, hi⟩ ↦ by subst hi; exact Submodule.subset_span ⟨i, rfl⟩)
      (Submodule.zero_mem _) (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv)
      (fun c _ _ hu ↦ Submodule.smul_mem _ c hu) (hW_le x hx)
  let W_F : IntermediateField F L := W_int.restrictScalars F
  have : FiniteDimensional F W_F := FiniteDimensional.trans F E₀ W_int
  have hfin_WF : Module.finrank F W_F = Module.finrank F E₀ * n :=
    (Module.finrank_mul_finrank F E₀ W_int).symm.trans <| by
      rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  exact fun hpn ↦ hL.not_dvd_finrank W_F (hfin_WF ▸ dvd_mul_of_dvd_right hpn _)

/-- In a field tower $F / E / L$ where $E / F$ is finite of prime-to-$p$ degree ($p$ prime), if $L$
is a $p$-special closure of $E$, then $L$ is a $p$-special closure of $F$. -/
theorem IsPSpecialClosure.of_finiteDimensional_not_dvd {p : ℕ} [Fact p.Prime] {F E L : Type*}
    [Field F] [Field E] [Field L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [FiniteDimensional F E] (hEF : ¬ p ∣ Module.finrank F E) (hEL : IsPSpecialClosure p E L) :
    IsPSpecialClosure p F L := by
  have := hEL.isAlgebraic
  refine ⟨Algebra.IsAlgebraic.trans F E L, hEL.isPClosed, fun M _ ↦ ?_⟩
  classical
  let b := Module.finBasis F M
  let S : Finset L := Finset.univ.image fun i ↦ (b i : L)
  let EM : IntermediateField E L := IntermediateField.adjoin E (S : Set L)
  have : FiniteDimensional E EM :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let EM_F : IntermediateField F L := EM.restrictScalars F
  have : FiniteDimensional F EM_F := FiniteDimensional.trans F E EM
  have hM_le : M ≤ EM_F := IntermediateField.le_of_forall_basis_mem b fun i ↦
    IntermediateField.subset_adjoin E (S : Set L) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hnot_dvd_EMF : ¬ p ∣ Module.finrank F EM_F :=
    (Module.finrank_mul_finrank F E EM).symm ▸ fun hdvd ↦
      ((Fact.out : p.Prime).dvd_mul.mp hdvd).elim hEF (hEL.not_dvd_finrank EM)
  have hdvd_M : Module.finrank F M ∣ Module.finrank F EM_F := by
    rw [← (IntermediateField.restrictAlgEquiv hM_le).symm.toLinearEquiv.finrank_eq,
      ← Module.finrank_mul_finrank F (IntermediateField.restrict hM_le) EM_F]
    exact dvd_mul_right _ _
  exact fun hpM ↦ hnot_dvd_EMF (hpM.trans hdvd_M)

end Field

/-- $\mathbb{R}$ is a $2$-special closure of itself. -/
theorem Real.isPSpecialClosure_two_self : Field.IsPSpecialClosure 2 ℝ ℝ :=
  Real.isPClosed_two.isPSpecialClosure_self (by decide)

/-- For $p \ne 2$, $\mathbb{R}$ is not a $p$-special closure of itself. -/
theorem Real.not_isPSpecialClosure_self_of_ne_two {p : ℕ} (hp : p ≠ 2) :
    ¬ Field.IsPSpecialClosure p ℝ ℝ :=
  fun h ↦ Real.not_isPClosed_of_ne_two hp h.isPClosed

/-- $\mathbb{R}$ is not a $3$-special closure of itself. -/
theorem Real.not_isPSpecialClosure_three_self : ¬ Field.IsPSpecialClosure 3 ℝ ℝ :=
  Real.not_isPSpecialClosure_self_of_ne_two (by decide)

/-- For every $p \in \mathbb{N}$ with $p \ne 1$ and $p \ne 2$, $\mathbb{C}$ is a $p$-special
closure of $\mathbb{R}$. -/
theorem Complex.isPSpecialClosure_real_of_ne_one_of_ne_two {p : ℕ} (hp1 : p ≠ 1) (hp2 : p ≠ 2) :
    Field.IsPSpecialClosure p ℝ ℂ := by
  refine ⟨inferInstance, Field.IsPClosed.of_isAlgClosed p ℂ, fun E _ hdvd ↦ ?_⟩
  have hE2 : Module.finrank ℝ E ∣ 2 := by
    rw [← Complex.finrank_real_complex]
    exact ⟨Module.finrank E ℂ, (Module.finrank_mul_finrank ℝ E ℂ).symm⟩
  have hp_dvd2 : p ∣ 2 := hdvd.trans hE2
  have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd2
  rcases p with _ | _ | _ | p
  · exact absurd (zero_dvd_iff.mp hp_dvd2) (by decide)
  · exact hp1 rfl
  · exact hp2 rfl
  · omega

/-- For every odd prime $p$, $\mathbb{C}$ is a $p$-special closure of $\mathbb{R}$. -/
theorem Complex.isPSpecialClosure_real_of_prime_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Field.IsPSpecialClosure p ℝ ℂ :=
  Complex.isPSpecialClosure_real_of_ne_one_of_ne_two (Fact.out : p.Prime).ne_one hp2

/-- $\mathbb{C}$ is a $3$-special closure of $\mathbb{R}$. -/
theorem Complex.isPSpecialClosure_three_real : Field.IsPSpecialClosure 3 ℝ ℂ :=
  Complex.isPSpecialClosure_real_of_ne_one_of_ne_two (by decide) (by decide)

/-- $\mathbb{C}$ is not a $2$-special closure of $\mathbb{R}$. -/
theorem Complex.not_isPSpecialClosure_two_real : ¬ Field.IsPSpecialClosure 2 ℝ ℂ := fun h ↦ by
  have hndvd := h.not_dvd_finrank (⊤ : IntermediateField ℝ ℂ)
  rw [IntermediateField.finrank_top', Complex.finrank_real_complex] at hndvd
  exact hndvd (dvd_refl 2)

/-- Non-vacuity witness: for every prime $p$, there exist nontrivial fields $F, L$ such that $L$ is
a $p$-special closure of $F$. -/
theorem Field.exists_nontrivial_isPSpecialClosure (p : ℕ) [Fact p.Prime] :
    ∃ (F L : Type) (_ : Field F) (_ : Field L) (_ : Algebra F L)
      (_ : Nontrivial F) (_ : Nontrivial L), Field.IsPSpecialClosure p F L := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Real.isPSpecialClosure_two_self⟩
  · exact ⟨ℝ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Complex.isPSpecialClosure_real_of_prime_ne_two hp2⟩

/-- Non-tautology witness: for every $p \in \mathbb{N}$, there exist nontrivial fields $F, L$ such
that $L$ is not a $p$-special closure of $F$. -/
theorem Field.exists_nontrivial_not_isPSpecialClosure (p : ℕ) :
    ∃ (F L : Type) (_ : Field F) (_ : Field L) (_ : Algebra F L)
      (_ : Nontrivial F) (_ : Nontrivial L), ¬ Field.IsPSpecialClosure p F L := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact ⟨ℝ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Complex.not_isPSpecialClosure_two_real⟩
  · exact ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Real.not_isPSpecialClosure_self_of_ne_two hp2⟩

end PSpecialClosure

section EmbeddingUniqueness

namespace Field

/-- **Universal Embedding Theorem**: if $M / F$ is an algebraic field extension in which no
finite-dimensional intermediate field has degree over $F$ divisible by $p$, and $L / F$ is a field
extension with $L$ $p$-closed, then there exists an $F$-algebra homomorphism $M \to_F L$. -/
theorem IsPClosed.nonempty_algHom_of_forall_not_dvd_finrank {p : ℕ} {F M L : Type*} [Field F]
    [Field M] [Field L] [Algebra F M] [Algebra F L] [Algebra.IsAlgebraic F M]
    (hM : ∀ E : IntermediateField F M, FiniteDimensional F E → ¬ p ∣ Module.finrank F E)
    (hL : IsPClosed p L) : Nonempty (M →ₐ[F] L) := by
  obtain ⟨ϕ, hmax⟩ := zorn_le₀ (Set.univ : Set (IntermediateField.Lifts F M L))
    fun c _ hc ↦ ⟨_, trivial, IntermediateField.Lifts.le_union c hc⟩
  have hE_top : ϕ.carrier = ⊤ := eq_top_iff.mpr fun α _ ↦ by
    obtain ⟨E₁, hfin₁, hdvd₁⟩ :=
      IntermediateField.exists_finiteDimensional_natDegree_minpoly_dvd ϕ.carrier α
    have hndvd : ¬ p ∣ (minpoly ϕ.carrier α).natDegree :=
      fun hp_deg ↦ hM E₁ hfin₁ (hp_deg.trans hdvd₁)
    let _ : Algebra ϕ.carrier L := ϕ.emb.toRingHom.toAlgebra
    let fL : L[X] := (minpoly ϕ.carrier α).map ϕ.emb.toRingHom
    have hndvdL : ¬ p ∣ fL.natDegree := by
      rwa [natDegree_map_eq_of_injective ϕ.emb.toRingHom.injective]
    obtain ⟨β, hβ⟩ := hL.exists_isRoot_of_not_dvd_natDegree hndvdL
    have hα_int : IsIntegral ϕ.carrier α := Algebra.IsIntegral.isIntegral α
    let pb : PowerBasis ϕ.carrier ϕ.carrier⟮α⟯ := adjoin.powerBasis hα_int
    have hmin_pb : minpoly ϕ.carrier pb.gen = minpoly ϕ.carrier α :=
      (minpoly.algHom_eq ϕ.carrier⟮α⟯.val ϕ.carrier⟮α⟯.val.injective pb.gen).symm.trans
        (congr_arg (minpoly ϕ.carrier) (congr_arg ϕ.carrier⟮α⟯.val (adjoin.powerBasis_gen hα_int)))
    have heval : aeval β (minpoly ϕ.carrier pb.gen) = 0 := by
      rw [hmin_pb, aeval_def]; rwa [Polynomial.IsRoot.def, Polynomial.eval_map] at hβ
    let ψ : ϕ.carrier⟮α⟯ →ₐ[ϕ.carrier] L := pb.lift β heval
    let E' : IntermediateField F M := (ϕ.carrier⟮α⟯).restrictScalars F
    let ι' : E' →ₐ[F] L :=
      { ψ.toRingHom with
        commutes' := fun c ↦ by
          have hc : (algebraMap F E' c : ϕ.carrier⟮α⟯) =
              algebraMap ϕ.carrier ϕ.carrier⟮α⟯ (algebraMap F ϕ.carrier c) := rfl
          exact (congr_arg ψ hc).trans
            ((ψ.commutes (algebraMap F ϕ.carrier c)).trans (ϕ.emb.commutes c)) }
    have hle : ϕ ≤ ⟨E', ι'⟩ := ⟨fun x hx ↦ ϕ.carrier⟮α⟯.algebraMap_mem ⟨x, hx⟩, ψ.commutes⟩
    exact (hmax.2 trivial hle).1 (mem_adjoin_simple_self ϕ.carrier α)
  exact ⟨ϕ.emb.comp ((IntermediateField.equivOfEq hE_top).trans
    (IntermediateField.topEquiv (F := F) (E := M))).symm.toAlgHom⟩

/-- Every finite field extension $M / F$ of degree $[M : F]$ not divisible by $p$ embeds as an
$F$-algebra into any $p$-closed extension $L / F$. -/
theorem IsPClosed.nonempty_algHom_of_not_dvd_finrank_field {p : ℕ} {F M L : Type*} [Field F]
    [Field M] [Field L] [Algebra F M] [Algebra F L] [FiniteDimensional F M]
    (hM : ¬ p ∣ Module.finrank F M) (hL : IsPClosed p L) : Nonempty (M →ₐ[F] L) :=
  hL.nonempty_algHom_of_forall_not_dvd_finrank fun E _ hpE ↦
    hM (hpE.trans ⟨Module.finrank E M, (Module.finrank_mul_finrank F E M).symm⟩)

/-- Any $p$-special closure $M / F$ admits an $F$-algebra homomorphism into any $p$-closed extension
$L / F$. -/
theorem IsPSpecialClosure.nonempty_algHom {p : ℕ} {F M L : Type*} [Field F] [Field M] [Field L]
    [Algebra F M] [Algebra F L] (hM : IsPSpecialClosure p F M) (hL : IsPClosed p L) :
    Nonempty (M →ₐ[F] L) := by
  have := hM.isAlgebraic
  exact hL.nonempty_algHom_of_forall_not_dvd_finrank fun E _ ↦ hM.not_dvd_finrank E

/-- **Automatic bijectivity**: every $F$-algebra homomorphism $\sigma : L_1 \to_F L_2$ between two
$p$-special closures of $F$ is bijective. -/
theorem IsPSpecialClosure.bijective_algHom {p : ℕ} {F L₁ L₂ : Type*} [Field F] [Field L₁]
    [Field L₂] [Algebra F L₁] [Algebra F L₂] (hL₁ : IsPSpecialClosure p F L₁)
    (hL₂ : IsPSpecialClosure p F L₂) (σ : L₁ →ₐ[F] L₂) : Function.Bijective σ := by
  have := hL₂.isAlgebraic
  refine ⟨σ.injective, fun β ↦ ?_⟩
  let K₁ : IntermediateField F L₂ := σ.fieldRange
  have hK₁ : IsPClosed p K₁ := (AlgEquiv.ofInjectiveField σ).isPClosed_iff.mp hL₁.isPClosed
  have hβ_int : IsIntegral K₁ β := Algebra.IsIntegral.isIntegral β
  have : FiniteDimensional K₁ K₁⟮β⟯ := adjoin.finiteDimensional hβ_int
  obtain ⟨m, hm⟩ := hK₁.exists_natDegree_eq_pow_of_irreducible (minpoly.irreducible hβ_int)
  obtain ⟨E₁, hfin₁, hdvd₁⟩ :=
    IntermediateField.exists_finiteDimensional_natDegree_minpoly_dvd K₁ β
  have hndvd : ¬ p ∣ (minpoly K₁ β).natDegree :=
    fun hp_deg ↦ hL₂.not_dvd_finrank E₁ (hp_deg.trans hdvd₁)
  have hm0 : m = 0 := by by_contra hm_ne; exact hndvd (hm ▸ dvd_pow_self p hm_ne)
  rw [hm0, pow_zero] at hm
  obtain ⟨⟨_, x, rfl⟩, hc⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    ((adjoin.finrank hβ_int).trans hm)).2 ⟨β, mem_adjoin_simple_self K₁ β⟩
  exact ⟨x, congr_arg Subtype.val hc⟩

/-- Any $F$-algebra homomorphism $\sigma : L_1 \to_F L_2$ between two $p$-special closures of $F$
promotes canonically to an $F$-algebra isomorphism $L_1 \simeq_F L_2$. -/
noncomputable def IsPSpecialClosure.algEquivOfAlgHom {p : ℕ} {F L₁ L₂ : Type*} [Field F]
    [Field L₁] [Field L₂] [Algebra F L₁] [Algebra F L₂] (hL₁ : IsPSpecialClosure p F L₁)
    (hL₂ : IsPSpecialClosure p F L₂) (σ : L₁ →ₐ[F] L₂) : L₁ ≃ₐ[F] L₂ :=
  AlgEquiv.ofBijective σ (hL₁.bijective_algHom hL₂ σ)

/-- Evaluation formula for `Field.IsPSpecialClosure.algEquivOfAlgHom`. -/
@[simp, grind =]
theorem IsPSpecialClosure.algEquivOfAlgHom_apply {p : ℕ} {F L₁ L₂ : Type*} [Field F] [Field L₁]
    [Field L₂] [Algebra F L₁] [Algebra F L₂] (hL₁ : IsPSpecialClosure p F L₁)
    (hL₂ : IsPSpecialClosure p F L₂) (σ : L₁ →ₐ[F] L₂) (x : L₁) :
    hL₁.algEquivOfAlgHom hL₂ σ x = σ x := rfl

/-- **Uniqueness of $p$-special closures**: any two $p$-special closures $L_1$ and $L_2$ of $F$ are
isomorphic as $F$-algebras. -/
theorem IsPSpecialClosure.nonempty_algEquiv {p : ℕ} {F L₁ L₂ : Type*} [Field F] [Field L₁]
    [Field L₂] [Algebra F L₁] [Algebra F L₂] (hL₁ : IsPSpecialClosure p F L₁)
    (hL₂ : IsPSpecialClosure p F L₂) : Nonempty (L₁ ≃ₐ[F] L₂) := by
  obtain ⟨σ⟩ := hL₁.nonempty_algHom hL₂.isPClosed
  exact ⟨hL₁.algEquivOfAlgHom hL₂ σ⟩

end Field

end EmbeddingUniqueness

section GaloisAndIndexOverPClosed

universe u

namespace Field

/-- Over a $p$-closed field $K$, the Galois group of any finite Galois extension $E / K$ is a
$p$-group. -/
theorem IsPClosed.isPGroup_aut {p : ℕ} {K : Type*} [Field K] (hK : IsPClosed p K)
    (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E] :
    IsPGroup p (E ≃ₐ[K] E) := hK.isSepPClosed.isPGroup_aut E

/-- Over a $p$-closed field $K$, the Galois group of any finite Galois extension $E / K$ has
cardinality a power of $p$. -/
theorem IsPClosed.exists_card_aut_eq_pow {p : ℕ} {K : Type*} [Field K] (hK : IsPClosed p K)
    (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E] :
    ∃ m : ℕ, Nat.card (E ≃ₐ[K] E) = p ^ m := by
  obtain ⟨m, hm⟩ := hK.exists_finrank_eq_pow E
  exact ⟨m, (IsGalois.card_aut_eq_finrank K E).trans hm⟩

/-- Over a $p$-closed field $K$, the image of any group homomorphism out of a finite Galois group
$\mathrm{Gal}(E / K)$ is a $p$-group. -/
theorem IsPClosed.isPGroup_range_monoidHom {p : ℕ} {K E G : Type*} [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [Group G] (hK : IsPClosed p K)
    (φ : (E ≃ₐ[K] E) →* G) : IsPGroup p φ.range := by
  rintro ⟨_, σ, rfl⟩
  obtain ⟨k, hk⟩ := hK.isPGroup_aut E σ
  exact ⟨k, Subtype.ext (by rw [Subgroup.coe_pow, OneMemClass.coe_one, ← map_pow, hk, map_one])⟩

/-- Over a $p$-closed field $K$ for a prime $p$, the image of any group homomorphism out of a
finite Galois group $\mathrm{Gal}(E / K)$ has cardinality a power of $p$. -/
theorem IsPClosed.exists_card_range_monoidHom_eq_pow {p : ℕ} [Fact p.Prime] {K E G : Type*}
    [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [Group G]
    (hK : IsPClosed p K) (φ : (E ≃ₐ[K] E) →* G) :
    ∃ m : ℕ, Nat.card φ.range = p ^ m := by
  have : Finite (E ≃ₐ[K] E) :=
    Nat.finite_of_card_ne_zero (by rw [IsGalois.card_aut_eq_finrank]; exact Module.finrank_pos.ne')
  have : Finite φ.range := Set.finite_range φ
  exact IsPGroup.iff_card.mp (hK.isPGroup_range_monoidHom φ)

/-- Over a $p$-closed field $K$ for a prime $p$, any group homomorphism
$\varphi : \mathrm{Gal}(E / K) \to G$ from a finite Galois group over $K$ into a group $G$ with
$p \nmid \mathrm{Nat.card}(G)$ is trivial. -/
theorem IsPClosed.monoidHom_eq_one_of_not_dvd_card {p : ℕ} [Fact p.Prime] {K E G : Type*}
    [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [Group G]
    (hK : IsPClosed p K) (hG : ¬ p ∣ Nat.card G) (φ : (E ≃ₐ[K] E) →* G) : φ = 1 := by
  obtain ⟨m, hm⟩ := hK.exists_card_range_monoidHom_eq_pow φ
  have hdvd : Nat.card φ.range ∣ Nat.card G := Subgroup.card_subgroup_dvd_card φ.range
  have hm0 : m = 0 := by by_contra hm_ne; exact hG ((hm ▸ dvd_pow_self p hm_ne).trans hdvd)
  rw [hm0, pow_zero] at hm
  obtain ⟨x₀, hx₀⟩ := Nat.card_eq_one_iff_exists.mp hm
  exact MonoidHom.ext fun σ ↦ congr_arg Subtype.val ((hx₀ ⟨φ σ, σ, rfl⟩).trans (hx₀ 1).symm)

/-- Over a $p$-closed field $K$ for a prime $p$, any group homomorphism from a finite Galois group
$\mathrm{Gal}(E / K)$ into a group $G$ of cardinality coprime to $p$ is trivial. -/
theorem IsPClosed.monoidHom_eq_one_of_coprime_card {p : ℕ} [Fact p.Prime] {K E G : Type*}
    [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E] [Group G]
    (hK : IsPClosed p K) (hG : (Nat.card G).Coprime p) (φ : (E ≃ₐ[K] E) →* G) : φ = 1 :=
  hK.monoidHom_eq_one_of_not_dvd_card ((Nat.Prime.coprime_iff_not_dvd Fact.out).mp hG.symm) φ

/-- Over a $p$-closed field $K$, every finite-dimensional central simple $K$-algebra $A$ has Schur
index (`TauCeti.Algebra.index`) equal to a power of $p$. -/
theorem IsPClosed.exists_index_eq_pow {p : ℕ} {K : Type*} [Field K] (hK : IsPClosed p K)
    (A : Type*) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] : ∃ m : ℕ, TauCeti.Algebra.index K A = p ^ m := by
  obtain ⟨L, hLf, hLa, hLfin, hLdeg, -⟩ :=
    TauCeti.Algebra.exists_isSplittingField_finrank_eq_index K A
  let _ : Field L := hLf
  let _ : Algebra K L := hLa
  obtain ⟨m, hm⟩ := @IsPClosed.exists_finrank_eq_pow p K _ hK L _ _ hLfin
  exact ⟨m, hLdeg.symm.trans hm⟩

/-- Over a $p$-closed field $K$, a finite-dimensional central simple $K$-algebra whose Schur index
is not divisible by $p$ has Schur index $1$. -/
theorem IsPClosed.index_eq_one_of_not_dvd {p : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] (hK : IsPClosed p K)
    (hA : ¬ p ∣ TauCeti.Algebra.index K A) : TauCeti.Algebra.index K A = 1 := by
  obtain ⟨m, hm⟩ := hK.exists_index_eq_pow A
  have hm0 : m = 0 := by by_contra hm_ne; exact hA (hm ▸ dvd_pow_self p hm_ne)
  rw [hm, hm0, pow_zero]

/-- Over a $p$-closed field $K$, a finite-dimensional central simple $K$-algebra whose Schur index
is not divisible by $p$ is Brauer-trivial. -/
theorem IsPClosed.isBrauerTrivial_of_not_dvd_index {p : ℕ} {K A : Type u} [Field K] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hK : IsPClosed p K) (hA : ¬ p ∣ TauCeti.Algebra.index K A) :
    TauCeti.IsBrauerTrivial (TauCeti.CSA.of K A) :=
  (TauCeti.isBrauerTrivial_iff_isSplittingField K A).mpr
    ((TauCeti.Algebra.isSplittingField_self_iff_index_eq_one K A).mpr
      (hK.index_eq_one_of_not_dvd hA))

/-- Over a $p$-closed field $K$, the Brauer class of a finite-dimensional central simple $K$-algebra
whose Schur index is not divisible by $p$ is trivial. -/
theorem IsPClosed.brauerGroup_mk_eq_one_of_not_dvd_index {p : ℕ} {K A : Type u} [Field K] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hK : IsPClosed p K) (hA : ¬ p ∣ TauCeti.Algebra.index K A) :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) = 1 :=
  TauCeti.BrauerGroup.mk_eq_one_iff.mpr (hK.isBrauerTrivial_of_not_dvd_index hA)

/-- Over a $p$-closed field $K$, a finite-dimensional central simple $K$-algebra of degree coprime
to $p$ has Schur index $1$. -/
theorem IsPClosed.index_eq_one_of_coprime_deg {p : ℕ} {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] (hK : IsPClosed p K)
    (hA : (TauCeti.Algebra.deg K A).Coprime p) : TauCeti.Algebra.index K A = 1 := by
  obtain ⟨m, hm⟩ := hK.exists_index_eq_pow A
  have hcop : (p ^ m).Coprime p := hA.coprime_dvd_left (hm ▸ TauCeti.Algebra.index_dvd_deg K A)
  rcases m with _ | k
  · rw [hm, pow_zero]
  · have hp1 : p = 1 := Nat.dvd_one.mp
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p (Nat.succ_ne_zero k)) (dvd_refl p))
    rw [hm, hp1, one_pow]

/-- Over a $p$-closed field $K$, a finite-dimensional central simple $K$-algebra of degree coprime
to $p$ is Brauer-trivial. -/
theorem IsPClosed.isBrauerTrivial_of_coprime_deg {p : ℕ} {K A : Type u} [Field K] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hK : IsPClosed p K) (hA : (TauCeti.Algebra.deg K A).Coprime p) :
    TauCeti.IsBrauerTrivial (TauCeti.CSA.of K A) :=
  (TauCeti.isBrauerTrivial_iff_isSplittingField K A).mpr
    ((TauCeti.Algebra.isSplittingField_self_iff_index_eq_one K A).mpr
      (hK.index_eq_one_of_coprime_deg hA))

/-- Over a $p$-closed field $K$, the Brauer class of a finite-dimensional central simple $K$-algebra
of degree coprime to $p$ is trivial. -/
theorem IsPClosed.brauerGroup_mk_eq_one_of_coprime_deg {p : ℕ} {K A : Type u} [Field K] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hK : IsPClosed p K) (hA : (TauCeti.Algebra.deg K A).Coprime p) :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) = 1 :=
  TauCeti.BrauerGroup.mk_eq_one_iff.mpr (hK.isBrauerTrivial_of_coprime_deg hA)

end Field

end GaloisAndIndexOverPClosed

section SchurIndexPSpecialClosure

universe u

namespace TauCeti

namespace Algebra

attribute [local instance] Algebra.IsCentral.matrix

/-- **Matrix subalgebra bound**: if the $r \times r$ matrix algebra $M_r(F)$ ($r \ne 0$) admits an
$F$-algebra homomorphism into a finite-dimensional central simple $F$-algebra $A$, then
$r \cdot \mathrm{ind}(A) \mid \deg(A)$. -/
theorem mul_index_dvd_deg_of_algHom_matrix {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] {r : ℕ} (hr : r ≠ 0)
    (φ : Matrix (Fin r) (Fin r) F →ₐ[F] A) : r * index F A ∣ deg F A := by
  have : NeZero r := ⟨hr⟩
  let B : Subalgebra F A := φ.range
  let eB : Matrix (Fin r) (Fin r) F ≃ₐ[F] B := AlgEquiv.ofInjective φ φ.toRingHom.injective
  have : IsSimpleRing B := IsSimpleRing.of_ringEquiv eB.toRingEquiv inferInstance
  have : Algebra.IsCentral F B := ⟨fun z hz ↦ by
    have hz0 : eB.symm z ∈ Subalgebra.center F (Matrix (Fin r) (Fin r) F) := by
      rw [Subalgebra.mem_center_iff] at hz ⊢
      exact fun m ↦ eB.injective (by simpa using hz (eB m))
    rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hz0
    obtain ⟨c, hc⟩ := hz0
    exact Algebra.mem_bot.mpr ⟨c, by simpa using congr_arg eB hc⟩⟩
  let C : Subalgebra F A := Subalgebra.centralizer F (B : Set A)
  have : IsSimpleRing C := B.isSimpleRing_centralizer_of_isSimpleRing_tensorProduct
  have : Algebra.IsCentral F C := centralizer_isCentral B
  let eMatC : Matrix (Fin r) (Fin r) C ≃ₐ[F] A :=
    (matrixEquivTensor (Fin r) F C).trans
      ((Algebra.TensorProduct.comm F C _).trans
        ((Algebra.TensorProduct.congr eB (AlgEquiv.refl (R := F) (A₁ := C))).trans
          (tensorCentralizerAlgEquiv B)))
  have hind : index F A = index F C :=
    (index_eq_of_algEquiv eMatC.symm).trans (index_matrix r)
  have hdegB : deg F B = r := by
    rw [← deg_eq_of_algEquiv (K := F) eB]
    exact deg_eq_of_finrank_eq_sq (by rw [Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, sq])
  rw [hind, ← deg_mul_deg_centralizer B, hdegB]
  exact Nat.mul_dvd_mul_left r (index_dvd_deg F C)

/-- If $M_r(F)$ ($r \ne 0$) embeds as an $F$-algebra into a finite-dimensional central simple
$F$-algebra $A$, then $r \cdot \mathrm{ind}(A) \mid \deg(A)$. -/
theorem mul_index_dvd_deg_of_nonempty_algHom_matrix {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] {r : ℕ} (hr : r ≠ 0)
    (hφ : Nonempty (Matrix (Fin r) (Fin r) F →ₐ[F] A)) : r * index F A ∣ deg F A := by
  obtain ⟨φ⟩ := hφ; exact mul_index_dvd_deg_of_algHom_matrix hr φ

/-- Along a finite field extension $E / F$ with $p \nmid [E : F]$ ($p$ prime), scalar extension
preserves the $p$-adic valuation of the Schur index:
$v_p(\mathrm{ind}(E \otimes_F A)) = v_p(\mathrm{ind}(A))$. -/
theorem padicValNat_index_baseChange_of_not_dvd {p : ℕ} [Fact p.Prime] {F A : Type*} [Field F]
    [Ring A] [Algebra F A] [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A]
    (E : Type*) [Field E] [Algebra F E] [FiniteDimensional F E] (hEF : ¬ p ∣ Module.finrank F E) :
    padicValNat p (index E (E ⊗[F] A)) = padicValNat p (index F A) := by
  obtain ⟨K, hKf, hKa, hKfin, hKdeg, hKsplit⟩ :=
    exists_isSplittingField_finrank_eq_index E (E ⊗[F] A)
  let _ : Field K := hKf
  let _ : Algebra E K := hKa
  have : FiniteDimensional E K := hKfin
  let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
  have : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional F K := FiniteDimensional.trans F E K
  have hsplitF : IsSplittingField F A K := by
    obtain ⟨m, ⟨eK⟩⟩ := (isSplittingField_iff E (E ⊗[F] A) K).mp hKsplit
    exact (isSplittingField_iff F A K).mpr
      ⟨m, ⟨(Algebra.TensorProduct.baseChangeTowerAlgEquiv F E A K).symm.trans eK⟩⟩
  obtain ⟨q₁, hq₁⟩ := PaperLib.Algebra.index_baseChange_dvd F A E
  have hle1 : padicValNat p (index E (E ⊗[F] A)) ≤ padicValNat p (index F A) := by
    rw [hq₁, Nat.padicValNat_def, Nat.padicValNat_def,
      Nat.multiplicity_mul (index_ne_zero E (E ⊗[F] A))
        (right_ne_zero_of_mul (hq₁ ▸ index_ne_zero F A))]
    exact Nat.le_add_right _ _
  obtain ⟨q₂, hq₂⟩ : index F A ∣ Module.finrank F E * index E (E ⊗[F] A) := by
    rw [← hKdeg, Module.finrank_mul_finrank F E K]
    exact PaperLib.Algebra.index_dvd_finrank_of_isSplittingField hsplitF
  have hle2 : padicValNat p (index F A) ≤ padicValNat p (index E (E ⊗[F] A)) := by
    have hprod_ne := mul_ne_zero (Module.finrank_pos (R := F) (M := E)).ne'
      (index_ne_zero E (E ⊗[F] A))
    have hq0 : q₂ ≠ 0 := right_ne_zero_of_mul (hq₂ ▸ hprod_ne)
    rw [Nat.padicValNat_def, Nat.padicValNat_def,
      ← zero_add (multiplicity p (index E (E ⊗[F] A))),
      ← multiplicity_eq_zero_of_not_dvd hEF,
      ← Nat.multiplicity_mul (Module.finrank_pos (R := F) (M := E)).ne'
        (index_ne_zero E (E ⊗[F] A)),
      hq₂, Nat.multiplicity_mul (index_ne_zero F A) hq0]
    exact Nat.le_add_right _ _
  exact le_antisymm hle1 hle2

/-- **Finite subextension descent**: over any algebraic field extension $L / F$ and any
finite-dimensional central simple $F$-algebra $A$, there exists a finite-dimensional intermediate
field $E$ of $L / F$ such that $\mathrm{ind}(E \otimes_F A) = \mathrm{ind}(L \otimes_F A)$. -/
theorem exists_intermediateField_finiteDimensional_index_eq {F L A : Type*} [Field F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [Ring A] [Algebra F A] [Algebra.IsCentral F A]
    [IsSimpleRing A] [FiniteDimensional F A] :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧
      index E (E ⊗[F] A) = index L (L ⊗[F] A) := by
  classical
  obtain ⟨r, hr, D_L, hDL, hDLa, hDLc, hDLf, -, ⟨e_L⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing L (L ⊗[F] A)
  let _ : DivisionRing D_L := hDL
  let _ : Algebra L D_L := hDLa
  have : Algebra.IsCentral L D_L := hDLc
  have : FiniteDimensional L D_L := hDLf
  have : NeZero r := hr
  have hdeg_eq : deg F A = r * index L (L ⊗[F] A) :=
    (deg_baseChange F L A).symm.trans (deg_eq_mul_index_of_algEquiv_matrix e_L)
  let ψ_L : Matrix (Fin r) (Fin r) L →ₐ[L] L ⊗[F] A :=
    e_L.symm.toAlgHom.comp (Algebra.ofId L D_L).mapMatrix
  let n := Module.finrank F A
  let b : Module.Basis (Fin n) F A := Module.finBasis F A
  let bL : Module.Basis (Fin n) L (L ⊗[F] A) := b.baseChange L
  let u : Fin r → Fin r → L ⊗[F] A := fun i j ↦ ψ_L (Matrix.single i j 1)
  let S : Finset L := Finset.univ.biUnion fun i : Fin r ↦
    Finset.univ.biUnion fun j : Fin r ↦ Finset.univ.image fun k : Fin n ↦ bL.repr (u i j) k
  let E : IntermediateField F L := IntermediateField.adjoin F (S : Set L)
  have : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let u₀ : Fin r × Fin r → E ⊗[F] A := fun q ↦
    ∑ k : Fin n, (⟨bL.repr (u q.1 q.2) k, IntermediateField.subset_adjoin F (S : Set L)
      (Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨q.2,
        Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩⟩)⟩ : E) ⊗ₜ[F] b k
  let j_EL : E ⊗[F] A →ₐ[E] L ⊗[F] A :=
    Algebra.TensorProduct.map (Algebra.ofId E L) (AlgHom.id F A)
  have hj_inj : Function.Injective j_EL := j_EL.toRingHom.injective
  have hj_u₀ : ∀ q : Fin r × Fin r, j_EL (u₀ q) = u q.1 q.2 := fun q ↦ by
    calc j_EL (u₀ q)
      _ = ∑ k : Fin n, bL.repr (u q.1 q.2) k ⊗ₜ[F] b k := by
        rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (Algebra.TensorProduct.map (Algebra.ofId E L) (AlgHom.id F A)) _ = _; simp
      _ = ∑ k : Fin n, bL.repr (u q.1 q.2) k • bL k := Finset.sum_congr rfl fun k _ ↦ by
        rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      _ = u q.1 q.2 := bL.sum_repr (u q.1 q.2)
  let φ_lin : Matrix (Fin r) (Fin r) E →ₗ[E] E ⊗[F] A :=
    (Matrix.stdBasis E (Fin r) (Fin r)).constr E u₀
  have hj_φ : ∀ M : Matrix (Fin r) (Fin r) E,
      j_EL (φ_lin M) = ψ_L ((Algebra.ofId E L).mapMatrix M) := by
    have hfg : j_EL.toLinearMap.comp φ_lin =
        (ψ_L.toLinearMap.restrictScalars E).comp ((Algebra.ofId E L).mapMatrix).toLinearMap := by
      apply (Matrix.stdBasis E (Fin r) (Fin r)).ext
      rintro ⟨i, j⟩
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply,
        φ_lin, Module.Basis.constr_basis, hj_u₀, u]
      rw [Matrix.stdBasis_eq_single, AlgHom.mapMatrix_apply, Matrix.map_single, map_one]
    exact fun M ↦ LinearMap.congr_fun hfg M
  let φ_E : Matrix (Fin r) (Fin r) E →ₐ[E] E ⊗[F] A :=
    AlgHom.ofLinearMap φ_lin
      (hj_inj (by rw [hj_φ, map_one, map_one]; exact j_EL.toRingHom.map_one.symm))
      (fun M N ↦ hj_inj (by
        rw [hj_φ, map_mul, map_mul, ← hj_φ M, ← hj_φ N]; exact (j_EL.toRingHom.map_mul _ _).symm))
  have hdvd_BE : r * index E (E ⊗[F] A) ∣ deg E (E ⊗[F] A) :=
    mul_index_dvd_deg_of_algHom_matrix hr.ne φ_E
  rw [deg_baseChange F E A, hdeg_eq] at hdvd_BE
  have hle_1 : index E (E ⊗[F] A) ≤ index L (L ⊗[F] A) :=
    Nat.le_of_mul_le_mul_left
      (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hr.ne) (index_pos L (L ⊗[F] A))) hdvd_BE)
      (Nat.pos_of_ne_zero hr.ne)
  have hle_2 : index L (L ⊗[F] A) ≤ index E (E ⊗[F] A) := by
    rw [← index_eq_of_algEquiv (Algebra.TensorProduct.baseChangeTowerAlgEquiv F E A L)]
    exact Nat.le_of_dvd (index_pos E (E ⊗[F] A))
      (PaperLib.Algebra.index_baseChange_dvd E (E ⊗[F] A) L)
  exact ⟨E, inferInstance, le_antisymm hle_1 hle_2⟩

/-- Over a $p$-special closure $L / F$, every finite-dimensional central simple $F$-algebra $A$
achieves $\mathrm{ind}(E \otimes_F A) = \mathrm{ind}(L \otimes_F A)$ over a finite-dimensional
intermediate field $E$ of $L / F$ with $p \nmid [E : F]$. -/
theorem exists_intermediateField_isPSpecialClosure_index_eq {p : ℕ} {F L : Type*} [Field F]
    [Field L] [Algebra F L] (hL : Field.IsPSpecialClosure p F L) (A : Type*) [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧ ¬ p ∣ Module.finrank F E ∧
      index E (E ⊗[F] A) = index L (L ⊗[F] A) :=
  have := hL.isAlgebraic
  let ⟨E, hfin, hind⟩ := exists_intermediateField_finiteDimensional_index_eq (F := F) (L := L)
    (A := A)
  ⟨E, hfin, hL.not_dvd_finrank E, hind⟩

/-- **Schur index over a $p$-special closure**: for any finite-dimensional central simple
$F$-algebra $A$, prime $p$, and $p$-special closure $L / F$,
$\mathrm{ind}(L \otimes_F A) = p^{v_p(\mathrm{ind}(A))}$. -/
theorem index_baseChange_of_isPSpecialClosure {p : ℕ} [Fact p.Prime] {F L : Type*} [Field F]
    [Field L] [Algebra F L] (hL : Field.IsPSpecialClosure p F L) (A : Type*) [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] :
    index L (L ⊗[F] A) = p ^ padicValNat p (index F A) := by
  obtain ⟨E, hfin, hnotdvd, hind⟩ := exists_intermediateField_isPSpecialClosure_index_eq hL A
  obtain ⟨m, hm⟩ := hL.isPClosed.exists_index_eq_pow (L ⊗[F] A)
  have hval : padicValNat p (index E (E ⊗[F] A)) = padicValNat p (index F A) :=
    padicValNat_index_baseChange_of_not_dvd E hnotdvd
  rw [hind, hm, Nat.padicValNat_def, Nat.multiplicity_prime_pow] at hval
  rw [hm, hval]

end Algebra

namespace BrauerGroup

/-- **Brauer-class Schur index over a $p$-special closure**: for any Brauer class
$x \in \mathrm{Br}(F)$, prime $p$, and $p$-special closure $L / F$,
$\mathrm{ind}(x_L) = p^{v_p(\mathrm{ind}(x))}$. -/
theorem index_baseChange_of_isPSpecialClosure {p : ℕ} [Fact p.Prime] {F L : Type u} [Field F]
    [Field L] [Algebra F L] (hL : Field.IsPSpecialClosure p F L) (x : BrauerGroup.{u, u} F) :
    PaperLib.BrauerGroup.index (baseChange F L x) =
      p ^ padicValNat p (PaperLib.BrauerGroup.index x) := by
  induction x using BrauerGroup.inductionOn with
  | h A =>
    rw [baseChange_mk, PaperLib.BrauerGroup.index_mk, PaperLib.BrauerGroup.index_mk]
    exact Algebra.index_baseChange_of_isPSpecialClosure hL A

end BrauerGroup

end TauCeti

end SchurIndexPSpecialClosure
