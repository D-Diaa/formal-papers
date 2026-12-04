module

public import PaperLib.RingTheory.LocalRing.Semilocal.Basic
public import PaperLib.RingTheory.Artinian.Semiartinian.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.ENat.Lattice
public import TauCeti.Algebra.Module.Submodule.Superfluous

import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Coindependent Submodule Families, Hollow Dimension, and Semilocal Finiteness

Dual theory to Goldie uniform dimension in the submodule lattice: coindependent families,
hollow dimension (`PaperLib.Module.hollowDim`), and finite hollow dimension
(`PaperLib.Module.HasFiniteHollowDim`), ending with finiteness for Artinian modules and finitely
generated modules over semilocal rings.

## Main definitions

- `PaperLib.Module.IsCoindependent`: coindependence of a family of submodules.
- `PaperLib.Submodule.quotientInfToPi`, `PaperLib.Submodule.quotientInfEquivPi`: canonical module
  Chinese Remainder homomorphism and equivalence on `(M ⧸ ⨅ i, U i) →ₗ[R] (∀ i, M ⧸ U i)`.
- `PaperLib.Module.HasCoindependentSubmodulesOfCard`, `PaperLib.Module.hollowDim`: cardinality
  predicate for coindependent proper submodules and Fleury's hollow (dual Goldie) dimension in `ℕ∞`.
- `PaperLib.Module.HasFiniteHollowDim`: absence of an infinite coindependent sequence of proper
  submodules.

## Main results

- **Coindependence & module CRT**: `PaperLib.Module.isCoindependent_iff_forall_ne`,
  `PaperLib.Module.isCoindependent_nat_iff`, `PaperLib.Submodule.injective_quotientInfToPi`,
  `PaperLib.Submodule.bijective_quotientInfToPi_iff_isCoindependent`.
- **Order properties & permanence**: `PaperLib.Module.hollowDim_le_iff`,
  `PaperLib.Module.hollowDim_eq_zero_iff`, `PaperLib.Module.one_le_hollowDim_iff_nontrivial`,
  `PaperLib.Module.HasFiniteHollowDim.of_hollowDim_lt_top`,
  `PaperLib.Module.hollowDim_eq_top_of_not_hasFiniteHollowDim`,
  `PaperLib.Module.hollowDim_le_of_surjective`, `PaperLib.LinearEquiv.hollowDim_eq`,
  `PaperLib.Module.IsHollow.hollowDim_eq_one`, `PaperLib.Module.hollowDim_eq_one_iff`,
  `PaperLib.Module.IsSimpleModule.hollowDim_eq_one`.
- **Subadditivity, products & superfluous quotients**:
  `PaperLib.Module.hollowDim_le_add_of_submodule`,
  `PaperLib.Module.HasFiniteHollowDim.of_submodule_of_quotient`,
  `PaperLib.Module.hollowDim_prod_le`, `PaperLib.Module.hollowDim_pi_le_sum`,
  `PaperLib.Module.hollowDim_pi_le`, `PaperLib.Module.HasFiniteHollowDim.pi`,
  `PaperLib.Module.hollowDim_eq_quotient_of_isSuperfluous`,
  `PaperLib.Module.hasFiniteHollowDim_quotient_iff_of_isSuperfluous`.
- **Artinian & semilocal finiteness**: `PaperLib.Module.hasFiniteHollowDim_of_isArtinian`,
  `PaperLib.IsSemisimpleModule.hollowDim_lt_top_of_finite`,
  `PaperLib.IsSemisimpleRing.hollowDim_lt_top_self`,
  `PaperLib.IsSemilocalRing.hollowDim_lt_top_of_finite`,
  `PaperLib.IsSemilocalRing.hasFiniteHollowDim_of_finite`,
  `PaperLib.IsSemilocalRing.hollowDim_lt_top_self`,
  `PaperLib.IsSemilocalRing.hollowDim_lt_top_self_mulOpposite`.
- **Examples**: `PaperLib.Module.hollowDim_rat`, `PaperLib.Module.hollowDim_rat_prod`,
  `PaperLib.Int.not_hasFiniteHollowDim`, `PaperLib.Int.hollowDim_eq_top`.

## References

- P. Fleury, *A Note on Dualizing Goldie Dimension*, Canad. Math. Bull. 17 (1974), 511–517,
  DOI `10.4153/cmb-1974-090-0`.
- F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics 13, Springer, 1992, DOI `10.1007/978-1-4612-4418-9`.
- T.-Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  DOI `10.1007/978-1-4612-0525-8`.
- T.-Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, DOI `10.1007/978-1-4419-8616-0`.
-/

public section

universe u v w

namespace PaperLib

/-! ### Section 1: Coindependent families and the module Chinese Remainder Theorem -/

section Coindependent

variable {R : Type u} {M : Type v} {ι : Type*}
  [Semiring R] [AddCommMonoid M] [Module R M]

/-- A family `U : ι → Submodule R M` is **coindependent** if for every finite subset `s` and
every `i ∈ s`, `U i ⊔ (⨅ j ∈ s, ⨅ (_ : j ≠ i), U j) = ⊤`. -/
@[expose]
def Module.IsCoindependent (U : ι → Submodule R M) : Prop :=
  ∀ s : Finset ι, ∀ i ∈ s, U i ⊔ (⨅ j ∈ s, ⨅ (_ : j ≠ i), U j) = ⊤

/-- Definitional equality for `PaperLib.Module.IsCoindependent`. -/
theorem Module.isCoindependent_def (U : ι → Submodule R M) :
    Module.IsCoindependent U =
      (∀ s : Finset ι, ∀ i ∈ s, U i ⊔ (⨅ j ∈ s, ⨅ (_ : j ≠ i), U j) = ⊤) := by rfl

/-- Characterization of `PaperLib.Module.IsCoindependent`. -/
theorem Module.isCoindependent_iff {U : ι → Submodule R M} :
    Module.IsCoindependent U ↔
      ∀ s : Finset ι, ∀ i ∈ s, U i ⊔ (⨅ j ∈ s, ⨅ (_ : j ≠ i), U j) = ⊤ := by rfl

/-- For a coindependent family `U`, `U i` and `⨅ j ∈ s, ⨅ (_ : j ≠ i), U j` join to `⊤`. -/
theorem Module.IsCoindependent.sup_biInf_eq_top {U : ι → Submodule R M}
    (hU : Module.IsCoindependent U) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    U i ⊔ (⨅ j ∈ s, ⨅ (_ : j ≠ i), U j) = ⊤ := hU s i hi

/-- For a coindependent family `U` and `i ∉ s`, `U i ⊔ (⨅ j ∈ s, U j) = ⊤`. -/
theorem Module.IsCoindependent.sup_biInf_eq_top_of_notMem {U : ι → Submodule R M}
    (hU : Module.IsCoindependent U) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    U i ⊔ (⨅ j ∈ s, U j) = ⊤ := by
  classical
  have h := hU (insert i s) i (Finset.mem_insert_self i s)
  have hinf : (⨅ j ∈ insert i s, ⨅ (_ : j ≠ i), U j) ≤ ⨅ j ∈ s, U j :=
    le_iInf₂ fun j hj ↦ iInf_le_of_le j <| iInf_le_of_le (Finset.mem_insert_of_mem hj) <|
      iInf_le _ fun heq : j = i ↦ hi (heq ▸ hj)
  exact top_unique (h ▸ sup_le_sup_left hinf _)

/-- Precomposing a coindependent family with an injective map preserves coindependence. -/
theorem Module.IsCoindependent.comp_injective {κ : Type*} {U : ι → Submodule R M}
    (hU : Module.IsCoindependent U) {f : κ → ι} (hf : Function.Injective f) :
    Module.IsCoindependent (U ∘ f) := by
  classical
  intro s k hk
  have htop := hU (s.image f) (f k) (Finset.mem_image_of_mem f hk)
  have hinf : (⨅ j ∈ s.image f, ⨅ (_ : j ≠ f k), U j) ≤
      ⨅ l ∈ s, ⨅ (_ : l ≠ k), U (f l) :=
    le_iInf₂ fun l hl ↦ le_iInf fun hlk ↦
      iInf_le_of_le (f l) <| iInf_le_of_le (Finset.mem_image_of_mem f hl) <| iInf_le _ (hf.ne hlk)
  exact top_unique (htop ▸ sup_le_sup_left hinf _)

/-- Precomposing a coindependent family with an equivalence preserves coindependence. -/
theorem Module.IsCoindependent.comp_equiv {κ : Type*} {U : ι → Submodule R M}
    (hU : Module.IsCoindependent U) (e : κ ≃ ι) : Module.IsCoindependent (U ∘ e) :=
  hU.comp_injective e.injective

/-- Coindependence is invariant under reindexing by an equivalence. -/
theorem Module.isCoindependent_comp_equiv_iff {κ : Type*} {U : ι → Submodule R M}
    (e : κ ≃ ι) : Module.IsCoindependent (U ∘ e) ↔ Module.IsCoindependent U :=
  ⟨fun h ↦ by convert h.comp_equiv e.symm; ext i; simp, fun h ↦ h.comp_equiv e⟩

/-- Over a finite index type, coindependence is equivalent to `U i ⊔ (⨅ j ≠ i, U j) = ⊤` for all
`i`. -/
theorem Module.isCoindependent_iff_forall_ne [Finite ι] {U : ι → Submodule R M} :
    Module.IsCoindependent U ↔ ∀ i : ι, U i ⊔ (⨅ j ≠ i, U j) = ⊤ := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun hU i ↦ top_unique ?_, fun h s i _ ↦ top_unique ?_⟩
  · rw [← hU Finset.univ i (Finset.mem_univ i)]
    exact sup_le_sup_left
      (le_iInf₂ fun j hj ↦ iInf_le_of_le j <| iInf_le_of_le (Finset.mem_univ j) <| iInf_le _ hj) _
  · rw [← h i]; refine sup_le_sup_left ?_ _
    exact le_iInf₂ fun j _ ↦ le_iInf fun hj ↦ iInf₂_le j hj

private lemma orderIso_isCoindependent_iff {N : Type w} [AddCommMonoid N] [Module R N]
    (o : Submodule R M ≃o Submodule R N) {U : ι → Submodule R M} :
    Module.IsCoindependent (o ∘ U) ↔ Module.IsCoindependent U := by
  simp only [Module.isCoindependent_iff]
  have hmap (s : Finset ι) (i : ι) :
      o (⨅ j ∈ s, ⨅ (_ : j ≠ i), U j) = ⨅ j ∈ s, ⨅ (_ : j ≠ i), o (U j) := by simp [map_iInf]
  refine ⟨fun h s i hi ↦ o.injective ?_, fun h s i hi ↦ ?_⟩
  · rw [map_sup, hmap, map_top]; exact h s i hi
  · dsimp only [Function.comp_apply]; rw [← hmap, ← map_sup, h s i hi, map_top]

end Coindependent

section ChineseRemainder

variable {R : Type u} {M : Type v} {ι : Type*}
  [Ring R] [AddCommGroup M] [Module R M]

/-- Modular-lattice prefix characterization: a sequence `U : ℕ → Submodule R M` is coindependent
if and only if `U n ⊔ (⨅ k < n, U k) = ⊤` for all `n : ℕ`. -/
theorem Module.isCoindependent_nat_iff {U : ℕ → Submodule R M} :
    Module.IsCoindependent U ↔ ∀ n : ℕ, U n ⊔ (⨅ k < n, U k) = ⊤ := by
  refine ⟨fun hU n ↦ top_unique ?_, fun h ↦ ?_⟩
  · have htop := hU (Finset.range (n + 1)) n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hinf : (⨅ j ∈ Finset.range (n + 1), ⨅ (_ : j ≠ n), U j) ≤ ⨅ k < n, U k :=
      le_iInf₂ fun k hk ↦ iInf_le_of_le k <|
        iInf_le_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)) <| iInf_le _ hk.ne
    exact htop ▸ sup_le_sup_left hinf _
  · have hrange : ∀ m : ℕ, ∀ i < m, U i ⊔ (⨅ j < m, ⨅ (_ : j ≠ i), U j) = ⊤ := by
      intro m; induction m with
      | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
      | succ m ih =>
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
        · let K : Submodule R M := ⨅ j < m, ⨅ (_ : j ≠ i), U j
          have hinf1 : (⨅ j < m + 1, ⨅ (_ : j ≠ i), U j) = K ⊓ U m := by
            refine le_antisymm (le_inf (le_iInf₂ fun j hjm ↦ le_iInf fun hji ↦
              iInf_le_of_le j <| iInf_le_of_le (Nat.lt_succ_of_lt hjm) <| iInf_le _ hji)
              (iInf_le_of_le m <| iInf_le_of_le (Nat.lt_succ_self m) <| iInf_le _ him.ne'))
              (le_iInf₂ fun j hj ↦ le_iInf fun hji ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
                (fun hjm ↦ inf_le_left.trans (iInf_le_of_le j <|
                  iInf_le_of_le hjm <| iInf_le _ hji))
                (fun heq ↦ heq ▸ inf_le_right))
          have hltm : (⨅ k < m, U k) = K ⊓ U i := by
            refine le_antisymm (le_inf (le_iInf₂ fun j hjm ↦ le_iInf fun _ ↦ iInf₂_le j hjm)
              (iInf₂_le i him)) (le_iInf₂ fun k hkm ↦ (eq_or_ne k i).elim
                (fun heq ↦ heq ▸ inf_le_right)
                (fun hki ↦ inf_le_left.trans (iInf_le_of_le k <|
                  iInf_le_of_le hkm <| iInf_le _ hki)))
          have hmtop : (K ⊓ U i) ⊔ U m = ⊤ := by rw [sup_comm, ← hltm]; exact h m
          have hKle : K ≤ U i ⊔ (K ⊓ U m) := by
            rw [← inf_eq_left, ← inf_sup_assoc_of_le (U i) (inf_le_left : K ⊓ U m ≤ K),
              sup_comm (K ⊓ U i), inf_sup_assoc_of_le (U m) (inf_le_left : K ⊓ U i ≤ K),
              sup_comm, hmtop, inf_top_eq]
          rw [hinf1]; exact top_unique (ih i him ▸ sup_le le_sup_left hKle)
        · have hinf : (⨅ j < i + 1, ⨅ (_ : j ≠ i), U j) = ⨅ k < i, U k := by
            refine le_antisymm (le_iInf₂ fun k hk ↦ iInf_le_of_le k <|
              iInf_le_of_le (Nat.lt_succ_of_lt hk) <| iInf_le _ hk.ne)
              (le_iInf₂ fun k hk ↦ le_iInf fun hki ↦
                iInf₂_le k ((Nat.lt_succ_iff_lt_or_eq.mp hk).resolve_right hki))
          rw [hinf]; exact h i
    rw [Module.isCoindependent_iff]; intro s i hi
    let m := s.sup id + 1
    refine top_unique ?_
    rw [← hrange m i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
    exact sup_le_sup_left (le_iInf₂ fun j hj ↦ le_iInf fun hji ↦ iInf_le_of_le j <|
      iInf_le_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)) <| iInf_le _ hji) _

/-- Canonical `R`-linear map `(M ⧸ ⨅ i, U i) →ₗ[R] (∀ i, M ⧸ U i)` induced by the coordinate
quotient projections. -/
@[expose]
def Submodule.quotientInfToPi (U : ι → Submodule R M) :
    (M ⧸ ⨅ i, U i) →ₗ[R] (∀ i, M ⧸ U i) :=
  (⨅ i, U i).liftQ (LinearMap.pi fun i ↦ (U i).mkQ)
    (by rw [LinearMap.ker_pi]; exact le_iInf fun i ↦ (iInf_le U i).trans (U i).ker_mkQ.ge)

/-- Definitional formula for `PaperLib.Submodule.quotientInfToPi`. -/
theorem Submodule.quotientInfToPi_def (U : ι → Submodule R M) :
    Submodule.quotientInfToPi U = (⨅ i, U i).liftQ (LinearMap.pi fun i ↦ (U i).mkQ) (by
      rw [LinearMap.ker_pi]; exact le_iInf fun i ↦ (iInf_le U i).trans (U i).ker_mkQ.ge) := by
  rfl

/-- Image of a coset under `PaperLib.Submodule.quotientInfToPi`. -/
theorem Submodule.quotientInfToPi_mk (U : ι → Submodule R M) (x : M) :
    Submodule.quotientInfToPi U (_root_.Submodule.Quotient.mk x) =
      fun _ ↦ _root_.Submodule.Quotient.mk x := by rfl

/-- Coordinatewise action of `PaperLib.Submodule.quotientInfToPi` on a coset. -/
@[simp, grind =]
theorem Submodule.quotientInfToPi_apply (U : ι → Submodule R M) (x : M) (i : ι) :
    Submodule.quotientInfToPi U (_root_.Submodule.Quotient.mk x) i =
      _root_.Submodule.Quotient.mk x := by rfl

/-- `PaperLib.Submodule.quotientInfToPi U` is always injective. -/
theorem Submodule.injective_quotientInfToPi (U : ι → Submodule R M) :
    Function.Injective (Submodule.quotientInfToPi U) := by
  rw [Submodule.quotientInfToPi_def, ← LinearMap.ker_eq_bot]
  exact _root_.Submodule.ker_liftQ_eq_bot' _ _
    (by rw [LinearMap.ker_pi]; simp [_root_.Submodule.ker_mkQ])

/-- **Module Chinese Remainder Theorem**: for finite `ι`,
`PaperLib.Submodule.quotientInfToPi U` is bijective if and only if `U` is coindependent. -/
theorem Submodule.bijective_quotientInfToPi_iff_isCoindependent [Finite ι]
    (U : ι → Submodule R M) :
    Function.Bijective (Submodule.quotientInfToPi U) ↔ Module.IsCoindependent U := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun hbij ↦ ?_, fun hU ↦ ⟨Submodule.injective_quotientInfToPi U, fun g ↦ ?_⟩⟩
  · intro s i _
    refine top_unique fun x _ ↦ ?_
    obtain ⟨q, hq⟩ := hbij.2 (Function.update 0 i (_root_.Submodule.Quotient.mk x))
    obtain ⟨y, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ q
    have hyi : x - y ∈ U i := by
      have hqi := congrFun hq i
      rw [Submodule.quotientInfToPi_apply, Function.update_self] at hqi
      exact (_root_.Submodule.Quotient.eq (U i)).mp hqi.symm
    have hyj : y ∈ ⨅ j ∈ s, ⨅ (_ : j ≠ i), U j := by
      simp only [_root_.Submodule.mem_iInf]
      intro j _ hji
      have hqj := congrFun hq j
      rw [Submodule.quotientInfToPi_apply, Function.update_of_ne hji, Pi.zero_apply] at hqj
      exact (_root_.Submodule.Quotient.mk_eq_zero (U j)).mp hqj
    rw [show x = (x - y) + y by abel]
    exact _root_.Submodule.add_mem_sup hyi hyj
  · choose x hx using fun i ↦ _root_.Submodule.Quotient.mk_surjective (U i) (g i)
    have hsplit : ∀ i : ι, ∃ u ∈ U i, ∃ e ∈ ⨅ j ≠ i, U j, u + e = x i := fun i ↦
      _root_.Submodule.mem_sup.mp
        ((Module.isCoindependent_iff_forall_ne.mp hU) i ▸ _root_.Submodule.mem_top)
    choose u hu e he hue using hsplit
    refine ⟨_root_.Submodule.Quotient.mk (∑ i : ι, e i), funext fun k ↦ ?_⟩
    rw [Submodule.quotientInfToPi_apply]
    change (U k).mkQ (∑ i : ι, e i) = g k
    rw [map_sum, Finset.sum_eq_single k]
    · have hek : (U k).mkQ (e k) = (U k).mkQ (x k) := by
        rw [_root_.Submodule.mkQ_apply, _root_.Submodule.mkQ_apply, _root_.Submodule.Quotient.eq,
          show e k - x k = -u k by rw [← hue k]; abel]
        exact (U k).neg_mem (hu k)
      rw [hek, _root_.Submodule.mkQ_apply, hx k]
    · intro i _ hik
      rw [_root_.Submodule.mkQ_apply, _root_.Submodule.Quotient.mk_eq_zero]
      have hei := he i; simp only [_root_.Submodule.mem_iInf] at hei; exact hei k hik.symm
    · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Canonical `R`-linear equivalence `(M ⧸ ⨅ i, U i) ≃ₗ[R] (∀ i, M ⧸ U i)` associated to a finite
coindependent family `U`. -/
@[expose]
noncomputable def Submodule.quotientInfEquivPi [Finite ι] (U : ι → Submodule R M)
    (hU : Module.IsCoindependent U) :
    (M ⧸ ⨅ i, U i) ≃ₗ[R] (∀ i, M ⧸ U i) :=
  _root_.LinearEquiv.ofBijective (Submodule.quotientInfToPi U)
    ((Submodule.bijective_quotientInfToPi_iff_isCoindependent U).mpr hU)

/-- Definitional formula for the underlying linear map of
`PaperLib.Submodule.quotientInfEquivPi`. -/
theorem Submodule.quotientInfEquivPi_def [Finite ι] (U : ι → Submodule R M)
    (hU : Module.IsCoindependent U) :
    (Submodule.quotientInfEquivPi U hU : (M ⧸ ⨅ i, U i) →ₗ[R] (∀ i, M ⧸ U i)) =
      Submodule.quotientInfToPi U := by rfl

/-- Image of a coset under `PaperLib.Submodule.quotientInfEquivPi`. -/
theorem Submodule.quotientInfEquivPi_mk [Finite ι] (U : ι → Submodule R M)
    (hU : Module.IsCoindependent U) (x : M) :
    Submodule.quotientInfEquivPi U hU (_root_.Submodule.Quotient.mk x) =
      fun _ ↦ _root_.Submodule.Quotient.mk x := by rfl

/-- Coordinatewise action of `PaperLib.Submodule.quotientInfEquivPi` on a coset. -/
@[simp, grind =]
theorem Submodule.quotientInfEquivPi_apply [Finite ι] (U : ι → Submodule R M)
    (hU : Module.IsCoindependent U) (x : M) (i : ι) :
    Submodule.quotientInfEquivPi U hU (_root_.Submodule.Quotient.mk x) i =
      _root_.Submodule.Quotient.mk x := by rfl

end ChineseRemainder

/-! ### Section 2: Hollow dimension and finite hollow dimension -/

section HollowDim

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- A left `R`-module `M` admits a coindependent family of `n` proper submodules if there exists
`U : Fin n → Submodule R M` with `∀ i, U i ≠ ⊤` and `PaperLib.Module.IsCoindependent U`. -/
@[expose]
def Module.HasCoindependentSubmodulesOfCard (n : ℕ) : Prop :=
  ∃ U : Fin n → Submodule R M, (∀ i, U i ≠ ⊤) ∧ Module.IsCoindependent U

variable (R M) in
/-- Definitional equality for `PaperLib.Module.HasCoindependentSubmodulesOfCard`. -/
theorem Module.hasCoindependentSubmodulesOfCard_def (n : ℕ) :
    Module.HasCoindependentSubmodulesOfCard R M n =
      (∃ U : Fin n → Submodule R M, (∀ i, U i ≠ ⊤) ∧ Module.IsCoindependent U) := by rfl

/-- Characterization of `PaperLib.Module.HasCoindependentSubmodulesOfCard`. -/
theorem Module.hasCoindependentSubmodulesOfCard_iff {n : ℕ} :
    Module.HasCoindependentSubmodulesOfCard R M n ↔
      ∃ U : Fin n → Submodule R M, (∀ i, U i ≠ ⊤) ∧ Module.IsCoindependent U := by rfl

variable (R M) in
/-- Every `R`-module admits a coindependent family of `0` proper submodules. -/
@[simp]
theorem Module.HasCoindependentSubmodulesOfCard.zero :
    Module.HasCoindependentSubmodulesOfCard R M 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩

/-- Downward closure of `PaperLib.Module.HasCoindependentSubmodulesOfCard` in cardinality. -/
theorem Module.HasCoindependentSubmodulesOfCard.anti {m n : ℕ} (hmn : m ≤ n)
    (h : Module.HasCoindependentSubmodulesOfCard R M n) :
    Module.HasCoindependentSubmodulesOfCard R M m := by
  rcases h with ⟨U, hne, hco⟩
  exact ⟨U ∘ Fin.castLE hmn, fun i ↦ hne (Fin.castLE hmn i),
    hco.comp_injective (Fin.castLE_injective hmn)⟩

/-- `PaperLib.Module.HasCoindependentSubmodulesOfCard R M 1` holds if and only if `M` is
nontrivial. -/
@[simp, grind =]
theorem Module.hasCoindependentSubmodulesOfCard_one_iff :
    Module.HasCoindependentSubmodulesOfCard R M 1 ↔ Nontrivial M := by
  rw [Module.hasCoindependentSubmodulesOfCard_iff]
  refine ⟨fun ⟨U, hne, _⟩ ↦ ?_, fun _ ↦ ⟨fun _ ↦ ⊥, fun _ ↦ bot_ne_top, fun s i _ ↦ ?_⟩⟩
  · by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    exact hne 0 (Subsingleton.elim _ _)
  · have htop : (⨅ j ∈ s, ⨅ (_ : j ≠ i), (⊥ : Submodule R M)) = ⊤ :=
      top_unique (le_iInf₂ fun j _ ↦ le_iInf fun hji ↦ absurd (Subsingleton.elim j i) hji)
    rw [htop, sup_top_eq]

/-- `PaperLib.Module.HasCoindependentSubmodulesOfCard R M 2` holds if and only if `M` admits two
proper submodules joining to `⊤`. -/
theorem Module.hasCoindependentSubmodulesOfCard_two_iff :
    Module.HasCoindependentSubmodulesOfCard R M 2 ↔
      ∃ A B : Submodule R M, A ≠ ⊤ ∧ B ≠ ⊤ ∧ A ⊔ B = ⊤ := by
  rw [Module.hasCoindependentSubmodulesOfCard_iff]
  refine ⟨fun ⟨U, hne, hco⟩ ↦ ⟨U 0, U 1, hne 0, hne 1, ?_⟩, fun ⟨A, B, hA, hB, hAB⟩ ↦ ?_⟩
  · have hinf : (⨅ j ≠ (0 : Fin 2), U j) = U 1 :=
      le_antisymm (iInf₂_le 1 (by decide)) (le_iInf₂ fun j _ ↦ by fin_cases j <;> simp_all)
    simpa [hinf] using (Module.isCoindependent_iff_forall_ne.mp hco) 0
  · let U : Fin 2 → Submodule R M := ![A, B]
    refine ⟨U, fun i ↦ by fin_cases i <;> assumption, Module.isCoindependent_iff_forall_ne.mpr ?_⟩
    intro i; fin_cases i
    · exact top_unique (hAB ▸ sup_le le_sup_left
        (le_sup_of_le_right <| le_iInf₂ fun j _ ↦ by fin_cases j <;> simp_all [U]))
    · exact top_unique (hAB ▸ sup_le
        (le_sup_of_le_right <| le_iInf₂ fun j _ ↦ by fin_cases j <;> simp_all [U]) le_sup_left)

variable (R M) in
/-- The **hollow dimension** (or **dual Goldie dimension**) `PaperLib.Module.hollowDim R M` in `ℕ∞`
of a left `R`-module `M`, defined as the supremum of all `n : ℕ` for which `M` admits a
coindependent family of `n` proper submodules. -/
@[expose]
noncomputable def Module.hollowDim : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | Module.HasCoindependentSubmodulesOfCard R M n})

variable (R M) in
/-- Definitional equality for `PaperLib.Module.hollowDim`. -/
theorem Module.hollowDim_def : Module.hollowDim R M =
    sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | Module.HasCoindependentSubmodulesOfCard R M n}) := by
  rfl

/-- Upper-bound characterization for `PaperLib.Module.hollowDim`. -/
theorem Module.hollowDim_le_iff (k : ℕ∞) :
    Module.hollowDim R M ≤ k ↔
      ∀ n : ℕ, Module.HasCoindependentSubmodulesOfCard R M n → (n : ℕ∞) ≤ k := by
  rw [Module.hollowDim_def, sSup_le_iff]
  exact ⟨fun h n hn ↦ h (n : ℕ∞) ⟨n, hn, rfl⟩, by rintro h _ ⟨n, hn, rfl⟩; exact h n hn⟩

/-- Any coindependent family of `n` proper submodules bounds `PaperLib.Module.hollowDim` below by
`n`. -/
theorem Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard {n : ℕ}
    (h : Module.HasCoindependentSubmodulesOfCard R M n) : (n : ℕ∞) ≤ Module.hollowDim R M := by
  rw [Module.hollowDim_def]; exact le_sSup ⟨n, h, rfl⟩

variable (R M) in
/-- `PaperLib.Module.hollowDim R M = 0` if and only if `M` is a subsingleton. -/
theorem Module.hollowDim_eq_zero_iff : Module.hollowDim R M = 0 ↔ Subsingleton M := by
  rw [← nonpos_iff_eq_zero, Module.hollowDim_le_iff, ← not_nontrivial_iff_subsingleton,
    ← Module.hasCoindependentSubmodulesOfCard_one_iff (R := R) (M := M)]
  exact ⟨fun h h1 ↦ absurd (h 1 h1) (by decide), fun hnot1 n hn ↦
    (Nat.eq_zero_or_pos n).elim (fun h0 ↦ by simp [h0]) fun hp ↦ (hnot1 (hn.anti hp)).elim⟩

variable (R M) in
/-- Every subsingleton module has hollow dimension `0`. -/
@[simp]
theorem Module.hollowDim_of_subsingleton [Subsingleton M] : Module.hollowDim R M = 0 :=
  (Module.hollowDim_eq_zero_iff R M).mpr inferInstance

variable (R M) in
/-- `1 ≤ PaperLib.Module.hollowDim R M` if and only if `M` is nontrivial. -/
theorem Module.one_le_hollowDim_iff_nontrivial : 1 ≤ Module.hollowDim R M ↔ Nontrivial M := by
  rw [← Module.hasCoindependentSubmodulesOfCard_one_iff (R := R) (M := M)]
  refine ⟨fun h ↦ by_contra fun hnot1 ↦ ?_, fun h1 ↦ by
    simpa using Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard h1⟩
  have h0 : Module.hollowDim R M = 0 := by
    rwa [Module.hollowDim_eq_zero_iff, ← not_nontrivial_iff_subsingleton,
      ← Module.hasCoindependentSubmodulesOfCard_one_iff (R := R) (M := M)]
  rw [h0] at h; exact absurd h (by decide)

variable (R M) in
/-- A left `R`-module `M` has **finite hollow dimension** (`PaperLib.Module.HasFiniteHollowDim`)
if it admits no infinite `ℕ`-indexed coindependent sequence of proper submodules. -/
class Module.HasFiniteHollowDim : Prop where
  /-- Absence of an infinite coindependent sequence of proper submodules. -/
  not_exists_nat_coindep :
    ¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊤) ∧ Module.IsCoindependent f

variable (R M) in
/-- Definitional equality for `PaperLib.Module.HasFiniteHollowDim`. -/
theorem Module.hasFiniteHollowDim_def : Module.HasFiniteHollowDim R M =
    (¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊤) ∧ Module.IsCoindependent f) :=
  propext ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.Module.HasFiniteHollowDim` via absence of infinite coindependent
sequences. -/
theorem Module.hasFiniteHollowDim_iff : Module.HasFiniteHollowDim R M ↔
    ¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊤) ∧ Module.IsCoindependent f :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- If `PaperLib.Module.hollowDim R M < ⊤`, then `M` has finite hollow dimension. -/
theorem Module.HasFiniteHollowDim.of_hollowDim_lt_top
    (h : Module.hollowDim R M < ⊤) : Module.HasFiniteHollowDim R M := by
  rw [Module.hasFiniteHollowDim_iff]; rintro ⟨f, hf_ne, hf_co⟩
  rcases ENat.ne_top_iff_exists.mp h.ne with ⟨k, hk⟩
  have hle := Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard (R := R) (M := M)
    ⟨fun i : Fin (k + 1) ↦ f i.1, fun i ↦ hf_ne i.1, hf_co.comp_injective Fin.val_injective⟩
  rw [← hk, Nat.cast_le] at hle; omega

/-- If `M` does not have finite hollow dimension, then `PaperLib.Module.hollowDim R M = ⊤`. -/
theorem Module.hollowDim_eq_top_of_not_hasFiniteHollowDim
    (h : ¬ Module.HasFiniteHollowDim R M) : Module.hollowDim R M = ⊤ :=
  by_contra fun hne ↦
    h (Module.HasFiniteHollowDim.of_hollowDim_lt_top (lt_top_iff_ne_top.mpr hne))

end HollowDim

/-- Prefix characterization of `PaperLib.Module.HasFiniteHollowDim` in terms of
`f n ⊔ (⨅ k < n, f k) = ⊤` for modules over a ring. -/
theorem Module.hasFiniteHollowDim_iff_not_exists_sup_biInf_lt_eq_top {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] :
    Module.HasFiniteHollowDim R M ↔
      ¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊤) ∧ ∀ n, f n ⊔ (⨅ k < n, f k) = ⊤ := by
  rw [Module.hasFiniteHollowDim_iff]; simp_rw [Module.isCoindependent_nat_iff]

/-! ### Section 3: Surjections, hollow and simple modules, subadditivity, and products -/

section SurjectionAndEquiv

variable {R : Type u} {M : Type v} {N : Type w} [Semiring R]

section AddCommGroupSurjective

variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private lemma comap_ne_top_and_isCoindependent {ι : Type*} {f : M →ₗ[R] N}
    (hf : Function.Surjective f) {V : ι → Submodule R N} (hne : ∀ i, V i ≠ ⊤)
    (hco : Module.IsCoindependent V) :
    (∀ i, (V i).comap f ≠ ⊤) ∧ Module.IsCoindependent (fun i ↦ (V i).comap f) := by
  refine ⟨fun i htop ↦ hne i ?_, fun s i hi ↦ top_unique fun x _ ↦ ?_⟩
  · rw [← _root_.Submodule.map_comap_eq_of_surjective hf (V i), htop, _root_.Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  · rcases _root_.Submodule.mem_sup.mp (hco s i hi ▸ _root_.Submodule.mem_top :
        f x ∈ V i ⊔ (⨅ j ∈ s, ⨅ (_ : j ≠ i), V j)) with ⟨a, ha, b, hb, hab⟩
    obtain ⟨m₂, hm₂⟩ := hf b
    have hm₁ : x - m₂ ∈ (V i).comap f := by
      rw [_root_.Submodule.mem_comap, map_sub, hm₂, ← hab, add_sub_cancel_right]; exact ha
    have hm₂' : m₂ ∈ ⨅ j ∈ s, ⨅ (_ : j ≠ i), (V j).comap f := by
      simp only [_root_.Submodule.mem_iInf] at hb ⊢
      intro j hj hji; rw [_root_.Submodule.mem_comap, hm₂]; exact hb j hj hji
    rw [show x = (x - m₂) + m₂ by abel]; exact _root_.Submodule.add_mem_sup hm₁ hm₂'

/-- Surjective `R`-linear maps decrease hollow dimension: `hollowDim R N ≤ hollowDim R M`. -/
theorem Module.hollowDim_le_of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Module.hollowDim R N ≤ Module.hollowDim R M :=
  (Module.hollowDim_le_iff _).mpr fun _ ⟨V, hne, hco⟩ ↦
    have ⟨hne', hco'⟩ := comap_ne_top_and_isCoindependent hf hne hco
    Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard ⟨fun i ↦ (V i).comap f, hne', hco'⟩

/-- Finite hollow dimension descends along surjective `R`-linear maps. -/
theorem Module.HasFiniteHollowDim.of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (hM : Module.HasFiniteHollowDim R M) : Module.HasFiniteHollowDim R N := by
  rw [Module.hasFiniteHollowDim_iff] at hM ⊢; rintro ⟨V, hne, hco⟩
  exact hM ⟨_, comap_ne_top_and_isCoindependent hf hne hco⟩

end AddCommGroupSurjective

section AddCommMonoidEquivAndHollow

variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

private lemma orderIso_ne_top_and_isCoindependent {ι : Type*}
    (o : Submodule R M ≃o Submodule R N) {U : ι → Submodule R M}
    (hne : ∀ i, U i ≠ ⊤) (hco : Module.IsCoindependent U) :
    (∀ i, (o ∘ U) i ≠ ⊤) ∧ Module.IsCoindependent (o ∘ U) :=
  ⟨fun i ↦ by dsimp only [Function.comp_apply]; rw [← o.map_top]; exact o.injective.ne (hne i),
    (orderIso_isCoindependent_iff o).mpr hco⟩

private lemma orderIso_hasCoindependentSubmodulesOfCard_iff
    (o : Submodule R M ≃o Submodule R N) (n : ℕ) :
    Module.HasCoindependentSubmodulesOfCard R M n ↔
      Module.HasCoindependentSubmodulesOfCard R N n :=
  ⟨fun ⟨U, hne, hco⟩ ↦ ⟨o ∘ U, orderIso_ne_top_and_isCoindependent o hne hco⟩,
    fun ⟨V, hne, hco⟩ ↦ ⟨o.symm ∘ V, orderIso_ne_top_and_isCoindependent o.symm hne hco⟩⟩

/-- `R`-linear equivalences preserve `PaperLib.Module.hollowDim`. -/
theorem LinearEquiv.hollowDim_eq (e : M ≃ₗ[R] N) :
    Module.hollowDim R M = Module.hollowDim R N := by
  have heq := orderIso_hasCoindependentSubmodulesOfCard_iff (_root_.Submodule.orderIsoMapComap e)
  exact le_antisymm
    ((Module.hollowDim_le_iff _).mpr fun n hn ↦
      Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard ((heq n).mp hn))
    ((Module.hollowDim_le_iff _).mpr fun n hn ↦
      Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard ((heq n).mpr hn))

/-- `R`-linear equivalences preserve and reflect `PaperLib.Module.HasFiniteHollowDim`. -/
theorem LinearEquiv.hasFiniteHollowDim_iff (e : M ≃ₗ[R] N) :
    Module.HasFiniteHollowDim R M ↔ Module.HasFiniteHollowDim R N := by
  simp only [Module.hasFiniteHollowDim_iff]
  let o := _root_.Submodule.orderIsoMapComap e
  exact not_congr ⟨fun ⟨f, hne, hco⟩ ↦ ⟨o ∘ f, orderIso_ne_top_and_isCoindependent o hne hco⟩,
    fun ⟨f, hne, hco⟩ ↦ ⟨o.symm ∘ f, orderIso_ne_top_and_isCoindependent o.symm hne hco⟩⟩

/-- Every nontrivial hollow module has hollow dimension `1`. -/
theorem Module.IsHollow.hollowDim_eq_one [Nontrivial M] (hH : Module.IsHollow R M) :
    Module.hollowDim R M = 1 := by
  refine le_antisymm ?_ ((Module.one_le_hollowDim_iff_nontrivial R M).mpr inferInstance)
  refine (Module.hollowDim_le_iff _).mpr fun n hn ↦ ?_
  by_contra! hgt
  rcases Module.hasCoindependentSubmodulesOfCard_two_iff.mp
      (hn.anti (by exact_mod_cast Order.add_one_le_of_lt hgt)) with ⟨A, B, hA, hB, hAB⟩
  exact (hH A B hAB).elim hA hB

/-- `PaperLib.Module.hollowDim R M = 1` if and only if `M` is nontrivial and hollow. -/
theorem Module.hollowDim_eq_one_iff :
    Module.hollowDim R M = 1 ↔ Nontrivial M ∧ Module.IsHollow R M := by
  refine ⟨fun h ↦ ⟨(Module.one_le_hollowDim_iff_nontrivial R M).mp (by rw [h]), fun A B hAB ↦ ?_⟩,
    fun ⟨_, hH⟩ ↦ hH.hollowDim_eq_one⟩
  by_contra hnot; push Not at hnot
  have hle := Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard
    (Module.hasCoindependentSubmodulesOfCard_two_iff.mpr ⟨A, B, hnot.1, hnot.2, hAB⟩)
  rw [h] at hle; exact absurd hle (by decide)

/-- Every hollow module has finite hollow dimension. -/
theorem Module.IsHollow.hasFiniteHollowDim (hH : Module.IsHollow R M) :
    Module.HasFiniteHollowDim R M := by
  refine Module.HasFiniteHollowDim.of_hollowDim_lt_top ?_
  by_cases hnt : Nontrivial M
  · rw [hH.hollowDim_eq_one]; exact ENat.one_lt_top
  · have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnt
    rw [Module.hollowDim_of_subsingleton]; exact ENat.top_pos

end AddCommMonoidEquivAndHollow

end SurjectionAndEquiv

section SimpleSubmoduleProdPi

variable {R : Type u} {M : Type v} {N : Type w}
  [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Every simple module has hollow dimension `1`. -/
theorem Module.IsSimpleModule.hollowDim_eq_one [IsSimpleModule R M] :
    Module.hollowDim R M = 1 := by
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  exact Module.IsHollow.hollowDim_eq_one fun A B hAB ↦
    (eq_bot_or_eq_top A).elim (fun hA ↦ Or.inr (by simpa [hA] using hAB)) Or.inl

/-- Every simple module has finite hollow dimension. -/
theorem Module.IsSimpleModule.hasFiniteHollowDim [IsSimpleModule R M] :
    Module.HasFiniteHollowDim R M :=
  Module.HasFiniteHollowDim.of_hollowDim_lt_top <| by
    rw [Module.IsSimpleModule.hollowDim_eq_one]; exact ENat.one_lt_top

private lemma modular_sup_inf_eq_self {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] {K A B : L} (hK : K ⊔ (A ⊓ B) = ⊤) (hAB : A ⊔ B = ⊤) :
    (K ⊓ A) ⊔ (K ⊓ B) = K := by
  let X := (K ⊓ A) ⊔ (K ⊓ B)
  have hA : A ≤ X ⊔ (A ⊓ B) := calc
    A = A ⊓ (K ⊔ (A ⊓ B)) := by rw [hK, inf_top_eq]
    _ = (K ⊓ A) ⊔ (A ⊓ B) := by rw [← inf_sup_assoc_of_le K inf_le_left, inf_comm A K]
    _ ≤ X ⊔ (A ⊓ B) := sup_le_sup_right le_sup_left _
  have hB : B ≤ X ⊔ (A ⊓ B) := calc
    B = B ⊓ (K ⊔ (A ⊓ B)) := by rw [hK, inf_top_eq]
    _ = (K ⊓ B) ⊔ (A ⊓ B) := by rw [← inf_sup_assoc_of_le K inf_le_right, inf_comm B K]
    _ ≤ X ⊔ (A ⊓ B) := sup_le_sup_right le_sup_right _
  have hXtop : X ⊔ (A ⊓ B) = ⊤ := top_unique (hAB ▸ sup_le hA hB)
  symm
  calc K = K ⊓ ((A ⊓ B) ⊔ X) := by rw [sup_comm, hXtop, inf_top_eq]
    _ = (K ⊓ (A ⊓ B)) ⊔ X := (inf_sup_assoc_of_le (A ⊓ B) (sup_le inf_le_left inf_le_left)).symm
    _ = X := sup_eq_right.mpr ((inf_le_inf_left K inf_le_left).trans le_sup_left)

private lemma comap_subtype_ne_top {ι : Type*} {U : ι → Submodule R M} (hne : ∀ i, U i ≠ ⊤)
    (K : Submodule R M) (S : Finset ι) (hS : K ⊔ (⨅ i ∈ S, U i) = ⊤) {i : ι} (hi : i ∈ S) :
    (U i).comap K.subtype ≠ ⊤ := fun htop ↦
  hne i (top_unique <| hS ▸ sup_le
    (fun x hx ↦ (htop ▸ _root_.Submodule.mem_top : (⟨x, hx⟩ : K) ∈ (U i).comap K.subtype))
    (iInf₂_le i hi))

private lemma comap_subtype_isCoindependent {ι κ : Type*} {U : ι → Submodule R M}
    (hU : Module.IsCoindependent U) (K : Submodule R M) (S : Finset ι)
    (hS : K ⊔ (⨅ i ∈ S, U i) = ⊤) (f : κ → ι) (hf : Function.Injective f) (hfS : ∀ k, f k ∈ S) :
    Module.IsCoindependent (fun k ↦ (U (f k)).comap K.subtype) := by
  intro T k _
  have hiS : f k ∈ S := hfS k
  let B : Submodule R M := ⨅ j ∈ S, ⨅ (_ : j ≠ f k), U j
  have hinfS : U (f k) ⊓ B = ⨅ j ∈ S, U j := by
    refine le_antisymm (le_iInf₂ fun j hj ↦ (eq_or_ne j (f k)).elim
      (fun heq ↦ heq ▸ inf_le_left)
      (fun hji ↦ inf_le_right.trans (iInf_le_of_le j <| iInf_le_of_le hj <| iInf_le _ hji)))
      (le_inf (iInf₂_le (f k) hiS) (le_iInf₂ fun j hj ↦ le_iInf fun _ ↦ iInf₂_le j hj))
  have hKeq : (K ⊓ U (f k)) ⊔ (K ⊓ B) = K :=
    modular_sup_inf_eq_self (hinfS.symm ▸ hS) (hU.sup_biInf_eq_top hiS)
  have hBle : B ≤ ⨅ l ∈ T, ⨅ (_ : l ≠ k), U (f l) := le_iInf₂ fun l _ ↦ le_iInf fun hlk ↦
    iInf_le_of_le (f l) <| iInf_le_of_le (hfS l) <| iInf_le _ (hf.ne hlk)
  refine _root_.Submodule.map_injective_of_injective K.subtype_injective ?_
  rw [_root_.Submodule.map_sup, _root_.Submodule.map_comap_subtype, _root_.Submodule.map_top,
    _root_.Submodule.range_subtype]
  have hcomap_inf : (⨅ l ∈ T, ⨅ (_ : l ≠ k), (U (f l)).comap K.subtype) =
      (⨅ l ∈ T, ⨅ (_ : l ≠ k), U (f l)).comap K.subtype := by
    ext ⟨x, hx⟩; simp [_root_.Submodule.mem_iInf]
  rw [hcomap_inf, _root_.Submodule.map_comap_subtype]
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  calc K = (K ⊓ U (f k)) ⊔ (K ⊓ B) := hKeq.symm
    _ ≤ (K ⊓ U (f k)) ⊔ (K ⊓ ⨅ l ∈ T, ⨅ (_ : l ≠ k), U (f l)) :=
      sup_le_sup_left (inf_le_inf_left K hBle) _

private lemma coindep_map_mkQ_of_maximal {ι : Type*} [DecidableEq ι] {U : ι → Submodule R M}
    (hU : Module.IsCoindependent U) (K : Submodule R M) (S : Finset ι)
    (hS : K ⊔ (⨅ i ∈ S, U i) = ⊤) (hmax : ∀ j ∉ S, K ⊔ (⨅ i ∈ insert j S, U i) ≠ ⊤) :
    let I_S : Submodule R M := ⨅ i ∈ S, U i
    let W : ι → Submodule R M := fun j ↦ K ⊔ (U j ⊓ I_S)
    (∀ j ∉ S, (W j).map K.mkQ ≠ ⊤) ∧
      (∀ {κ : Type*} (f : κ → ι), Function.Injective f → (∀ k, f k ∉ S) →
        Module.IsCoindependent (fun k ↦ (W (f k)).map K.mkQ)) := by
  classical
  intro I_S W
  refine ⟨fun j hjS htop ↦ hmax j hjS ?_, fun f hf hfS T k _ ↦ ?_⟩
  · have hWtop : W j = ⊤ := by
      have h1 : ((W j).map K.mkQ).comap K.mkQ = ⊤ := by rw [htop, _root_.Submodule.comap_top]
      rwa [_root_.Submodule.comap_map_eq, _root_.Submodule.ker_mkQ,
        sup_eq_left.mpr le_sup_left] at h1
    have hinsert : (⨅ i ∈ insert j S, U i) = U j ⊓ I_S := by
      refine le_antisymm (le_inf (iInf₂_le j (Finset.mem_insert_self j S))
        (le_iInf₂ fun i hi ↦ iInf₂_le i (Finset.mem_insert_of_mem hi)))
        (le_iInf₂ fun i hi ↦ (Finset.mem_insert.mp hi).elim
          (fun heq ↦ heq ▸ inf_le_left) (fun hiS ↦ inf_le_right.trans (iInf₂_le i hiS)))
    rwa [hinsert]
  · let S' : Finset ι := S ∪ (T.filter (· ≠ k)).image f
    let B : Submodule R M := ⨅ i ∈ S', U i
    have hBI : B ≤ I_S := le_iInf₂ fun i hi ↦ iInf₂_le i (Finset.mem_union_left _ hi)
    have hfkB : f k ∉ S' := by
      rw [Finset.mem_union]; rintro (h | h)
      · exact hfS k h
      · rcases Finset.mem_image.mp h with ⟨l, hl, hfl⟩; exact (Finset.mem_filter.mp hl).2 (hf hfl)
    have hmod : (I_S ⊓ U (f k)) ⊔ B = I_S := by
      rw [inf_sup_assoc_of_le (U (f k)) hBI, hU.sup_biInf_eq_top_of_notMem hfkB, inf_top_eq]
    have hBle : B ≤ ⨅ l ∈ T, ⨅ (_ : l ≠ k), W (f l) :=
      le_iInf₂ fun l hl ↦ le_iInf fun hlk ↦ le_sup_of_le_right <| le_inf
        (iInf₂_le (f l) (Finset.mem_union_right _
          (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hl, hlk⟩)))) hBI
    have hWtop : W (f k) ⊔ (⨅ l ∈ T, ⨅ (_ : l ≠ k), W (f l)) = ⊤ := by
      refine top_unique ?_; rw [← hS]
      refine sup_le (le_sup_of_le_left le_sup_left) ?_
      change I_S ≤ _; rw [← hmod]
      exact sup_le (le_sup_of_le_left (inf_comm I_S (U (f k)) ▸ le_sup_right))
        (le_sup_of_le_right hBle)
    have htopM : (W (f k) ⊔ (⨅ l ∈ T, ⨅ (_ : l ≠ k), W (f l))).map K.mkQ = ⊤ := by
      rw [hWtop, _root_.Submodule.map_top, LinearMap.range_eq_top]; exact K.mkQ_surjective
    rw [_root_.Submodule.map_sup] at htopM
    exact top_unique (htopM ▸ sup_le_sup_left (le_iInf₂ fun l hl ↦ le_iInf fun hlk ↦
      _root_.Submodule.map_mono (iInf_le_of_le l <| iInf_le_of_le hl <| iInf_le _ hlk)) _)

/-- **Subadditivity in short exact sequences**: for every submodule `K ≤ M`,
`PaperLib.Module.hollowDim R M ≤
  PaperLib.Module.hollowDim R K + PaperLib.Module.hollowDim R (M ⧸ K)`. -/
theorem Module.hollowDim_le_add_of_submodule (K : Submodule R M) :
    Module.hollowDim R M ≤ Module.hollowDim R K + Module.hollowDim R (M ⧸ K) := by
  classical
  refine (Module.hollowDim_le_iff _).mpr fun n ⟨U, hne, hco⟩ ↦ ?_
  let cand : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) ↦ K ⊔ (⨅ i ∈ S, U i) = ⊤
  obtain ⟨S, hScand, hSmax⟩ := Finset.exists_max_image cand Finset.card ⟨∅, by simp [cand]⟩
  have hS : K ⊔ (⨅ i ∈ S, U i) = ⊤ := (Finset.mem_filter.mp hScand).2
  have hmax : ∀ j ∉ S, K ⊔ (⨅ i ∈ insert j S, U i) ≠ ⊤ := fun j hjS htop ↦ by
    have hle := hSmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop⟩)
    rw [Finset.card_insert_of_notMem hjS] at hle; omega
  have hKcard : Module.HasCoindependentSubmodulesOfCard R K S.card :=
    ⟨fun k ↦ (U (S.equivFin.symm k).1).comap K.subtype,
      fun k ↦ comap_subtype_ne_top hne K S hS (S.equivFin.symm k).2,
      comap_subtype_isCoindependent hco K S hS (fun k ↦ (S.equivFin.symm k).1)
        (Subtype.val_injective.comp S.equivFin.symm.injective) fun k ↦ (S.equivFin.symm k).2⟩
  obtain ⟨hneQ, hcoQ⟩ := coindep_map_mkQ_of_maximal hco K S hS hmax
  have hQcard : Module.HasCoindependentSubmodulesOfCard R (M ⧸ K) (Sᶜ).card :=
    ⟨fun k ↦ (K ⊔ (U ((Sᶜ).equivFin.symm k).1 ⊓ ⨅ i ∈ S, U i)).map K.mkQ,
      fun k ↦ hneQ _ (Finset.mem_compl.mp ((Sᶜ).equivFin.symm k).2),
      hcoQ (fun k ↦ ((Sᶜ).equivFin.symm k).1)
        (Subtype.val_injective.comp (Sᶜ).equivFin.symm.injective)
        fun k ↦ Finset.mem_compl.mp ((Sᶜ).equivFin.symm k).2⟩
  have hcard : S.card + (Sᶜ).card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  calc (n : ℕ∞) = (S.card : ℕ∞) + ((Sᶜ).card : ℕ∞) := by rw [← Nat.cast_add, hcard]
    _ ≤ Module.hollowDim R K + Module.hollowDim R (M ⧸ K) :=
      add_le_add (Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard hKcard)
        (Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard hQcard)

/-- Finite hollow dimension is closed under module extensions. -/
theorem Module.HasFiniteHollowDim.of_submodule_of_quotient (K : Submodule R M)
    (hK : Module.HasFiniteHollowDim R K) (hQ : Module.HasFiniteHollowDim R (M ⧸ K)) :
    Module.HasFiniteHollowDim R M := by
  classical
  rw [Module.hasFiniteHollowDim_iff]; rintro ⟨f, hf_ne, hf_co⟩
  by_cases hmax : ∃ S : Finset ℕ,
      K ⊔ (⨅ i ∈ S, f i) = ⊤ ∧ ∀ j ∉ S, K ⊔ (⨅ i ∈ insert j S, f i) ≠ ⊤
  · rcases hmax with ⟨S, hS, hSmax⟩
    obtain ⟨hneQ, hcoQ⟩ := coindep_map_mkQ_of_maximal hf_co K S hS hSmax
    let N₀ : ℕ := S.sup id + 1
    have hnotS : ∀ n : ℕ, N₀ + n ∉ S := fun n hn ↦ by
      have hle := Finset.le_sup (f := id) hn
      change N₀ + n ≤ S.sup id at hle; omega
    exact hQ.not_exists_nat_coindep
      ⟨fun n ↦ (K ⊔ (f (N₀ + n) ⊓ ⨅ i ∈ S, f i)).map K.mkQ, fun n ↦ hneQ (N₀ + n) (hnotS n),
        hcoQ (N₀ + ·) (fun _ _ h ↦ Nat.add_left_cancel h) hnotS⟩
  · push Not at hmax
    let chain : ℕ → {S : Finset ℕ // K ⊔ (⨅ i ∈ S, f i) = ⊤} := Nat.rec ⟨∅, by simp⟩
      (fun _ prev ↦ ⟨insert (Classical.choose (hmax prev.1 prev.2)) prev.1,
        (Classical.choose_spec (hmax prev.1 prev.2)).2⟩)
    let j : ℕ → ℕ := fun n ↦ Classical.choose (hmax (chain n).1 (chain n).2)
    have hj_notMem : ∀ n, j n ∉ (chain n).1 :=
      fun n ↦ (Classical.choose_spec (hmax (chain n).1 (chain n).2)).1
    have hchain_mono : ∀ {a b : ℕ}, a ≤ b → (chain a).1 ⊆ (chain b).1 := fun hab ↦ by
      induction hab with
      | refl => exact Finset.Subset.rfl
      | step _ ih => exact ih.trans (Finset.subset_insert _ _)
    have hj_mem_succ : ∀ n, j n ∈ (chain (n + 1)).1 :=
      fun n ↦ Finset.mem_insert_self (j n) (chain n).1
    have hj_inj : Function.Injective j := fun a b hab ↦ by_contra fun hne ↦
      (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ hj_notMem b (hab ▸ hchain_mono hlt (hj_mem_succ a)))
        (fun hgt ↦ hj_notMem a (hab.symm ▸ hchain_mono hgt (hj_mem_succ b)))
    refine hK.not_exists_nat_coindep ⟨fun n ↦ (f (j n)).comap K.subtype,
      fun n ↦ comap_subtype_ne_top hf_ne K (chain (n + 1)).1 (chain (n + 1)).2 (hj_mem_succ n),
      fun T n hn ↦ ?_⟩
    have hco_m := comap_subtype_isCoindependent hf_co K (chain (T.sup id + 1)).1
      (chain (T.sup id + 1)).2 (fun k : ↥T ↦ j k.1) (hj_inj.comp Subtype.val_injective)
      fun k ↦ hchain_mono (Nat.succ_le_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) k.2)))
        (hj_mem_succ k.1)
    have htop := hco_m T.attach ⟨n, hn⟩ (Finset.mem_attach T ⟨n, hn⟩)
    have hinf : (⨅ l ∈ T.attach, ⨅ (_ : l ≠ ⟨n, hn⟩), (f (j l.1)).comap K.subtype) ≤
        ⨅ k ∈ T, ⨅ (_ : k ≠ n), (f (j k)).comap K.subtype :=
      le_iInf₂ fun k hk ↦ le_iInf fun hkn ↦ iInf_le_of_le ⟨k, hk⟩ <|
        iInf_le_of_le (Finset.mem_attach T ⟨k, hk⟩) <|
          iInf_le _ fun h ↦ hkn (congrArg Subtype.val h)
    exact top_unique (htop ▸ sup_le_sup_left hinf _)

private noncomputable def inlRangeEquiv (M' : Type w) [AddCommGroup M'] [Module R M'] :
    LinearMap.range (LinearMap.inl R M M') ≃ₗ[R] M :=
  (_root_.LinearEquiv.ofInjective (LinearMap.inl R M M')
    fun _ _ h ↦ congrArg Prod.fst h).symm

private noncomputable def prodQuotInlEquiv' (M' : Type w) [AddCommGroup M'] [Module R M'] :
    ((M × M') ⧸ LinearMap.range (LinearMap.inl R M M')) ≃ₗ[R] M' := by
  have hker : LinearMap.ker (LinearMap.snd R M M') = LinearMap.range (LinearMap.inl R M M') := by
    ext ⟨x, y⟩; simp [LinearMap.mem_ker, LinearMap.mem_range, eq_comm]
  exact (_root_.Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((LinearMap.snd R M M').quotKerEquivOfSurjective fun y ↦ ⟨(0, y), rfl⟩)

/-- Binary product bound:
`PaperLib.Module.hollowDim R (M × N) ≤
  PaperLib.Module.hollowDim R M + PaperLib.Module.hollowDim R N`. -/
theorem Module.hollowDim_prod_le :
    Module.hollowDim R (M × N) ≤ Module.hollowDim R M + Module.hollowDim R N := by
  calc Module.hollowDim R (M × N)
      ≤ Module.hollowDim R (LinearMap.range (LinearMap.inl R M N)) +
          Module.hollowDim R ((M × N) ⧸ LinearMap.range (LinearMap.inl R M N)) :=
        Module.hollowDim_le_add_of_submodule _
    _ = Module.hollowDim R M + Module.hollowDim R N := by
        rw [LinearEquiv.hollowDim_eq (inlRangeEquiv (M := M) N),
          LinearEquiv.hollowDim_eq (prodQuotInlEquiv' (M := M) N)]

/-- Binary product of modules of finite hollow dimension has finite hollow dimension. -/
theorem Module.HasFiniteHollowDim.prod (hM : Module.HasFiniteHollowDim R M)
    (hN : Module.HasFiniteHollowDim R N) : Module.HasFiniteHollowDim R (M × N) :=
  Module.HasFiniteHollowDim.of_submodule_of_quotient (LinearMap.range (LinearMap.inl R M N))
    ((LinearEquiv.hasFiniteHollowDim_iff (inlRangeEquiv (M := M) N)).mpr hM)
    ((LinearEquiv.hasFiniteHollowDim_iff (prodQuotInlEquiv' (M := M) N)).mpr hN)

/-- Finite indexed product bound with `[Fintype ι]`:
`PaperLib.Module.hollowDim R (∀ i, N i) ≤ ∑ i, PaperLib.Module.hollowDim R (N i)`. -/
theorem Module.hollowDim_pi_le_sum : ∀ {ι : Type*} [Fintype ι] (N : ι → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)],
    Module.hollowDim R (∀ i, N i) ≤ ∑ i, Module.hollowDim R (N i) := by
  apply Fintype.induction_empty_option
  · intro α β _ e IH N _ _
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [LinearEquiv.hollowDim_eq (_root_.LinearEquiv.piCongrLeft R N e).symm,
      ← e.sum_comp (fun b ↦ Module.hollowDim R (N b))]
    exact IH (fun a ↦ N (e a))
  · intro N _ _; simp [Module.hollowDim_of_subsingleton]
  · intro α _ IH N _ _
    rw [LinearEquiv.hollowDim_eq (_root_.LinearEquiv.piOptionEquivProd R), Fintype.sum_option]
    exact Module.hollowDim_prod_le.trans (add_le_add le_rfl (IH fun i ↦ N (some i)))

/-- Finite indexed product bound with `[Finite ι]`:
`PaperLib.Module.hollowDim R (∀ i, N i) ≤ ∑ᶠ i, PaperLib.Module.hollowDim R (N i)`. -/
theorem Module.hollowDim_pi_le {ι : Type*} [Finite ι] (N : ι → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    Module.hollowDim R (∀ i, N i) ≤ ∑ᶠ i, Module.hollowDim R (N i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]; exact Module.hollowDim_pi_le_sum N

/-- Any finite product of modules of finite hollow dimension has finite hollow dimension. -/
theorem Module.HasFiniteHollowDim.pi {ι : Type*} [Finite ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (h : ∀ i, Module.HasFiniteHollowDim R (N i)) :
    Module.HasFiniteHollowDim R (∀ i, N i) :=
  _root_.Module.pi_induction' R (fun M _ _ ↦ Module.HasFiniteHollowDim R M)
    (fun M _ _ ↦ Module.HasFiniteHollowDim R M)
    (fun e hM ↦ (LinearEquiv.hasFiniteHollowDim_iff e).mp hM)
    (fun e hM ↦ (LinearEquiv.hasFiniteHollowDim_iff e).mp hM)
    (Module.HasFiniteHollowDim.of_hollowDim_lt_top (by simp)) (fun hA hB ↦ hA.prod hB) N h

private lemma map_mkQ_ne_top_and_isCoindependent {ι : Type*} {K : Submodule R M}
    (hK : TauCeti.IsSuperfluous K) {U : ι → Submodule R M} (hne : ∀ i, U i ≠ ⊤)
    (hco : Module.IsCoindependent U) :
    (∀ i, (U i).map K.mkQ ≠ ⊤) ∧ Module.IsCoindependent (fun i ↦ (U i).map K.mkQ) := by
  refine ⟨fun i htop ↦ hne i ?_, fun s i hi ↦ ?_⟩
  · have hcomap : ((U i).map K.mkQ).comap K.mkQ = ⊤ := by rw [htop, _root_.Submodule.comap_top]
    rw [_root_.Submodule.comap_map_eq, _root_.Submodule.ker_mkQ, sup_comm] at hcomap
    exact hK.eq_top_of_sup_eq_top hcomap
  · have htop : (U i ⊔ (⨅ j ∈ s, ⨅ (_ : j ≠ i), U j)).map K.mkQ = ⊤ := by
      rw [hco s i hi, _root_.Submodule.map_top, LinearMap.range_eq_top]; exact K.mkQ_surjective
    rw [_root_.Submodule.map_sup] at htop
    exact top_unique (htop ▸ sup_le_sup_left (le_iInf₂ fun j hj ↦ le_iInf fun hji ↦
      _root_.Submodule.map_mono (iInf_le_of_le j <| iInf_le_of_le hj <| iInf_le _ hji)) _)

/-- Taking the quotient by a superfluous submodule preserves hollow dimension:
`PaperLib.Module.hollowDim R M = PaperLib.Module.hollowDim R (M ⧸ K)`. -/
theorem Module.hollowDim_eq_quotient_of_isSuperfluous {K : Submodule R M}
    (hK : TauCeti.IsSuperfluous K) : Module.hollowDim R M = Module.hollowDim R (M ⧸ K) := by
  refine le_antisymm ((Module.hollowDim_le_iff _).mpr fun n ⟨U, hne, hco⟩ ↦ ?_)
    (Module.hollowDim_le_of_surjective K.mkQ_surjective)
  exact Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard
    ⟨_, map_mkQ_ne_top_and_isCoindependent hK hne hco⟩

/-- Taking the quotient by a superfluous submodule preserves and reflects finite hollow
dimension. -/
theorem Module.hasFiniteHollowDim_quotient_iff_of_isSuperfluous {K : Submodule R M}
    (hK : TauCeti.IsSuperfluous K) :
    Module.HasFiniteHollowDim R M ↔ Module.HasFiniteHollowDim R (M ⧸ K) := by
  refine ⟨fun h ↦ h.of_surjective K.mkQ_surjective, fun hQ ↦ ?_⟩
  rw [Module.hasFiniteHollowDim_iff]; rintro ⟨U, hne, hco⟩
  exact hQ.not_exists_nat_coindep ⟨_, map_mkQ_ne_top_and_isCoindependent hK hne hco⟩

end SimpleSubmoduleProdPi

/-! ### Section 4: Artinian modules, semisimple rings, and semilocal finiteness -/

section ArtinianAndSemilocal

/-- Every Artinian module has finite hollow dimension. -/
theorem Module.hasFiniteHollowDim_of_isArtinian {R : Type u} {M : Type v}
    [Semiring R] [AddCommMonoid M] [Module R M] [IsArtinian R M] :
    Module.HasFiniteHollowDim R M := by
  rw [Module.hasFiniteHollowDim_iff]; rintro ⟨f, hf_ne, hf_co⟩
  let chain : ℕ →o (Submodule R M)ᵒᵈ :=
    { toFun := fun n ↦ OrderDual.toDual (⨅ k < n, f k)
      monotone' := fun m n hmn ↦ OrderDual.toDual_le_toDual.mpr
        (le_iInf fun k ↦ le_iInf fun hk ↦ iInf_le_of_le k (iInf_le _ (lt_of_lt_of_le hk hmn))) }
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes chain
  have hstab : (⨅ k < n + 1, f k) = ⨅ k < n, f k :=
    OrderDual.ofDual.injective (hn (n + 1) (Nat.le_succ n)).symm
  have hle : (⨅ j ∈ Finset.range (n + 1), ⨅ (_ : j ≠ n), f j) ≤ f n := calc
    (⨅ j ∈ Finset.range (n + 1), ⨅ (_ : j ≠ n), f j)
        ≤ ⨅ k < n, f k := le_iInf fun k ↦ le_iInf fun hk ↦ iInf_le_of_le k <|
          iInf_le_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)) <| iInf_le _ hk.ne
    _ = ⨅ k < n + 1, f k := hstab.symm
    _ ≤ f n := iInf_le_of_le n (iInf_le _ (Nat.lt_succ_self n))
  exact hf_ne n (top_unique <|
    hf_co (Finset.range (n + 1)) n (Finset.mem_range.mpr (Nat.lt_succ_self n)) ▸
      sup_le le_rfl hle)

/-- Every finitely generated semisimple module has finite hollow dimension `< ⊤`. -/
theorem IsSemisimpleModule.hollowDim_lt_top_of_finite {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] [IsSemisimpleModule R M] [_root_.Module.Finite R M] :
    Module.hollowDim R M < ⊤ := by
  obtain ⟨n, S, e, hS⟩ := _root_.IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R M
  have hle : Module.hollowDim R M ≤ ∑ i : Fin n, Module.hollowDim R (S i) := by
    rw [LinearEquiv.hollowDim_eq (e.trans DFinsupp.linearEquivFunOnFintype)]
    exact Module.hollowDim_pi_le_sum (fun i ↦ S i)
  have hsum : (∑ i : Fin n, Module.hollowDim R (S i)) = (n : ℕ∞) := by
    have h1 : ∀ i : Fin n, Module.hollowDim R (S i) = 1 :=
      fun i ↦ let _ := hS i; Module.IsSimpleModule.hollowDim_eq_one
    simp [h1]
  exact hle.trans_lt (hsum ▸ ENat.natCast_lt_top n)

/-- Every semisimple ring has finite hollow dimension `< ⊤` as a left module over itself. -/
theorem IsSemisimpleRing.hollowDim_lt_top_self {R : Type u} [Ring R] [IsSemisimpleRing R] :
    Module.hollowDim R R < ⊤ := IsSemisimpleModule.hollowDim_lt_top_of_finite

/-- Every finitely generated module over a semilocal ring has hollow dimension `< ⊤`. -/
theorem IsSemilocalRing.hollowDim_lt_top_of_finite {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] [IsSemilocalRing R] [_root_.Module.Finite R M] :
    Module.hollowDim R M < ⊤ := by
  let K : Submodule R M := Ring.jacobson R • (⊤ : Submodule R M)
  have hKsup : TauCeti.IsSuperfluous K := by
    rw [show K = _root_.Module.jacobson R M from (Module.jacobson_eq_jacobson_smul_top).symm]
    exact TauCeti.isSuperfluous_jacobson
  have : _root_.IsSemisimpleModule R (M ⧸ K) :=
    TauCeti.isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) M
  rw [Module.hollowDim_eq_quotient_of_isSuperfluous hKsup]
  exact IsSemisimpleModule.hollowDim_lt_top_of_finite

/-- Every finitely generated module over a semilocal ring has finite hollow dimension. -/
theorem IsSemilocalRing.hasFiniteHollowDim_of_finite {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] [IsSemilocalRing R] [_root_.Module.Finite R M] :
    Module.HasFiniteHollowDim R M :=
  Module.HasFiniteHollowDim.of_hollowDim_lt_top IsSemilocalRing.hollowDim_lt_top_of_finite

/-- Every semilocal ring has hollow dimension `< ⊤` as a left module over itself. -/
theorem IsSemilocalRing.hollowDim_lt_top_self {R : Type u} [Ring R] [IsSemilocalRing R] :
    Module.hollowDim R R < ⊤ := IsSemilocalRing.hollowDim_lt_top_of_finite

/-- Every semilocal ring has hollow dimension `< ⊤` as a right module over itself. -/
theorem IsSemilocalRing.hollowDim_lt_top_self_mulOpposite {R : Type u} [Ring R]
    [IsSemilocalRing R] : Module.hollowDim Rᵐᵒᵖ R < ⊤ := by
  have : _root_.Module.Finite Rᵐᵒᵖ R := ⟨⟨{1}, top_unique fun x _ ↦ by
    rw [Finset.coe_singleton, _root_.Submodule.mem_span_singleton]
    exact ⟨MulOpposite.op x, by rw [op_smul_eq_mul, one_mul]⟩⟩⟩
  exact IsSemilocalRing.hollowDim_lt_top_of_finite

end ArtinianAndSemilocal

/-! ### Section 5: Examples -/

section Witnesses

/-- `ℚ` as a `ℚ`-module has hollow dimension `1`. -/
theorem Module.hollowDim_rat : Module.hollowDim ℚ ℚ = 1 := Module.IsSimpleModule.hollowDim_eq_one

/-- `ℚ × ℚ` as a `ℚ`-module has hollow dimension `2`. -/
theorem Module.hollowDim_rat_prod : Module.hollowDim ℚ (ℚ × ℚ) = 2 := by
  refine le_antisymm ((Module.hollowDim_prod_le.trans_eq (by rw [Module.hollowDim_rat])).trans_eq
      (rfl : (1 + 1 : ℕ∞) = 2)) (Module.le_hollowDim_of_hasCoindependentSubmodulesOfCard ?_)
  rw [Module.hasCoindependentSubmodulesOfCard_two_iff]
  refine ⟨LinearMap.range (LinearMap.inl ℚ ℚ ℚ), LinearMap.range (LinearMap.inr ℚ ℚ ℚ),
    fun hA ↦ ?_, fun hB ↦ ?_, top_unique fun ⟨a, b⟩ _ ↦ ?_⟩
  · rcases (hA ▸ _root_.Submodule.mem_top : ((0 : ℚ), (1 : ℚ)) ∈ _) with ⟨x, hx⟩
    exact one_ne_zero (Prod.mk.inj hx).2.symm
  · rcases (hB ▸ _root_.Submodule.mem_top : ((1 : ℚ), (0 : ℚ)) ∈ _) with ⟨y, hy⟩
    exact one_ne_zero (Prod.mk.inj hy).1.symm
  · rw [show (a, b) = (a, (0 : ℚ)) + ((0 : ℚ), b) by ext <;> simp]
    exact _root_.Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩

/-- Negative witness contrasting `Ring.leftUniformDim ℤ = 1`: `ℤ` as a `ℤ`-module does not have
finite hollow dimension, witnessed by `Ideal.span {(Nat.nth Nat.Prime n : ℤ)}`. -/
theorem Int.not_hasFiniteHollowDim : ¬ Module.HasFiniteHollowDim ℤ ℤ := by
  rw [Module.hasFiniteHollowDim_iff_not_exists_sup_biInf_lt_eq_top, not_not]
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  let U : ℕ → Submodule ℤ ℤ := fun n ↦ Ideal.span {(p n : ℤ)}
  have hp : ∀ n, Nat.Prime (p n) := fun n ↦ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hp_inj : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  refine ⟨U, fun n htop ↦ (hp n).ne_one (Nat.eq_one_of_dvd_one (_root_.Int.natCast_dvd_natCast.mp
      (Ideal.mem_span_singleton.mp (_root_.Submodule.eq_top_iff'.mp htop 1)))),
    fun n ↦ ?_⟩
  let m : ℕ := ∏ k ∈ Finset.range n, p k
  have hcop : Nat.Coprime (p n) m := Nat.Coprime.prod_right fun k hk ↦
    ((hp n).coprime_iff_not_dvd).mpr fun hdvd ↦ (Finset.mem_range.mp hk).ne'
      (hp_inj ((Nat.dvd_prime (hp k)).mp hdvd |>.resolve_left (hp n).ne_one))
  obtain ⟨a, b, hab⟩ := (_root_.Int.isCoprime_iff_nat_coprime (a := (p n : ℤ))
    (b := (m : ℤ))).mpr (by simpa using hcop)
  have hm_mem : (m : ℤ) ∈ ⨅ k < n, U k := by
    simp only [_root_.Submodule.mem_iInf]
    intro k hk; change (m : ℤ) ∈ Ideal.span {(p k : ℤ)}; rw [Ideal.mem_span_singleton]
    exact _root_.Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem p (Finset.mem_range.mpr hk))
  have h1 : (1 : ℤ) ∈ U n ⊔ (⨅ k < n, U k) := by
    rw [← hab]
    exact _root_.Submodule.add_mem_sup (Ideal.mul_mem_left _ a (Ideal.subset_span rfl))
      ((⨅ k < n, U k).smul_mem b hm_mem)
  exact top_unique (Ideal.eq_top_iff_one _ |>.mpr h1).ge

/-- Sharpness witness: `PaperLib.Module.hollowDim ℤ ℤ = ⊤`. -/
theorem Int.hollowDim_eq_top : Module.hollowDim ℤ ℤ = ⊤ :=
  Module.hollowDim_eq_top_of_not_hasFiniteHollowDim Int.not_hasFiniteHollowDim

end Witnesses

end PaperLib
