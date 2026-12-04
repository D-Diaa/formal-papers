module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Coherent.Basic

import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.RingTheory.MvPolynomial.Flat
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Coherence of Flat Directed Limits and Level Descent of Finite Presentations

This module develops reusable noncommutative ring-theoretic infrastructure for coherence along
directed colimits and level descent of finitely presented left modules:

- **Equational right-flatness (`RingHom.IsRightFlat`)**: for arbitrary associative unital rings
  `R` and `S`, a ring homomorphism `f : R →+* S` satisfies `f.IsRightFlat` if every relation
  `∑ k, b k * f (a k) = 0` in `S` lifts to `R`-relations `∑ k, r l k * a k = 0` whose images
  left-generate `b` over `S`. This predicate is closed under identities, compositions, bijective
  ring homomorphisms, and ring equivalences (`RingHom.IsRightFlat.id`, `RingHom.IsRightFlat.comp`,
  `RingHom.IsRightFlat.of_bijective`, `RingHom.IsRightFlat.of_ringEquiv`), and over commutative
  rings coincides with `Module.Flat` and `RingHom.Flat`
  (`RingHom.isRightFlat_algebraMap_iff_flat`, `RingHom.isRightFlat_iff_flat`).
- **Coherence of flat directed colimits and directed unions**: given a directed system of left
  coherent rings `(R i)` with right-flat transition homomorphisms `f hij : R i →+* R j` and a
  colimit cocone `φ i : R i →+* A`, every cocone map `φ i` is right-flat
  (`RingHom.IsRightFlat.of_directedColimit`) and `A` is left coherent
  (`TauCeti.IsCoherentRing.of_directedColimit`). Specializations cover Mathlib's noncommutative
  `DirectLimit` (`TauCeti.IsCoherentRing.of_directLimit`), directed unions of subrings
  (`TauCeti.IsCoherentRing.of_iSup_subring_eq_top`), and commutative `Ring.DirectLimit` with flat
  transitions (`TauCeti.IsCoherentRing.of_ringDirectLimit`).
- **Matrix presentations and level descent**: every matrix `P : Matrix (Fin m) (Fin n) R` defines
  a finitely presented left `R`-module `(Fin n → R) ⧸ P.rowSpan` with functorial base change along
  arbitrary ring homomorphisms (`Matrix.rowCokerMap`, `Matrix.rowCokerBaseChange`,
  `Matrix.rowCokerBaseChangeEquiv`). Over a directed colimit of rings, every finitely presented
  left `A`-module descends to a finite matrix presentation at some finite level `i₀`
  (`Module.FinitePresentation.exists_matrix_presentation_of_directedColimit`,
  `Module.FinitePresentation.exists_matrix_presentation_of_iSup_subring_eq_top`), and morphisms,
  equalities of morphisms, and isomorphisms between base-changed presentations descend to finite
  levels (`Matrix.exists_rowCokerBaseChange_of_directedColimit`,
  `Matrix.exists_rowCokerBaseChange_eq_of_directedColimit`,
  `Matrix.exists_rowCokerBaseChangeEquiv_of_directedColimit`).
- **Finite-presentation and coherence transfer along noncommutative finite extensions**: for any
  ring extension `[Module R S] [IsScalarTower R S S]` where `S` is finitely presented (in
  particular, finitely generated free) as a left `R`-module, a left `S`-module is finitely
  presented over `S` if and only if it is finitely presented over `R`
  (`Module.FinitePresentation.trans_ring`,
  `Module.finitePresentation_iff_of_ring_finitePresentation`,
  `Module.finitePresentation_iff_of_free_finite`), and left coherence transfers from `R` to `S`
  (`Module.IsCoherent.of_restrictScalars_finite`,
  `TauCeti.IsCoherentRing.of_finitePresentation_left`,
  `TauCeti.IsCoherentRing.of_free_finite_left`).
- **Nontrivial positive and negative witnesses**: `MvPolynomial ℕ ℤ` is proved coherent (and not
  Noetherian) directly as the flat directed union of finite-variable polynomial subrings
  (`TauCeti.isCoherentRing_mvPolynomial_nat_int_via_directLimit`), `(Int.castRingHom ℚ).IsRightFlat`
  witnesses a nontrivial right-flat map (`RingHom.isRightFlat_intCast_rat`), and
  `Int.castRingHom (ZMod n)` fails right-flatness for every `n > 1`
  (`RingHom.not_isRightFlat_intCast_zmod`, `RingHom.not_isRightFlat_intCast_zmod_two`).

## Main declarations

- `RingHom.IsRightFlat`, `RingHom.IsRightFlat.id`, `RingHom.IsRightFlat.comp`,
  `RingHom.IsRightFlat.of_bijective`, `RingHom.IsRightFlat.of_ringEquiv`,
  `RingHom.isRightFlat_algebraMap_iff_flat`, `RingHom.isRightFlat_iff_flat`: equational
  right-flatness for general associative rings and equivalence with flatness in the commutative
  setting.
- `RingHom.IsRightFlat.of_directedColimit`, `TauCeti.IsCoherentRing.of_directedColimit`,
  `TauCeti.IsCoherentRing.of_directLimit`, `TauCeti.IsCoherentRing.of_iSup_subring_eq_top`,
  `TauCeti.IsCoherentRing.of_ringDirectLimit`: right-flatness of cocone maps and coherence of
  flat directed colimits and directed subring unions.
- `Matrix.rowSpan`, `Matrix.mem_rowSpan_iff_exists_vecMul`, `Matrix.rowSpan_fg`,
  `Matrix.finitePresentation_quotient_rowSpan`, `Matrix.rowCokerMap`, `Matrix.rowCokerMapOfEq`,
  `Matrix.rowCokerBaseChange`, `Matrix.rowCokerBaseChangeEquiv`: finite matrix presentations and
  functorial base change over noncommutative rings.
- `Module.FinitePresentation.exists_matrix_presentation_of_directedColimit`,
  `Module.FinitePresentation.exists_matrix_presentation_of_iSup_subring_eq_top`,
  `Matrix.exists_rowCokerBaseChange_of_directedColimit`,
  `Matrix.exists_rowCokerBaseChange_eq_of_directedColimit`,
  `Matrix.exists_rowCokerBaseChangeEquiv_of_directedColimit`: level descent for objects,
  morphisms, morphism equalities, and isomorphisms of finitely presented modules.
- `Module.FinitePresentation.trans_ring`,
  `Module.finitePresentation_iff_of_ring_finitePresentation`,
  `Module.finitePresentation_iff_of_free_finite`, `Module.IsCoherent.of_restrictScalars_finite`,
  `TauCeti.IsCoherentRing.of_finitePresentation_left`,
  `TauCeti.IsCoherentRing.of_free_finite_left`: finite-presentation equivalence and coherence
  transfer along noncommutative finite extensions.
- `RingHom.isRightFlat_intCast_rat`, `RingHom.not_isRightFlat_intCast_zmod`,
  `RingHom.not_isRightFlat_intCast_zmod_two`,
  `TauCeti.isCoherentRing_mvPolynomial_nat_int_via_directLimit`: nontrivial witnesses.
-/

public section

/-! ### Equational right-flatness for general associative rings -/

section RightFlat

namespace RingHom

/-- A ring homomorphism `f : R →+* S` is *right flat* (i.e. `S` is flat as a right `R`-module via
`f`) if it satisfies the equational criterion: every relation `∑ k, b k * f (a k) = 0` in `S` is
generated on the left over `S` by finitely many `R`-relations `∑ k, r l k * a k = 0`. -/
def IsRightFlat {R S : Type*} [Ring R] [Ring S] (f : R →+* S) : Prop :=
  ∀ (n : ℕ) (a : Fin n → R) (b : Fin n → S),
    (∑ k, b k * f (a k) = 0) →
    ∃ (m : ℕ) (c : Fin m → S) (r : Fin m → Fin n → R),
      (∀ k, b k = ∑ l, c l * f (r l k)) ∧ ∀ l, ∑ k, r l k * a k = 0

theorem isRightFlat_def {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    f.IsRightFlat ↔
      ∀ (n : ℕ) (a : Fin n → R) (b : Fin n → S),
        (∑ k, b k * f (a k) = 0) →
        ∃ (m : ℕ) (c : Fin m → S) (r : Fin m → Fin n → R),
          (∀ k, b k = ∑ l, c l * f (r l k)) ∧ ∀ l, ∑ k, r l k * a k = 0 := by
  rfl

/-- The identity ring homomorphism on any ring is right flat. -/
theorem IsRightFlat.id (R : Type*) [Ring R] : (RingHom.id R).IsRightFlat := fun _ _ b h ↦
  ⟨1, fun _ ↦ 1, fun _ k ↦ b k, fun k ↦ by simp, fun _ ↦ by simpa using h⟩

/-- Composition of right-flat ring homomorphisms is right flat. -/
theorem IsRightFlat.comp {R S T : Type*} [Ring R] [Ring S] [Ring T]
    {f : R →+* S} {g : S →+* T} (hf : f.IsRightFlat) (hg : g.IsRightFlat) :
    (g.comp f).IsRightFlat := by
  intro n a b h
  have h₁ : ∑ k, b k * g (f (a k)) = 0 := by simpa [RingHom.comp_apply] using h
  obtain ⟨m₁, c₁, s, hbs, hsa⟩ := hg n (fun k ↦ f (a k)) b h₁
  choose p d r hsd hra using fun l₁ : Fin m₁ ↦ hf n a (s l₁) (hsa l₁)
  classical
  let e : Fin (Fintype.card (Σ l₁ : Fin m₁, Fin (p l₁))) ≃ Σ l₁ : Fin m₁, Fin (p l₁) :=
    (Fintype.equivFin (Σ l₁ : Fin m₁, Fin (p l₁))).symm
  refine ⟨Fintype.card (Σ l₁ : Fin m₁, Fin (p l₁)),
    fun i ↦ c₁ (e i).1 * g (d (e i).1 (e i).2),
    fun i k ↦ r (e i).1 (e i).2 k, fun k ↦ ?_, fun i ↦ hra (e i).1 (e i).2⟩
  rw [hbs k]
  calc
    ∑ l₁ : Fin m₁, c₁ l₁ * g (s l₁ k)
        = ∑ l₁ : Fin m₁, ∑ j : Fin (p l₁), c₁ l₁ * g (d l₁ j) * g (f (r l₁ j k)) := by
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [hsd l₁ k, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
    _ = ∑ x : (Σ l₁ : Fin m₁, Fin (p l₁)), c₁ x.1 * g (d x.1 x.2) * (g.comp f) (r x.1 x.2 k) := by
      rw [Fintype.sum_sigma]; rfl
    _ = ∑ i, c₁ (e i).1 * g (d (e i).1 (e i).2) * (g.comp f) (r (e i).1 (e i).2 k) :=
      (Equiv.sum_comp e _).symm

/-- Every bijective ring homomorphism is right flat. -/
theorem IsRightFlat.of_bijective {R S : Type*} [Ring R] [Ring S]
    {f : R →+* S} (hf : Function.Bijective f) : f.IsRightFlat := by
  let e : R ≃+* S := RingEquiv.ofBijective f hf
  intro n a b h
  refine ⟨1, fun _ ↦ 1, fun _ k ↦ e.symm (b k), fun k ↦ ?_, fun _ ↦ ?_⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    exact (e.apply_symm_apply (b k)).symm
  · apply e.injective
    simp only [map_sum, map_mul, map_zero, RingEquiv.apply_symm_apply]
    simpa [e] using h

/-- Every ring equivalence is right flat. -/
theorem IsRightFlat.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    e.toRingHom.IsRightFlat :=
  IsRightFlat.of_bijective e.bijective

/-- Post-composition with a ring equivalence preserves and reflects right flatness. -/
theorem isRightFlat_ringEquiv_comp_iff {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (e : S ≃+* T) (f : R →+* S) :
    (e.toRingHom.comp f).IsRightFlat ↔ f.IsRightFlat := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (IsRightFlat.of_ringEquiv e)⟩
  have hcomp : e.symm.toRingHom.comp (e.toRingHom.comp f) = f := by ext x; simp
  exact hcomp ▸ h.comp (IsRightFlat.of_ringEquiv e.symm)

/-- Pre-composition with a ring equivalence preserves and reflects right flatness. -/
theorem isRightFlat_comp_ringEquiv_iff {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (e : R ≃+* S) (f : S →+* T) :
    (f.comp e.toRingHom).IsRightFlat ↔ f.IsRightFlat := by
  refine ⟨fun h ↦ ?_, fun h ↦ (IsRightFlat.of_ringEquiv e).comp h⟩
  have hcomp : (f.comp e.toRingHom).comp e.symm.toRingHom = f := by ext x; simp
  exact hcomp ▸ (IsRightFlat.of_ringEquiv e.symm).comp h

/-- For a commutative `R`-algebra `S`, equational right-flatness of `algebraMap R S` is equivalent
to `Module.Flat R S`. -/
theorem isRightFlat_algebraMap_iff_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] :
    (algebraMap R S).IsRightFlat ↔ Module.Flat R S := by
  rw [isRightFlat_def, Module.Flat.iff_forall_isTrivialRelation]
  constructor
  · intro hf l a b hab
    obtain ⟨m, c, r, hbc, hra⟩ := hf l a b (by simpa [Algebra.smul_def, mul_comm] using hab)
    exact ⟨m, fun k j ↦ r j k, c, fun k ↦ by simpa [Algebra.smul_def, mul_comm] using hbc k,
      fun j ↦ by simpa [mul_comm] using hra j⟩
  · intro hf n a b hab
    obtain ⟨m, r, c, hbc, hra⟩ := hf (by simpa [Algebra.smul_def, mul_comm] using hab)
    exact ⟨m, c, fun j k ↦ r k j, fun k ↦ by simpa [Algebra.smul_def, mul_comm] using hbc k,
      fun j ↦ by simpa [mul_comm] using hra j⟩

/-- For a homomorphism `f : R →+* S` between commutative rings, `f.IsRightFlat` is equivalent to
`f.Flat`. -/
theorem isRightFlat_iff_flat {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} :
    f.IsRightFlat ↔ f.Flat := by
  let _ : Algebra R S := f.toAlgebra
  rw [RingHom.Flat, ← isRightFlat_algebraMap_iff_flat, f.algebraMap_toAlgebra]

end RingHom

end RightFlat

/-! ### Coherence of flat directed colimits and directed subring unions -/

section DirectedColimitHelpers

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
  {R : ι → Type*} [∀ i, Ring (R i)] {A : Type*} [Ring A]

private theorem exists_upper_bound_fin [Nonempty ι] {n : ℕ} (idx : Fin n → ι) :
    ∃ j : ι, ∀ k : Fin n, idx k ≤ j := by
  induction n with
  | zero => exact ⟨Classical.arbitrary ι, fun k ↦ Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨j₀, hj₀⟩ := ih (fun k ↦ idx k.castSucc)
    obtain ⟨j, hj₀j, hlast⟩ := exists_ge_ge j₀ (idx (Fin.last n))
    exact ⟨j, Fin.lastCases hlast fun k' ↦ (hj₀ k').trans hj₀j⟩

private theorem exists_upper_bound_fin_ge (i₀ : ι) {n : ℕ} (idx : Fin n → ι) :
    ∃ j : ι, i₀ ≤ j ∧ ∀ k : Fin n, idx k ≤ j := by
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨j₁, hj₁⟩ := exists_upper_bound_fin idx
  obtain ⟨j, hij, hj₁j⟩ := exists_ge_ge i₀ j₁
  exact ⟨j, hij, fun k ↦ (hj₁ k).trans hj₁j⟩

private theorem exists_lift_fin_of_directedColimit [Nonempty ι]
    (f : ∀ ⦃i j⦄, i ≤ j → R i →+* R j) (φ : ∀ i, R i →+* A)
    (hcomm : ∀ ⦃i j⦄ (h : i ≤ j) (x : R i), φ j (f h x) = φ i x)
    (hsurj : ∀ a : A, ∃ i x, φ i x = a) {n : ℕ} (v : Fin n → A) :
    ∃ (i : ι) (u : Fin n → R i), ∀ k : Fin n, φ i (u k) = v k := by
  choose idx raw hraw using fun k : Fin n ↦ hsurj (v k)
  obtain ⟨j, hj⟩ := exists_upper_bound_fin idx
  exact ⟨j, fun k ↦ f (hj k) (raw k), fun k ↦ (hcomm (hj k) (raw k)).trans (hraw k)⟩

private theorem exists_lift_fin_ge_of_directedColimit
    (f : ∀ ⦃i j⦄, i ≤ j → R i →+* R j) (φ : ∀ i, R i →+* A)
    (hcomm : ∀ ⦃i j⦄ (h : i ≤ j) (x : R i), φ j (f h x) = φ i x)
    (hsurj : ∀ a : A, ∃ i x, φ i x = a) (i₀ : ι) {n : ℕ} (v : Fin n → A) :
    ∃ (j : ι) (_ : i₀ ≤ j) (u : Fin n → R j), ∀ k : Fin n, φ j (u k) = v k := by
  choose idx raw hraw using fun k : Fin n ↦ hsurj (v k)
  obtain ⟨j, hi₀j, hj⟩ := exists_upper_bound_fin_ge i₀ idx
  exact ⟨j, hi₀j, fun k ↦ f (hj k) (raw k), fun k ↦ (hcomm (hj k) (raw k)).trans (hraw k)⟩

private theorem exists_zero_fin_of_directedColimit
    (f : ∀ ⦃i j⦄, i ≤ j → R i →+* R j)
    (hcomp : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : R i), f hjk (f hij x) = f (hij.trans hjk) x)
    (φ : ∀ i, R i →+* A)
    (hzero : ∀ i x, φ i x = 0 → ∃ j, ∃ h : i ≤ j, f h x = 0)
    {i₀ : ι} {n : ℕ} (u : Fin n → R i₀) (hu : ∀ k : Fin n, φ i₀ (u k) = 0) :
    ∃ (j : ι) (hij : i₀ ≤ j), ∀ k : Fin n, f hij (u k) = 0 := by
  choose idx hle hfz using fun k : Fin n ↦ hzero i₀ (u k) (hu k)
  obtain ⟨j, hi₀j, hj⟩ := exists_upper_bound_fin_ge i₀ idx
  refine ⟨j, hi₀j, fun k ↦ ?_⟩
  rw [← hcomp (hle k) (hj k) (u k), hfz k, map_zero]

/-- In a directed system of associative rings with right-flat transition homomorphisms, every
canonical cocone map `φ i₀ : R i₀ →+* A` into the directed colimit is right flat. -/
theorem RingHom.IsRightFlat.of_directedColimit
    (f : ∀ ⦃i j⦄, i ≤ j → R i →+* R j)
    (hcomp : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : R i), f hjk (f hij x) = f (hij.trans hjk) x)
    (φ : ∀ i, R i →+* A)
    (hcomm : ∀ ⦃i j⦄ (h : i ≤ j) (x : R i), φ j (f h x) = φ i x)
    (hsurj : ∀ a : A, ∃ i x, φ i x = a)
    (hzero : ∀ i x, φ i x = 0 → ∃ j, ∃ h : i ≤ j, f h x = 0)
    (hflat : ∀ ⦃i j⦄ (h : i ≤ j), (f h).IsRightFlat) (i₀ : ι) :
    (φ i₀).IsRightFlat := by
  intro n a b hab
  obtain ⟨j, hi₀j, b', hb'⟩ := exists_lift_fin_ge_of_directedColimit f φ hcomm hsurj i₀ b
  have hsum_zero : φ j (∑ k, b' k * f hi₀j (a k)) = 0 := by
    rw [map_sum]
    simpa only [map_mul, hb', hcomm hi₀j] using hab
  obtain ⟨l, hjl, hl⟩ := hzero j _ hsum_zero
  have hl' : ∑ k, f hjl (b' k) * f (hi₀j.trans hjl) (a k) = 0 := by
    rw [map_sum] at hl
    simpa only [map_mul, hcomp hi₀j hjl] using hl
  obtain ⟨m, c₀, r, hbr, hra⟩ := hflat (hi₀j.trans hjl) n a (fun k ↦ f hjl (b' k)) hl'
  refine ⟨m, fun p ↦ φ l (c₀ p), r, fun k ↦ ?_, hra⟩
  calc
    b k = φ j (b' k) := (hb' k).symm
    _ = φ l (f hjl (b' k)) := (hcomm hjl (b' k)).symm
    _ = φ l (∑ p, c₀ p * f (hi₀j.trans hjl) (r p k)) := congrArg (φ l) (hbr k)
    _ = ∑ p, φ l (c₀ p) * φ i₀ (r p k) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [map_mul, hcomm (hi₀j.trans hjl)]

/-- **Coherence of flat directed colimits**: if `(R i)` is a directed system of left coherent rings
with right-flat transition homomorphisms `f hij : R i →+* R j` and `φ i : R i →+* A` is a colimit
cocone, then `A` is a left coherent ring. -/
theorem TauCeti.IsCoherentRing.of_directedColimit [Nonempty ι]
    (f : ∀ ⦃i j⦄, i ≤ j → R i →+* R j)
    (hcomp : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : R i), f hjk (f hij x) = f (hij.trans hjk) x)
    (φ : ∀ i, R i →+* A)
    (hcomm : ∀ ⦃i j⦄ (h : i ≤ j) (x : R i), φ j (f h x) = φ i x)
    (hsurj : ∀ a : A, ∃ i x, φ i x = a)
    (hzero : ∀ i x, φ i x = 0 → ∃ j, ∃ h : i ≤ j, f h x = 0)
    [∀ i, TauCeti.IsCoherentRing (R i)]
    (hflat : ∀ ⦃i j⦄ (h : i ≤ j), (f h).IsRightFlat) :
    TauCeti.IsCoherentRing A := by
  classical
  rw [TauCeti.isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker]
  refine ⟨inferInstance, fun n g ↦ ?_⟩
  have hg_apply (v : Fin n → A) : g v = ∑ k, v k * g (Pi.single k 1) := by
    have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : A) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  obtain ⟨i₀, a, ha⟩ :=
    exists_lift_fin_of_directedColimit f φ hcomm hsurj (fun k ↦ g (Pi.single k 1))
  let g₀ : (Fin n → R i₀) →ₗ[R i₀] R i₀ :=
    { toFun := fun u ↦ ∑ k, u k * a k
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  obtain ⟨s, hs⟩ := (Module.isCoherent_iff_forall_fg_ker.mp
    (TauCeti.isCoherentRing_iff.mp (inferInstance : TauCeti.IsCoherentRing (R i₀)))).2 n g₀
  let liftVec : (Fin n → R i₀) → (Fin n → A) := fun u k ↦ φ i₀ (u k)
  refine ⟨s.image liftVec, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    rw [Finset.coe_image, Set.mem_image] at hx
    rcases hx with ⟨u, hu, rfl⟩
    have hu0 : ∑ k, u k * a k = 0 := LinearMap.mem_ker.mp (hs ▸ Submodule.subset_span hu)
    rw [SetLike.mem_coe, LinearMap.mem_ker, hg_apply]
    have h0 : ∑ k, φ i₀ (u k) * φ i₀ (a k) = 0 := by
      simpa only [map_sum, map_mul, map_zero] using congrArg (φ i₀) hu0
    simpa only [liftVec, ha] using h0
  · intro b hb
    have hflat₀ : (φ i₀).IsRightFlat :=
      RingHom.IsRightFlat.of_directedColimit f hcomp φ hcomm hsurj hzero hflat i₀
    have hab : ∑ k, b k * φ i₀ (a k) = 0 := by
      have hb0 := LinearMap.mem_ker.mp hb
      rw [hg_apply] at hb0
      simpa only [ha] using hb0
    obtain ⟨m, c, r, hbr, hra⟩ := hflat₀ n a b hab
    set G : Submodule A (Fin n → A) := Submodule.span A ↑(s.image liftVec)
    have hlift_mem (l : Fin m) : liftVec (r l) ∈ G := by
      have hrl : r l ∈ Submodule.span (R i₀) (s : Set (Fin n → R i₀)) := by
        rw [hs, LinearMap.mem_ker]; exact hra l
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hrl
      · intro u hu
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem liftVec hu))
      · exact (funext fun _ ↦ map_zero (φ i₀) : liftVec 0 = 0) ▸ G.zero_mem
      · intro u₁ u₂ _ _ hu₁ hu₂
        exact (funext fun k ↦ map_add (φ i₀) (u₁ k) (u₂ k) :
          liftVec (u₁ + u₂) = liftVec u₁ + liftVec u₂) ▸ G.add_mem hu₁ hu₂
      · intro r₀ u _ hu
        exact (funext fun k ↦ map_mul (φ i₀) r₀ (u k) :
          liftVec (r₀ • u) = φ i₀ r₀ • liftVec u) ▸ G.smul_mem (φ i₀ r₀) hu
    have hb_eq : b = ∑ l : Fin m, c l • liftVec (r l) := by
      ext k; simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftVec] using hbr k
    rw [hb_eq]
    exact G.sum_mem fun l _ ↦ G.smul_mem (c l) (hlift_mem l)

end DirectedColimitHelpers

section DirectedColimitCorollaries

/-- **Coherence of noncommutative `DirectLimit`s**: the direct limit `DirectLimit R f` of a
directed system of left coherent rings with right-flat transition homomorphisms is left
coherent. -/
theorem TauCeti.IsCoherentRing.of_directLimit {ι : Type*} [Nonempty ι] [Preorder ι]
    [IsDirectedOrder ι] (R : ι → Type*) [∀ i, Ring (R i)]
    (f : ∀ i j, i ≤ j → R i →+* R j) [DirectedSystem R (f · · ·)]
    [∀ i, TauCeti.IsCoherentRing (R i)]
    (hflat : ∀ i j (h : i ≤ j), (f i j h).IsRightFlat) :
    TauCeti.IsCoherentRing (DirectLimit R f) :=
  TauCeti.IsCoherentRing.of_directedColimit (fun {i j} h ↦ f i j h)
    (fun {_ _ _} hij hjk x ↦ DirectedSystem.map_map' f hij hjk x)
    (DirectLimit.Ring.of R f) (fun {_ _} h x ↦ DirectLimit.Ring.of_f h x)
    (fun a ↦ DirectLimit.induction f (fun i x ↦ ⟨i, x, rfl⟩) a)
    (fun i x hx ↦ (DirectLimit.exists_eq_zero (f := f) ⟨i, x⟩).mp hx)
    (fun {i j} h ↦ hflat i j h)

/-- **Coherence of flat directed subring unions**: if `S : ι → Subring A` is a directed monotone
family of left coherent subrings with `⨆ i, S i = ⊤` and right-flat transition inclusions, then
`A` is left coherent. -/
theorem TauCeti.IsCoherentRing.of_iSup_subring_eq_top {ι A : Type*} [Nonempty ι] [Preorder ι]
    [IsDirectedOrder ι] [Ring A] (S : ι → Subring A) (hS : Monotone S) (htop : ⨆ i, S i = ⊤)
    [∀ i, TauCeti.IsCoherentRing (S i)]
    (hflat : ∀ ⦃i j⦄ (h : i ≤ j), (Subring.inclusion (hS h)).IsRightFlat) :
    TauCeti.IsCoherentRing A := by
  refine TauCeti.IsCoherentRing.of_directedColimit (R := fun i ↦ S i)
    (fun {i j} h ↦ Subring.inclusion (hS h)) (fun {_ _ _} _ _ _ ↦ rfl)
    (fun i ↦ (S i).subtype) (fun {_ _} _ _ ↦ rfl) (fun a ↦ ?_) (fun i x hx ↦ ?_) hflat
  · obtain ⟨i, hi⟩ :=
      (Subring.mem_iSup_of_directed hS.directed_le).mp (htop ▸ trivial : a ∈ ⨆ i, S i)
    exact ⟨i, ⟨a, hi⟩, rfl⟩
  · exact ⟨i, le_rfl, Subtype.ext hx⟩

/-- **Coherence of commutative `Ring.DirectLimit`s**: the direct limit of a directed system of
coherent commutative rings with flat transition homomorphisms is a coherent ring. -/
theorem TauCeti.IsCoherentRing.of_ringDirectLimit {ι : Type*} [Nonempty ι] [Preorder ι]
    [IsDirectedOrder ι] (R : ι → Type*) [∀ i, CommRing (R i)]
    (f : ∀ i j, i ≤ j → R i →+* R j) [DirectedSystem R (f · · ·)]
    [∀ i, TauCeti.IsCoherentRing (R i)]
    (hflat : ∀ i j (h : i ≤ j), (f i j h).Flat) :
    TauCeti.IsCoherentRing (Ring.DirectLimit R (fun i j h ↦ f i j h)) :=
  TauCeti.IsCoherentRing.of_directedColimit (fun {i j} h ↦ f i j h)
    (fun {_ _ _} hij hjk x ↦ DirectedSystem.map_map' f hij hjk x)
    (Ring.DirectLimit.of R (fun i j h ↦ f i j h)) (fun {_ _} h x ↦ Ring.DirectLimit.of_f h x)
    Ring.DirectLimit.exists_of (fun _ _ hx ↦ Ring.DirectLimit.of.zero_exact hx)
    (fun {i j} h ↦ RingHom.isRightFlat_iff_flat.mpr (hflat i j h))

end DirectedColimitCorollaries

/-! ### Matrix presentations and functorial base change -/

section MatrixPresentation

namespace Matrix

/-- The left `R`-submodule of `Fin n → R` spanned by the rows of an `m × n` matrix `P`. -/
def rowSpan {R : Type*} [Semiring R] {m n : ℕ} (P : Matrix (Fin m) (Fin n) R) :
    Submodule R (Fin n → R) :=
  Submodule.span R (Set.range P)

theorem rowSpan_def {R : Type*} [Semiring R] {m n : ℕ} (P : Matrix (Fin m) (Fin n) R) :
    P.rowSpan = Submodule.span R (Set.range P) := by
  rfl

private def vecMulLeftLinear {R : Type*} [Semiring R] {m n : ℕ} (P : Matrix (Fin m) (Fin n) R) :
    (Fin m → R) →ₗ[R] (Fin n → R) where
  toFun u := u ᵥ* P
  map_add' u v := Matrix.add_vecMul P u v
  map_smul' r u := by ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- A row vector `v : Fin n → R` lies in `P.rowSpan` if and only if `v = u ᵥ* P` for some
`u : Fin m → R`. -/
theorem mem_rowSpan_iff_exists_vecMul {R : Type*} [Semiring R] {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    v ∈ P.rowSpan ↔ ∃ u : Fin m → R, u ᵥ* P = v := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
    · exact ⟨0, Matrix.zero_vecMul P⟩
    · rintro _ _ _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
      exact ⟨u₁ + u₂, Matrix.add_vecMul P u₁ u₂⟩
    · rintro r _ _ ⟨u, rfl⟩
      exact ⟨r • u, by ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]⟩
  · rintro ⟨u, rfl⟩
    have hdecomp : u ᵥ* P = ∑ i : Fin m, u i • P i := by
      ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (u i) (Submodule.subset_span ⟨i, rfl⟩)

/-- The row span of any finite matrix `P : Matrix (Fin m) (Fin n) R` is finitely generated. -/
theorem rowSpan_fg {R : Type*} [Semiring R] {m n : ℕ} (P : Matrix (Fin m) (Fin n) R) :
    P.rowSpan.FG := by
  classical
  refine ⟨Finset.univ.image (fun i : Fin m ↦ P i), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, rowSpan_def]

/-- The cokernel `(Fin n → R) ⧸ P.rowSpan` of any finite matrix over any associative ring `R` is
finitely presented as a left `R`-module. -/
instance finitePresentation_quotient_rowSpan {R : Type*} [Ring R] {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) R) :
    Module.FinitePresentation R ((Fin n → R) ⧸ P.rowSpan) :=
  Module.FinitePresentation.quotient P.rowSpan_fg

private def piRingHomSemilinear {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (n : ℕ) :
    (Fin n → R) →ₛₗ[φ] (Fin n → S) where
  toFun v k := φ (v k)
  map_add' u v := funext fun k ↦ map_add φ (u k) (v k)
  map_smul' r v := funext fun k ↦ map_mul φ r (v k)

/-- The canonical `φ`-semilinear map `((Fin n → R) ⧸ P.rowSpan) →ₛₗ[φ] ((Fin n → S) ⧸ P'.rowSpan)`
associated to a ring homomorphism `φ : R →+* S` and an equality `hP : P.map φ = P'`. -/
def rowCokerMapOfEq {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) R} {P' : Matrix (Fin m) (Fin n) S} (hP : P.map φ = P') :
    ((Fin n → R) ⧸ P.rowSpan) →ₛₗ[φ] ((Fin n → S) ⧸ P'.rowSpan) :=
  P.rowSpan.liftQ (P'.rowSpan.mkQ.comp (piRingHomSemilinear φ n)) <| by
    rw [rowSpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have hrow : piRingHomSemilinear φ n (P i) = P' i := by ext j; rw [← hP]; rfl
    rw [hrow]
    exact Submodule.subset_span ⟨i, rfl⟩

theorem rowCokerMapOfEq_mkQ {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) R} {P' : Matrix (Fin m) (Fin n) S} (hP : P.map φ = P')
    (v : Fin n → R) :
    rowCokerMapOfEq φ hP (P.rowSpan.mkQ v) = P'.rowSpan.mkQ (fun k ↦ φ (v k)) := by
  rfl

/-- The canonical `φ`-semilinear base-change map
`((Fin n → R) ⧸ P.rowSpan) →ₛₗ[φ] ((Fin n → S) ⧸ (P.map φ).rowSpan)` along `φ : R →+* S`. -/
def rowCokerMap {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) R) :
    ((Fin n → R) ⧸ P.rowSpan) →ₛₗ[φ] ((Fin n → S) ⧸ (P.map φ).rowSpan) :=
  rowCokerMapOfEq φ rfl

theorem rowCokerMap_mkQ {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    rowCokerMap φ P (P.rowSpan.mkQ v) = (P.map φ).rowSpan.mkQ (fun k ↦ φ (v k)) := by
  rfl

/-- Composition law for `Matrix.rowCokerMapOfEq` along composable ring homomorphisms. -/
theorem rowCokerMapOfEq_comp {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (φ₁ : R →+* S) (φ₂ : S →+* T) {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) R} {P' : Matrix (Fin m) (Fin n) S} {P'' : Matrix (Fin m) (Fin n) T}
    (h₁ : P.map φ₁ = P') (h₂ : P'.map φ₂ = P'') (x : (Fin n → R) ⧸ P.rowSpan) :
    rowCokerMapOfEq φ₂ h₂ (rowCokerMapOfEq φ₁ h₁ x) =
      rowCokerMapOfEq (φ₂.comp φ₁) (by rw [← h₂, ← h₁]; rfl) x := by
  obtain ⟨v, rfl⟩ := P.rowSpan.mkQ_surjective x
  rfl

private theorem exists_matrix_rep_of_rowCokerMap {R : Type*} [Ring R] {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (ψ : ((Fin n₁ → R) ⧸ P.rowSpan) →ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan)) :
    ∃ (T : Matrix (Fin n₁) (Fin n₂) R) (Smat : Matrix (Fin m₁) (Fin m₂) R),
      P * T = Smat * Q ∧
      ∀ v : Fin n₁ → R, ψ (P.rowSpan.mkQ v) = Q.rowSpan.mkQ (v ᵥ* T) := by
  choose T₀ hT₀ using fun j : Fin n₁ ↦ Q.rowSpan.mkQ_surjective (ψ (P.rowSpan.mkQ (Pi.single j 1)))
  let T : Matrix (Fin n₁) (Fin n₂) R := Matrix.of T₀
  have hψ (v : Fin n₁ → R) : ψ (P.rowSpan.mkQ v) = Q.rowSpan.mkQ (v ᵥ* T) := by
    have hv : v = ∑ j : Fin n₁, v j • Pi.single j (1 : R) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hvec : v ᵥ* T = ∑ j : Fin n₁, v j • T₀ j := by
      ext k; simp [T, Matrix.vecMul, dotProduct, Finset.sum_apply]
    conv_lhs => rw [hv]
    rw [map_sum, map_sum, hvec, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, map_smul, hT₀ j]
  have hrow (i : Fin m₁) : (P * T) i ∈ Q.rowSpan := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have hPi : P.rowSpan.mkQ (P i) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    have hmul : (P i) ᵥ* T = (P * T) i := by
      ext k; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
    rw [← hmul, ← Submodule.mkQ_apply, ← hψ (P i), hPi, map_zero]
  choose S₀ hS₀ using fun i : Fin m₁ ↦ (mem_rowSpan_iff_exists_vecMul Q ((P * T) i)).mp (hrow i)
  let Smat : Matrix (Fin m₁) (Fin m₂) R := Matrix.of S₀
  refine ⟨T, Smat, ?_, hψ⟩
  ext i k
  simpa [Smat, Matrix.vecMul, Matrix.mul_apply, dotProduct] using (congrFun (hS₀ i) k).symm

private def rowCokerMapOfMatrix {R : Type*} [Ring R] {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (T : Matrix (Fin n₁) (Fin n₂) R) (Smat : Matrix (Fin m₁) (Fin m₂) R)
    (hPT : P * T = Smat * Q) :
    ((Fin n₁ → R) ⧸ P.rowSpan) →ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan) :=
  P.rowSpan.liftQ (Q.rowSpan.mkQ ∘ₗ vecMulLeftLinear T) <| by
    rw [rowSpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine (mem_rowSpan_iff_exists_vecMul Q _).mpr ⟨Smat i, ?_⟩
    ext k
    simpa [vecMulLeftLinear, Matrix.vecMul, Matrix.mul_apply, dotProduct] using
      (congrFun (congrFun hPT i) k).symm

private theorem rowCokerMapOfMatrix_mkQ {R : Type*} [Ring R] {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (T : Matrix (Fin n₁) (Fin n₂) R) (Smat : Matrix (Fin m₁) (Fin m₂) R)
    (hPT : P * T = Smat * Q) (v : Fin n₁ → R) :
    rowCokerMapOfMatrix P Q T Smat hPT (P.rowSpan.mkQ v) = Q.rowSpan.mkQ (v ᵥ* T) := by
  rfl

private theorem rowCokerMap_eq_iff_exists_homotopy {R : Type*} [Ring R] {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (T₁ T₂ : Matrix (Fin n₁) (Fin n₂) R)
    (ψ₁ ψ₂ : ((Fin n₁ → R) ⧸ P.rowSpan) →ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan))
    (h₁ : ∀ v, ψ₁ (P.rowSpan.mkQ v) = Q.rowSpan.mkQ (v ᵥ* T₁))
    (h₂ : ∀ v, ψ₂ (P.rowSpan.mkQ v) = Q.rowSpan.mkQ (v ᵥ* T₂)) :
    ψ₁ = ψ₂ ↔ ∃ H : Matrix (Fin n₁) (Fin m₂) R, T₁ - T₂ = H * Q := by
  constructor
  · intro heq
    have hrow (j : Fin n₁) : (T₁ - T₂) j ∈ Q.rowSpan := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have hsingle : (Pi.single j (1 : R)) ᵥ* (T₁ - T₂) = (T₁ - T₂) j := by
        ext k; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      have hsub : Q.rowSpan.mkQ ((Pi.single j (1 : R)) ᵥ* (T₁ - T₂)) = 0 := by
        rw [Matrix.vecMul_sub, map_sub, ← h₁, ← h₂, heq, sub_self]
      simpa [hsingle] using hsub
    choose H₀ hH₀ using fun j : Fin n₁ ↦ (mem_rowSpan_iff_exists_vecMul Q ((T₁ - T₂) j)).mp (hrow j)
    refine ⟨Matrix.of H₀, ?_⟩
    ext j k
    simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct] using (congrFun (hH₀ j) k).symm
  · rintro ⟨H, hH⟩
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨v, rfl⟩ := P.rowSpan.mkQ_surjective x
    rw [h₁ v, h₂ v, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ← Matrix.vecMul_sub, hH]
    exact (mem_rowSpan_iff_exists_vecMul Q _).mpr ⟨v ᵥ* H, Matrix.vecMul_vecMul v H Q⟩

/-- Uniqueness of an `S`-linear map between base-changed matrix cokernels: two `S`-linear maps
agree whenever they agree on the image of `rowCokerMapOfEq φ hP`. -/
theorem rowCokerMapOfEq_ext {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) R} {P' : Matrix (Fin m) (Fin n) S} (hP : P.map φ = P')
    {N : Type*} [AddCommGroup N] [Module S N]
    {ψ₁ ψ₂ : ((Fin n → S) ⧸ P'.rowSpan) →ₗ[S] N}
    (h : ∀ x : (Fin n → R) ⧸ P.rowSpan,
      ψ₁ (rowCokerMapOfEq φ hP x) = ψ₂ (rowCokerMapOfEq φ hP x)) :
    ψ₁ = ψ₂ := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨v, rfl⟩ := P'.rowSpan.mkQ_surjective y
  have hv : v = ∑ j : Fin n, v j • (fun k ↦ φ ((Pi.single j (1 : R) : Fin n → R) k)) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply, apply_ite φ]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, map_smul]
  have hj := h (P.rowSpan.mkQ (Pi.single j 1))
  rw [rowCokerMapOfEq_mkQ] at hj
  rw [hj]

/-- Functorial base change of a left `R`-linear map between finite matrix cokernels along an
arbitrary ring homomorphism `φ : R →+* S`. -/
noncomputable def rowCokerBaseChange {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {m₁ n₁ m₂ n₂ : ℕ} (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (ψ : ((Fin n₁ → R) ⧸ P.rowSpan) →ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan)) :
    ((Fin n₁ → S) ⧸ (P.map φ).rowSpan) →ₗ[S] ((Fin n₂ → S) ⧸ (Q.map φ).rowSpan) :=
  let h := exists_matrix_rep_of_rowCokerMap P Q ψ
  let T := Classical.choose h
  let hT := Classical.choose_spec h
  let Smat := Classical.choose hT
  let hPT := (Classical.choose_spec hT).1
  rowCokerMapOfMatrix (P.map φ) (Q.map φ) (T.map φ) (Smat.map φ)
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, hPT])

@[simp, grind =]
theorem rowCokerBaseChange_rowCokerMap {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {m₁ n₁ m₂ n₂ : ℕ} (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (ψ : ((Fin n₁ → R) ⧸ P.rowSpan) →ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan))
    (x : (Fin n₁ → R) ⧸ P.rowSpan) :
    rowCokerBaseChange φ P Q ψ (rowCokerMap φ P x) = rowCokerMap φ Q (ψ x) := by
  obtain ⟨v, rfl⟩ := P.rowSpan.mkQ_surjective x
  dsimp only [rowCokerBaseChange]
  set h := exists_matrix_rep_of_rowCokerMap P Q ψ
  set T := Classical.choose h
  set hT := Classical.choose_spec h
  have hψ : ∀ w, ψ (P.rowSpan.mkQ w) = Q.rowSpan.mkQ (w ᵥ* T) := (Classical.choose_spec hT).2
  rw [rowCokerMap_mkQ, rowCokerMapOfMatrix_mkQ, hψ v, rowCokerMap_mkQ]
  exact congrArg _ (funext fun k ↦ (RingHom.map_vecMul φ T v k).symm)

/-- `rowCokerBaseChange φ P Q ψ` is uniquely characterized by commuting with `rowCokerMap`. -/
theorem rowCokerBaseChange_unique {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {m₁ n₁ m₂ n₂ : ℕ} (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (ψ : ((Fin n₁ → R) ⧸ P.rowSpan) →ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan))
    (ψ' : ((Fin n₁ → S) ⧸ (P.map φ).rowSpan) →ₗ[S] ((Fin n₂ → S) ⧸ (Q.map φ).rowSpan))
    (h : ∀ x, ψ' (rowCokerMap φ P x) = rowCokerMap φ Q (ψ x)) :
    ψ' = rowCokerBaseChange φ P Q ψ :=
  rowCokerMapOfEq_ext φ rfl fun x ↦ (h x).trans (rowCokerBaseChange_rowCokerMap φ P Q ψ x).symm

@[simp]
theorem rowCokerBaseChange_id {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) R) :
    rowCokerBaseChange φ P P LinearMap.id = LinearMap.id :=
  (rowCokerBaseChange_unique φ P P LinearMap.id LinearMap.id fun _ ↦ rfl).symm

/-- `Matrix.rowCokerBaseChange` preserves composition of module homomorphisms. -/
theorem rowCokerBaseChange_comp {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (W : Matrix (Fin m₃) (Fin n₃) R)
    (ψ₁ : ((Fin n₁ → R) ⧸ P.rowSpan) →ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan))
    (ψ₂ : ((Fin n₂ → R) ⧸ Q.rowSpan) →ₗ[R] ((Fin n₃ → R) ⧸ W.rowSpan)) :
    rowCokerBaseChange φ P W (ψ₂ ∘ₗ ψ₁) =
      rowCokerBaseChange φ Q W ψ₂ ∘ₗ rowCokerBaseChange φ P Q ψ₁ :=
  (rowCokerBaseChange_unique φ P W (ψ₂ ∘ₗ ψ₁) _ fun x ↦ by simp [LinearMap.comp_apply]).symm

/-- `Matrix.rowCokerBaseChange` is functorial in the ring homomorphism `φ`. -/
theorem rowCokerBaseChange_comp_ringHom {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (φ₁ : R →+* S) (φ₂ : S →+* T) {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (ψ : ((Fin n₁ → R) ⧸ P.rowSpan) →ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan)) :
    rowCokerBaseChange (φ₂.comp φ₁) P Q ψ =
      rowCokerBaseChange φ₂ (P.map φ₁) (Q.map φ₁) (rowCokerBaseChange φ₁ P Q ψ) :=
  (rowCokerBaseChange_unique (φ₂.comp φ₁) P Q ψ _ fun x ↦ by
    have h1 : rowCokerMap (φ₂.comp φ₁) P x =
        rowCokerMap φ₂ (P.map φ₁) (rowCokerMap φ₁ P x) :=
      (rowCokerMapOfEq_comp φ₁ φ₂ rfl rfl x).symm
    have h2 : rowCokerMap (φ₂.comp φ₁) Q (ψ x) =
        rowCokerMap φ₂ (Q.map φ₁) (rowCokerMap φ₁ Q (ψ x)) :=
      (rowCokerMapOfEq_comp φ₁ φ₂ rfl rfl (ψ x)).symm
    exact (congrArg _ h1).trans
      ((rowCokerBaseChange_rowCokerMap φ₂ (P.map φ₁) (Q.map φ₁)
        (rowCokerBaseChange φ₁ P Q ψ) (rowCokerMap φ₁ P x)).trans
        ((congrArg (rowCokerMap φ₂ (Q.map φ₁))
          (rowCokerBaseChange_rowCokerMap φ₁ P Q ψ x)).trans h2.symm))).symm

/-- Functorial base change of an `R`-linear equivalence between finite matrix cokernels along
`φ : R →+* S`. -/
noncomputable def rowCokerBaseChangeEquiv {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {m₁ n₁ m₂ n₂ : ℕ} (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (e : ((Fin n₁ → R) ⧸ P.rowSpan) ≃ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan)) :
    ((Fin n₁ → S) ⧸ (P.map φ).rowSpan) ≃ₗ[S] ((Fin n₂ → S) ⧸ (Q.map φ).rowSpan) :=
  LinearEquiv.ofLinearMap
    (rowCokerBaseChange φ P Q e.toLinearMap)
    (rowCokerBaseChange φ Q P e.symm.toLinearMap)
    (by
      rw [← rowCokerBaseChange_comp]
      have hid : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun y ↦ e.apply_symm_apply y
      rw [hid, rowCokerBaseChange_id])
    (by
      rw [← rowCokerBaseChange_comp]
      have hid : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ e.symm_apply_apply x
      rw [hid, rowCokerBaseChange_id])

@[simp]
theorem rowCokerBaseChangeEquiv_toLinearMap {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {m₁ n₁ m₂ n₂ : ℕ} (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (e : ((Fin n₁ → R) ⧸ P.rowSpan) ≃ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan)) :
    (rowCokerBaseChangeEquiv φ P Q e).toLinearMap = rowCokerBaseChange φ P Q e.toLinearMap := by
  rfl

@[simp]
theorem rowCokerBaseChangeEquiv_symm_toLinearMap {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {m₁ n₁ m₂ n₂ : ℕ} (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (e : ((Fin n₁ → R) ⧸ P.rowSpan) ≃ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan)) :
    (rowCokerBaseChangeEquiv φ P Q e).symm.toLinearMap =
      rowCokerBaseChange φ Q P e.symm.toLinearMap := by
  rfl

@[simp, grind =]
theorem rowCokerBaseChangeEquiv_rowCokerMap {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {m₁ n₁ m₂ n₂ : ℕ} (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (e : ((Fin n₁ → R) ⧸ P.rowSpan) ≃ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan))
    (x : (Fin n₁ → R) ⧸ P.rowSpan) :
    rowCokerBaseChangeEquiv φ P Q e (rowCokerMap φ P x) = rowCokerMap φ Q (e x) :=
  rowCokerBaseChange_rowCokerMap φ P Q e.toLinearMap x

@[simp, grind =]
theorem rowCokerBaseChangeEquiv_symm_rowCokerMap {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {m₁ n₁ m₂ n₂ : ℕ} (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (e : ((Fin n₁ → R) ⧸ P.rowSpan) ≃ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan))
    (y : (Fin n₂ → R) ⧸ Q.rowSpan) :
    (rowCokerBaseChangeEquiv φ P Q e).symm (rowCokerMap φ Q y) = rowCokerMap φ P (e.symm y) :=
  rowCokerBaseChange_rowCokerMap φ Q P e.symm.toLinearMap y

@[simp]
theorem rowCokerBaseChangeEquiv_refl {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) R) :
    rowCokerBaseChangeEquiv φ P P (LinearEquiv.refl R _) = LinearEquiv.refl S _ := by
  ext x
  change rowCokerBaseChange φ P P LinearMap.id x = x
  rw [rowCokerBaseChange_id, LinearMap.id_apply]

end Matrix

end MatrixPresentation

/-! ### Level descent of finitely presented modules along directed colimits -/

section LevelDescent

open Matrix

private theorem rowCokerBaseChange_mkQ_of_matrix_rep {R B : Type*} [Ring R] [Ring B]
    (θ : R →+* B) {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin n₁) R) (Q : Matrix (Fin m₂) (Fin n₂) R)
    (T : Matrix (Fin n₁) (Fin n₂) R) (Smat : Matrix (Fin m₁) (Fin m₂) R)
    (hPT : P * T = Smat * Q)
    (ψ : ((Fin n₁ → R) ⧸ P.rowSpan) →ₗ[R] ((Fin n₂ → R) ⧸ Q.rowSpan))
    (hψ : ∀ v, ψ (P.rowSpan.mkQ v) = Q.rowSpan.mkQ (v ᵥ* T)) (v : Fin n₁ → B) :
    Matrix.rowCokerBaseChange θ P Q ψ ((P.map θ).rowSpan.mkQ v) =
      (Q.map θ).rowSpan.mkQ (v ᵥ* T.map θ) := by
  have hmap : Matrix.rowCokerMapOfMatrix (P.map θ) (Q.map θ) (T.map θ) (Smat.map θ)
      (by rw [← Matrix.map_mul, ← Matrix.map_mul, hPT]) =
      Matrix.rowCokerBaseChange θ P Q ψ := by
    refine Matrix.rowCokerBaseChange_unique θ P Q ψ _ fun x ↦ ?_
    obtain ⟨w, rfl⟩ := P.rowSpan.mkQ_surjective x
    rw [Matrix.rowCokerMap_mkQ, Matrix.rowCokerMapOfMatrix_mkQ, hψ w, Matrix.rowCokerMap_mkQ]
    exact congrArg _ (funext fun c ↦ (RingHom.map_vecMul θ T w c).symm)
  rw [← hmap, Matrix.rowCokerMapOfMatrix_mkQ]

private theorem matrix_map_sub_mul {R S : Type*} [Ring R] [Ring S] (θ : R →+* S)
    {m k n l : ℕ} (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R)
    (C : Matrix (Fin m) (Fin l) R) (D : Matrix (Fin l) (Fin n) R) :
    (A * B - C * D).map θ = A.map θ * B.map θ - C.map θ * D.map θ := by
  ext r c; simp [Matrix.map_apply, Matrix.mul_apply, map_sub, map_sum, map_mul]

private theorem matrix_map_mul_sub_one_sub_mul {R S : Type*} [Ring R] [Ring S] (θ : R →+* S)
    {n m k : ℕ} (A : Matrix (Fin n) (Fin k) R) (B : Matrix (Fin k) (Fin n) R)
    (H : Matrix (Fin n) (Fin m) R) (P : Matrix (Fin m) (Fin n) R) :
    (A * B - 1 - H * P).map θ = A.map θ * B.map θ - 1 - H.map θ * P.map θ := by
  ext r c
  simp [Matrix.map_apply, Matrix.mul_apply, Matrix.one_apply, map_sub, map_sum, map_mul,
    apply_ite θ]

section DirectedSystemOps

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
  {R : ι → Type*} [∀ i, Ring (R i)] {A : Type*} [Ring A]
  (f : ∀ ⦃i j⦄, i ≤ j → R i →+* R j)
  (φ : ∀ i, R i →+* A)

private theorem exists_matrix_lift_of_directedColimit [Nonempty ι]
    (hcomm : ∀ ⦃i j⦄ (h : i ≤ j) (x : R i), φ j (f h x) = φ i x)
    (hsurj : ∀ a : A, ∃ i x, φ i x = a) {m n : ℕ} (M : Matrix (Fin m) (Fin n) A) :
    ∃ (i : ι) (M₀ : Matrix (Fin m) (Fin n) (R i)), M₀.map (φ i) = M := by
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  obtain ⟨i, u, hu⟩ :=
    exists_lift_fin_of_directedColimit f φ hcomm hsurj (fun t ↦ M (e t).1 (e t).2)
  exact ⟨i, Matrix.of fun r c ↦ u (e.symm (r, c)),
    by ext r c; simpa [Matrix.map_apply] using hu (e.symm (r, c))⟩

private theorem exists_matrix_lift_ge_of_directedColimit
    (hcomm : ∀ ⦃i j⦄ (h : i ≤ j) (x : R i), φ j (f h x) = φ i x)
    (hsurj : ∀ a : A, ∃ i x, φ i x = a) (i₀ : ι) {m n : ℕ} (M : Matrix (Fin m) (Fin n) A) :
    ∃ (j : ι) (_ : i₀ ≤ j) (M₀ : Matrix (Fin m) (Fin n) (R j)), M₀.map (φ j) = M := by
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  obtain ⟨j, hi₀j, u, hu⟩ :=
    exists_lift_fin_ge_of_directedColimit f φ hcomm hsurj i₀ (fun t ↦ M (e t).1 (e t).2)
  exact ⟨j, hi₀j, Matrix.of fun r c ↦ u (e.symm (r, c)),
    by ext r c; simpa [Matrix.map_apply] using hu (e.symm (r, c))⟩

private theorem exists_matrix_zero_of_directedColimit
    (hcomp : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : R i), f hjk (f hij x) = f (hij.trans hjk) x)
    (hzero : ∀ i x, φ i x = 0 → ∃ j, ∃ h : i ≤ j, f h x = 0)
    {i₀ : ι} {m n : ℕ} (M : Matrix (Fin m) (Fin n) (R i₀)) (hM : M.map (φ i₀) = 0) :
    ∃ (j : ι) (hij : i₀ ≤ j), M.map (f hij) = 0 := by
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  obtain ⟨j, hij, hj⟩ := exists_zero_fin_of_directedColimit f hcomp φ hzero
    (fun t ↦ M (e t).1 (e t).2) (fun t ↦ by
      simpa [Matrix.map_apply] using congrFun (congrFun hM (e t).1) (e t).2)
  exact ⟨j, hij, by ext r c; simpa [Matrix.map_apply] using hj (e.symm (r, c))⟩

/-- **Object level descent for finitely presented modules**: if `A` is the directed colimit of a
directed system of (possibly noncommutative) rings `(R i)`, then every finitely presented left
`A`-module `M` is presented by the base change of a finite matrix
`P : Matrix (Fin m) (Fin n) (R i₀)` at some finite level `i₀ : ι`. -/
theorem Module.FinitePresentation.exists_matrix_presentation_of_directedColimit [Nonempty ι]
    (hcomm : ∀ ⦃i j⦄ (h : i ≤ j) (x : R i), φ j (f h x) = φ i x)
    (hsurj : ∀ a : A, ∃ i x, φ i x = a)
    {M : Type*} [AddCommGroup M] [Module A M] [Module.FinitePresentation A M] :
    ∃ (i₀ : ι) (m n : ℕ) (P : Matrix (Fin m) (Fin n) (R i₀)),
      Nonempty (((Fin n → A) ⧸ (P.map (φ i₀)).rowSpan) ≃ₗ[A] M) := by
  obtain ⟨n, m, p, g, hp, hgp⟩ := Module.FinitePresentation.exists_fin' A M
  let P_A : Matrix (Fin m) (Fin n) A := Matrix.of fun r c ↦ g (Pi.single r 1) c
  have hgv (u : Fin m → A) : g u = u ᵥ* P_A := by
    have hu : u = ∑ r : Fin m, u r • Pi.single r (1 : A) := by
      ext r'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    ext c; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, P_A]
  have hker : LinearMap.ker p = P_A.rowSpan := by
    rw [LinearMap.exact_iff.mp hgp]
    ext v
    rw [LinearMap.mem_range, Matrix.mem_rowSpan_iff_exists_vecMul]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, (hgv u).symm.trans hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, (hgv u).trans hu⟩⟩
  obtain ⟨i₀, P, hP⟩ := exists_matrix_lift_of_directedColimit f φ hcomm hsurj P_A
  exact ⟨i₀, m, n, P, ⟨Submodule.quotEquivOfEq _ _ (by rw [hP, hker]) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective p hp⟩⟩

/-- **Morphism level descent**: any `A`-linear map between the base changes to the directed colimit
`A` of two finite matrix presentations at level `i₀` descends to an `R j`-linear map at some finite
level `j ≥ i₀`. -/
theorem Matrix.exists_rowCokerBaseChange_of_directedColimit
    (hcomp : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : R i), f hjk (f hij x) = f (hij.trans hjk) x)
    (hcomm : ∀ ⦃i j⦄ (h : i ≤ j) (x : R i), φ j (f h x) = φ i x)
    (hsurj : ∀ a : A, ∃ i x, φ i x = a)
    (hzero : ∀ i x, φ i x = 0 → ∃ j, ∃ h : i ≤ j, f h x = 0)
    {i₀ : ι} {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin n₁) (R i₀)) (Q : Matrix (Fin m₂) (Fin n₂) (R i₀))
    (ψ : ((Fin n₁ → A) ⧸ (P.map (φ i₀)).rowSpan) →ₗ[A]
      ((Fin n₂ → A) ⧸ (Q.map (φ i₀)).rowSpan)) :
    ∃ (j : ι) (hij : i₀ ≤ j)
      (ψⱼ : ((Fin n₁ → R j) ⧸ (P.map (f hij)).rowSpan) →ₗ[R j]
        ((Fin n₂ → R j) ⧸ (Q.map (f hij)).rowSpan)),
      ∀ x : (Fin n₁ → R j) ⧸ (P.map (f hij)).rowSpan,
        ψ (Matrix.rowCokerMapOfEq (φ j) (by ext r c; exact hcomm hij (P r c)) x) =
          Matrix.rowCokerMapOfEq (φ j) (by ext r c; exact hcomm hij (Q r c)) (ψⱼ x) := by
  obtain ⟨T_A, S_A, hPT_A, hψ_A⟩ :=
    Matrix.exists_matrix_rep_of_rowCokerMap (P.map (φ i₀)) (Q.map (φ i₀)) ψ
  obtain ⟨j₁, hij₁, T₁, hT₁⟩ := exists_matrix_lift_ge_of_directedColimit f φ hcomm hsurj i₀ T_A
  obtain ⟨j₂, hj₁j₂, S₂, hS₂⟩ := exists_matrix_lift_ge_of_directedColimit f φ hcomm hsurj j₁ S_A
  let T₂ := T₁.map (f hj₁j₂)
  have hT₂ : T₂.map (φ j₂) = T_A := by rw [← hT₁]; ext r c; exact hcomm hj₁j₂ (T₁ r c)
  have hP₂ : (P.map (f (hij₁.trans hj₁j₂))).map (φ j₂) = P.map (φ i₀) := by
    ext r c; exact hcomm (hij₁.trans hj₁j₂) (P r c)
  have hQ₂ : (Q.map (f (hij₁.trans hj₁j₂))).map (φ j₂) = Q.map (φ i₀) := by
    ext r c; exact hcomm (hij₁.trans hj₁j₂) (Q r c)
  let D := P.map (f (hij₁.trans hj₁j₂)) * T₂ - S₂ * Q.map (f (hij₁.trans hj₁j₂))
  have hD : D.map (φ j₂) = 0 := by
    rw [matrix_map_sub_mul, hP₂, hT₂, hS₂, hQ₂, hPT_A, sub_self]
  obtain ⟨j, hj₂j, hjD⟩ := exists_matrix_zero_of_directedColimit f φ hcomp hzero D hD
  let hij : i₀ ≤ j := (hij₁.trans hj₁j₂).trans hj₂j
  let T := T₂.map (f hj₂j)
  let Smat := S₂.map (f hj₂j)
  have hPT : P.map (f hij) * T = Smat * Q.map (f hij) := by
    rw [matrix_map_sub_mul] at hjD
    have hPcomp : (P.map (f (hij₁.trans hj₁j₂))).map (f hj₂j) = P.map (f hij) := by
      ext r c; exact hcomp (hij₁.trans hj₁j₂) hj₂j (P r c)
    have hQcomp : (Q.map (f (hij₁.trans hj₁j₂))).map (f hj₂j) = Q.map (f hij) := by
      ext r c; exact hcomp (hij₁.trans hj₁j₂) hj₂j (Q r c)
    rw [hPcomp, hQcomp] at hjD
    exact sub_eq_zero.mp hjD
  refine ⟨j, hij, Matrix.rowCokerMapOfMatrix (P.map (f hij)) (Q.map (f hij)) T Smat hPT, fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (P.map (f hij)).rowSpan.mkQ_surjective x
  rw [Matrix.rowCokerMapOfEq_mkQ, Matrix.rowCokerMapOfMatrix_mkQ, Matrix.rowCokerMapOfEq_mkQ, hψ_A]
  have hT_eq : T.map (φ j) = T_A := by rw [← hT₂]; ext r c; exact hcomm hj₂j (T₂ r c)
  exact congrArg _ (funext fun k ↦ by rw [← hT_eq]; exact (RingHom.map_vecMul (φ j) T v k).symm)

/-- **Equality level descent**: if two `R i₀`-linear maps between finite matrix cokernels at level
`i₀` induce the same `A`-linear map after base change to the directed colimit `A`, then their base
changes already agree at some finite level `k ≥ i₀`. -/
theorem Matrix.exists_rowCokerBaseChange_eq_of_directedColimit
    (hcomp : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : R i), f hjk (f hij x) = f (hij.trans hjk) x)
    (hcomm : ∀ ⦃i j⦄ (h : i ≤ j) (x : R i), φ j (f h x) = φ i x)
    (hsurj : ∀ a : A, ∃ i x, φ i x = a)
    (hzero : ∀ i x, φ i x = 0 → ∃ j, ∃ h : i ≤ j, f h x = 0)
    {i₀ : ι} {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin n₁) (R i₀)) (Q : Matrix (Fin m₂) (Fin n₂) (R i₀))
    (ψ₁ ψ₂ : ((Fin n₁ → R i₀) ⧸ P.rowSpan) →ₗ[R i₀] ((Fin n₂ → R i₀) ⧸ Q.rowSpan))
    (heq : Matrix.rowCokerBaseChange (φ i₀) P Q ψ₁ =
      Matrix.rowCokerBaseChange (φ i₀) P Q ψ₂) :
    ∃ (k : ι) (hik : i₀ ≤ k),
      Matrix.rowCokerBaseChange (f hik) P Q ψ₁ = Matrix.rowCokerBaseChange (f hik) P Q ψ₂ := by
  obtain ⟨T₁, S₁, hPT₁, hψ₁⟩ := Matrix.exists_matrix_rep_of_rowCokerMap P Q ψ₁
  obtain ⟨T₂, S₂, hPT₂, hψ₂⟩ := Matrix.exists_matrix_rep_of_rowCokerMap P Q ψ₂
  obtain ⟨H_A, hH_A⟩ :=
    (Matrix.rowCokerMap_eq_iff_exists_homotopy (P.map (φ i₀)) (Q.map (φ i₀))
      (T₁.map (φ i₀)) (T₂.map (φ i₀))
      (Matrix.rowCokerBaseChange (φ i₀) P Q ψ₁) (Matrix.rowCokerBaseChange (φ i₀) P Q ψ₂)
      (rowCokerBaseChange_mkQ_of_matrix_rep (φ i₀) P Q T₁ S₁ hPT₁ ψ₁ hψ₁)
      (rowCokerBaseChange_mkQ_of_matrix_rep (φ i₀) P Q T₂ S₂ hPT₂ ψ₂ hψ₂)).mp heq
  obtain ⟨j, hij, Hⱼ, hHⱼ⟩ := exists_matrix_lift_ge_of_directedColimit f φ hcomm hsurj i₀ H_A
  let D : Matrix (Fin n₁) (Fin n₂) (R j) :=
    T₁.map (f hij) - T₂.map (f hij) - Hⱼ * Q.map (f hij)
  have hD : D.map (φ j) = 0 := by
    have hDmap : D.map (φ j) = T₁.map (φ i₀) - T₂.map (φ i₀) - H_A * Q.map (φ i₀) := by
      rw [← hHⱼ]; ext r c
      simp [D, Matrix.map_apply, Matrix.mul_apply, map_sub, map_sum, map_mul, hcomm hij]
    rw [hDmap, hH_A, sub_self]
  obtain ⟨k, hjk, hkD⟩ := exists_matrix_zero_of_directedColimit f φ hcomp hzero D hD
  let hik : i₀ ≤ k := hij.trans hjk
  refine ⟨k, hik, (Matrix.rowCokerMap_eq_iff_exists_homotopy (P.map (f hik)) (Q.map (f hik))
    (T₁.map (f hik)) (T₂.map (f hik))
    (Matrix.rowCokerBaseChange (f hik) P Q ψ₁) (Matrix.rowCokerBaseChange (f hik) P Q ψ₂)
    (rowCokerBaseChange_mkQ_of_matrix_rep (f hik) P Q T₁ S₁ hPT₁ ψ₁ hψ₁)
    (rowCokerBaseChange_mkQ_of_matrix_rep (f hik) P Q T₂ S₂ hPT₂ ψ₂ hψ₂)).mpr ⟨Hⱼ.map (f hjk), ?_⟩⟩
  have hDmap : D.map (f hjk) =
      T₁.map (f hik) - T₂.map (f hik) - Hⱼ.map (f hjk) * Q.map (f hik) := by
    ext r c
    simp [D, Matrix.map_apply, Matrix.mul_apply, map_sub, map_sum, map_mul, hcomp hij hjk]
  exact sub_eq_zero.mp (hDmap ▸ hkD)

/-- **Isomorphism level descent**: any `A`-linear equivalence between the base changes to the
directed colimit `A` of two finite matrix presentations at level `i₀` descends to an `R k`-linear
equivalence at some finite level `k ≥ i₀`. -/
theorem Matrix.exists_rowCokerBaseChangeEquiv_of_directedColimit
    (hcomp : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : R i), f hjk (f hij x) = f (hij.trans hjk) x)
    (hcomm : ∀ ⦃i j⦄ (h : i ≤ j) (x : R i), φ j (f h x) = φ i x)
    (hsurj : ∀ a : A, ∃ i x, φ i x = a)
    (hzero : ∀ i x, φ i x = 0 → ∃ j, ∃ h : i ≤ j, f h x = 0)
    {i₀ : ι} {m₁ n₁ m₂ n₂ : ℕ}
    (P : Matrix (Fin m₁) (Fin n₁) (R i₀)) (Q : Matrix (Fin m₂) (Fin n₂) (R i₀))
    (e : ((Fin n₁ → A) ⧸ (P.map (φ i₀)).rowSpan) ≃ₗ[A]
      ((Fin n₂ → A) ⧸ (Q.map (φ i₀)).rowSpan)) :
    ∃ (k : ι) (hik : i₀ ≤ k)
      (eₖ : ((Fin n₁ → R k) ⧸ (P.map (f hik)).rowSpan) ≃ₗ[R k]
        ((Fin n₂ → R k) ⧸ (Q.map (f hik)).rowSpan)),
      ∀ x : (Fin n₁ → R k) ⧸ (P.map (f hik)).rowSpan,
        e (Matrix.rowCokerMapOfEq (φ k) (by ext r c; exact hcomm hik (P r c)) x) =
          Matrix.rowCokerMapOfEq (φ k) (by ext r c; exact hcomm hik (Q r c)) (eₖ x) := by
  let P_A := P.map (φ i₀); let Q_A := Q.map (φ i₀)
  obtain ⟨T_A, S_A, hPT_A, he_A⟩ := Matrix.exists_matrix_rep_of_rowCokerMap P_A Q_A e.toLinearMap
  obtain ⟨U_A, V_A, hQU_A, hes_A⟩ :=
    Matrix.exists_matrix_rep_of_rowCokerMap Q_A P_A e.symm.toLinearMap
  obtain ⟨H₁_A, hH₁_A⟩ := (Matrix.rowCokerMap_eq_iff_exists_homotopy P_A P_A (T_A * U_A) 1
    (e.symm.toLinearMap ∘ₗ e.toLinearMap) LinearMap.id
    (fun v ↦ by rw [LinearMap.comp_apply, he_A, hes_A, Matrix.vecMul_vecMul])
    (fun v ↦ by simp [Matrix.vecMul_one])).mp (LinearMap.ext fun x ↦ e.symm_apply_apply x)
  obtain ⟨H₂_A, hH₂_A⟩ := (Matrix.rowCokerMap_eq_iff_exists_homotopy Q_A Q_A (U_A * T_A) 1
    (e.toLinearMap ∘ₗ e.symm.toLinearMap) LinearMap.id
    (fun v ↦ by rw [LinearMap.comp_apply, hes_A, he_A, Matrix.vecMul_vecMul])
    (fun v ↦ by simp [Matrix.vecMul_one])).mp (LinearMap.ext fun y ↦ e.apply_symm_apply y)
  -- Lift all six witnessing matrices sequentially to a single finite level `j ≥ i₀`.
  obtain ⟨j₁, h01, T₁, hT₁⟩ := exists_matrix_lift_ge_of_directedColimit f φ hcomm hsurj i₀ T_A
  obtain ⟨j₂, h12, S₂, hS₂⟩ := exists_matrix_lift_ge_of_directedColimit f φ hcomm hsurj j₁ S_A
  obtain ⟨j₃, h23, U₃, hU₃⟩ := exists_matrix_lift_ge_of_directedColimit f φ hcomm hsurj j₂ U_A
  obtain ⟨j₄, h34, V₄, hV₄⟩ := exists_matrix_lift_ge_of_directedColimit f φ hcomm hsurj j₃ V_A
  obtain ⟨j₅, h45, H₁₅, hH₁₅⟩ := exists_matrix_lift_ge_of_directedColimit f φ hcomm hsurj j₄ H₁_A
  obtain ⟨j, h5j, H₂ⱼ, hH₂ⱼ⟩ := exists_matrix_lift_ge_of_directedColimit f φ hcomm hsurj j₅ H₂_A
  let h1j : j₁ ≤ j := (((h12.trans h23).trans h34).trans h45).trans h5j
  let h2j : j₂ ≤ j := ((h23.trans h34).trans h45).trans h5j
  let h3j : j₃ ≤ j := (h34.trans h45).trans h5j
  let h4j : j₄ ≤ j := h45.trans h5j
  let hij : i₀ ≤ j := h01.trans h1j
  let Tⱼ := T₁.map (f h1j); let Sⱼ := S₂.map (f h2j); let Uⱼ := U₃.map (f h3j)
  let Vⱼ := V₄.map (f h4j); let H₁ⱼ := H₁₅.map (f h5j)
  let Pⱼ := P.map (f hij); let Qⱼ := Q.map (f hij)
  have hTⱼ : Tⱼ.map (φ j) = T_A := by rw [← hT₁]; ext r c; exact hcomm h1j (T₁ r c)
  have hSⱼ : Sⱼ.map (φ j) = S_A := by rw [← hS₂]; ext r c; exact hcomm h2j (S₂ r c)
  have hUⱼ : Uⱼ.map (φ j) = U_A := by rw [← hU₃]; ext r c; exact hcomm h3j (U₃ r c)
  have hVⱼ : Vⱼ.map (φ j) = V_A := by rw [← hV₄]; ext r c; exact hcomm h4j (V₄ r c)
  have hH₁ⱼ : H₁ⱼ.map (φ j) = H₁_A := by rw [← hH₁₅]; ext r c; exact hcomm h5j (H₁₅ r c)
  have hPⱼ : Pⱼ.map (φ j) = P_A := by ext r c; exact hcomm hij (P r c)
  have hQⱼ : Qⱼ.map (φ j) = Q_A := by ext r c; exact hcomm hij (Q r c)
  -- Push all four defining matrix relations to a common level `k ≥ j`.
  let D₁ := Pⱼ * Tⱼ - Sⱼ * Qⱼ; let D₂ := Qⱼ * Uⱼ - Vⱼ * Pⱼ
  let D₃ := Tⱼ * Uⱼ - 1 - H₁ⱼ * Pⱼ; let D₄ := Uⱼ * Tⱼ - 1 - H₂ⱼ * Qⱼ
  obtain ⟨k₁, hjk₁, hk₁⟩ := exists_matrix_zero_of_directedColimit f φ hcomp hzero D₁
    (by rw [matrix_map_sub_mul, hPⱼ, hTⱼ, hSⱼ, hQⱼ, hPT_A, sub_self])
  obtain ⟨k₂, hjk₂, hk₂⟩ := exists_matrix_zero_of_directedColimit f φ hcomp hzero D₂
    (by rw [matrix_map_sub_mul, hQⱼ, hUⱼ, hVⱼ, hPⱼ, hQU_A, sub_self])
  obtain ⟨k₃, hjk₃, hk₃⟩ := exists_matrix_zero_of_directedColimit f φ hcomp hzero D₃
    (by rw [matrix_map_mul_sub_one_sub_mul, hTⱼ, hUⱼ, hH₁ⱼ, hPⱼ, hH₁_A, sub_self])
  obtain ⟨k₄, hjk₄, hk₄⟩ := exists_matrix_zero_of_directedColimit f φ hcomp hzero D₄
    (by rw [matrix_map_mul_sub_one_sub_mul, hUⱼ, hTⱼ, hH₂ⱼ, hQⱼ, hH₂_A, sub_self])
  obtain ⟨k₁₂, hk₁k₁₂, hk₂k₁₂⟩ := exists_ge_ge k₁ k₂
  obtain ⟨k₃₄, hk₃k₃₄, hk₄k₃₄⟩ := exists_ge_ge k₃ k₄
  obtain ⟨k, hk₁₂k, hk₃₄k⟩ := exists_ge_ge k₁₂ k₃₄
  let hjk : j ≤ k := (hjk₁.trans hk₁k₁₂).trans hk₁₂k
  let hik : i₀ ≤ k := hij.trans hjk
  have hpush {m n : ℕ} (D : Matrix (Fin m) (Fin n) (R j)) {k' : ι} (hjk' : j ≤ k')
      (hk'k : k' ≤ k) (hDz : D.map (f hjk') = 0) : D.map (f hjk) = 0 := by
    ext r c
    have hz : f hjk' (D r c) = 0 := by simpa [Matrix.map_apply] using congrFun (congrFun hDz r) c
    simp [Matrix.map_apply, ← hcomp hjk' hk'k (D r c), hz]
  have hPₖ : Pⱼ.map (f hjk) = P.map (f hik) := by ext r c; exact hcomp hij hjk (P r c)
  have hQₖ : Qⱼ.map (f hjk) = Q.map (f hik) := by ext r c; exact hcomp hij hjk (Q r c)
  let Tₖ := Tⱼ.map (f hjk); let Sₖ := Sⱼ.map (f hjk); let Uₖ := Uⱼ.map (f hjk)
  let Vₖ := Vⱼ.map (f hjk); let H₁ₖ := H₁ⱼ.map (f hjk); let H₂ₖ := H₂ⱼ.map (f hjk)
  have hPTₖ : P.map (f hik) * Tₖ = Sₖ * Q.map (f hik) := by
    have h := hpush D₁ hjk₁ (hk₁k₁₂.trans hk₁₂k) hk₁
    rw [matrix_map_sub_mul, hPₖ, hQₖ] at h; exact sub_eq_zero.mp h
  have hQUₖ : Q.map (f hik) * Uₖ = Vₖ * P.map (f hik) := by
    have h := hpush D₂ hjk₂ (hk₂k₁₂.trans hk₁₂k) hk₂
    rw [matrix_map_sub_mul, hPₖ, hQₖ] at h; exact sub_eq_zero.mp h
  have hTUₖ : Tₖ * Uₖ - 1 = H₁ₖ * P.map (f hik) := by
    have h := hpush D₃ hjk₃ (hk₃k₃₄.trans hk₃₄k) hk₃
    rw [matrix_map_mul_sub_one_sub_mul, hPₖ] at h; exact sub_eq_zero.mp h
  have hUTₖ : Uₖ * Tₖ - 1 = H₂ₖ * Q.map (f hik) := by
    have h := hpush D₄ hjk₄ (hk₄k₃₄.trans hk₃₄k) hk₄
    rw [matrix_map_mul_sub_one_sub_mul, hQₖ] at h; exact sub_eq_zero.mp h
  let uₖ := Matrix.rowCokerMapOfMatrix (P.map (f hik)) (Q.map (f hik)) Tₖ Sₖ hPTₖ
  let vₖ := Matrix.rowCokerMapOfMatrix (Q.map (f hik)) (P.map (f hik)) Uₖ Vₖ hQUₖ
  have huv : uₖ ∘ₗ vₖ = LinearMap.id :=
    (Matrix.rowCokerMap_eq_iff_exists_homotopy (Q.map (f hik)) (Q.map (f hik)) (Uₖ * Tₖ) 1
      (uₖ ∘ₗ vₖ) LinearMap.id
      (fun v ↦ by rw [LinearMap.comp_apply, Matrix.rowCokerMapOfMatrix_mkQ,
        Matrix.rowCokerMapOfMatrix_mkQ, Matrix.vecMul_vecMul])
      (fun v ↦ by simp [Matrix.vecMul_one])).mpr ⟨H₂ₖ, hUTₖ⟩
  have hvu : vₖ ∘ₗ uₖ = LinearMap.id :=
    (Matrix.rowCokerMap_eq_iff_exists_homotopy (P.map (f hik)) (P.map (f hik)) (Tₖ * Uₖ) 1
      (vₖ ∘ₗ uₖ) LinearMap.id
      (fun v ↦ by rw [LinearMap.comp_apply, Matrix.rowCokerMapOfMatrix_mkQ,
        Matrix.rowCokerMapOfMatrix_mkQ, Matrix.vecMul_vecMul])
      (fun v ↦ by simp [Matrix.vecMul_one])).mpr ⟨H₁ₖ, hTUₖ⟩
  refine ⟨k, hik, LinearEquiv.ofLinearMap uₖ vₖ huv hvu, fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (P.map (f hik)).rowSpan.mkQ_surjective x
  change e (Matrix.rowCokerMapOfEq (φ k) _ ((P.map (f hik)).rowSpan.mkQ v)) =
    Matrix.rowCokerMapOfEq (φ k) _ (uₖ ((P.map (f hik)).rowSpan.mkQ v))
  rw [Matrix.rowCokerMapOfEq_mkQ, Matrix.rowCokerMapOfMatrix_mkQ, Matrix.rowCokerMapOfEq_mkQ]
  have hTₖ : Tₖ.map (φ k) = T_A := by rw [← hTⱼ]; ext r c'; exact hcomm hjk (Tⱼ r c')
  exact (he_A (fun c ↦ φ k (v c))).trans <| congrArg _ <| funext fun c ↦ by
    rw [← hTₖ]; exact (RingHom.map_vecMul (φ k) Tₖ v c).symm

end DirectedSystemOps

/-- **Object level descent along a directed subring union**: if `⨆ i, S i = ⊤` for a directed
monotone family of subrings `S : ι → Subring A`, then every finitely presented left `A`-module `M`
descends to a finite matrix presentation over `S i₀` for some `i₀ : ι`. -/
theorem Module.FinitePresentation.exists_matrix_presentation_of_iSup_subring_eq_top
    {ι A : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] [Ring A]
    (S : ι → Subring A) (hS : Monotone S) (htop : ⨆ i, S i = ⊤)
    {M : Type*} [AddCommGroup M] [Module A M] [Module.FinitePresentation A M] :
    ∃ (i₀ : ι) (m n : ℕ) (P : Matrix (Fin m) (Fin n) (S i₀)),
      Nonempty (((Fin n → A) ⧸ (P.map (S i₀).subtype).rowSpan) ≃ₗ[A] M) :=
  Module.FinitePresentation.exists_matrix_presentation_of_directedColimit
    (R := fun i ↦ S i) (fun {i j} h ↦ Subring.inclusion (hS h)) (fun i ↦ (S i).subtype)
    (fun {_ _} _ _ ↦ rfl) (fun a ↦ by
      obtain ⟨i, hi⟩ :=
        (Subring.mem_iSup_of_directed hS.directed_le).mp (htop ▸ trivial : a ∈ ⨆ i, S i)
      exact ⟨i, ⟨a, hi⟩, rfl⟩)

end LevelDescent

/-! ### Noncommutative finite-presentation and coherence transfer -/

section NoncommutativeTransfer

variable {R S M : Type*} [Ring R] [Ring S] [Module R S] [IsScalarTower R S S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- **Noncommutative transitivity of finite presentation**: if `S` is finitely presented as a left
`R`-module and `M` is finitely presented as a left `S`-module, then `M` is finitely presented as a
left `R`-module. -/
theorem Module.FinitePresentation.trans_ring [Module.FinitePresentation R S]
    [Module.FinitePresentation S M] :
    Module.FinitePresentation R M := by
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin S M
  let p : (Fin n → S) →ₗ[R] M := (e.symm.toLinearMap ∘ₗ K.mkQ).restrictScalars R
  refine Module.finitePresentation_of_surjective p (fun m ↦ ?_) ?_
  · obtain ⟨a, ha⟩ := K.mkQ_surjective (e m)
    exact ⟨a, by simp [p, ha]⟩
  · have : Module.Finite S (LinearMap.ker (e.symm.toLinearMap ∘ₗ K.mkQ)) :=
      Module.Finite.iff_fg.mpr (by simpa using hK)
    have : Module.Finite R (LinearMap.ker (e.symm.toLinearMap ∘ₗ K.mkQ)) :=
      Module.Finite.trans S _
    rw [← Module.Finite.iff_fg, LinearMap.ker_restrictScalars]
    let eKer := (LinearMap.ker (e.symm.toLinearMap ∘ₗ K.mkQ)).restrictScalarsEquiv R
    exact Module.Finite.equiv (eKer.restrictScalars R).symm

/-- Over a ring extension where `S` is finitely presented as a left `R`-module, a left `S`-module
`M` is finitely presented over `S` if and only if it is finitely presented over `R`. -/
theorem Module.finitePresentation_iff_of_ring_finitePresentation [Module.FinitePresentation R S] :
    Module.FinitePresentation S M ↔ Module.FinitePresentation R M :=
  ⟨fun _ ↦ Module.FinitePresentation.trans_ring (S := S),
    fun _ ↦ Module.FinitePresentation.of_restrictScalars_finitePresentation R S M⟩

/-- Over a ring extension where `S` is finitely generated and free as a left `R`-module, a left
`S`-module `M` is finitely presented over `S` if and only if it is finitely presented over `R`. -/
theorem Module.finitePresentation_iff_of_free_finite [Module.Free R S] [Module.Finite R S] :
    Module.FinitePresentation S M ↔ Module.FinitePresentation R M := by
  have : Module.FinitePresentation R S := Module.finitePresentation_of_projective R S
  exact Module.finitePresentation_iff_of_ring_finitePresentation

/-- If `S` is finite as a left `R`-module and `M` is coherent as a left `R`-module, then `M` is
coherent as a left `S`-module. -/
theorem Module.IsCoherent.of_restrictScalars_finite [Module.Finite R S]
    [hM : Module.IsCoherent R M] :
    Module.IsCoherent S M := by
  have : Module.Finite S M := Module.Finite.of_restrictScalars_finite R S M
  refine ⟨fun K hK ↦ ?_⟩
  have : Module.Finite S K := Module.Finite.iff_fg.mpr hK
  have : Module.Finite R K := Module.Finite.trans S K
  have hKR : (K.restrictScalars R).FG :=
    Module.Finite.iff_fg.mp <|
      Module.Finite.equiv ((K.restrictScalarsEquiv R).restrictScalars R).symm
  have : Module.FinitePresentation R (K.restrictScalars R) := hM.finitePresentation_of_fg hKR
  have : Module.FinitePresentation R K := .of_equiv ((K.restrictScalarsEquiv R).restrictScalars R)
  exact Module.FinitePresentation.of_restrictScalars_finitePresentation R S K

end NoncommutativeTransfer

section NoncommutativeRingTransfer

variable {R S : Type*} [Ring R] [Ring S] [Module R S] [IsScalarTower R S S]

/-- If `R` is a left coherent ring and `S` is finitely presented as a left `R`-module, then `S` is
a left coherent ring. -/
theorem TauCeti.IsCoherentRing.of_finitePresentation_left [TauCeti.IsCoherentRing R]
    [Module.FinitePresentation R S] :
    TauCeti.IsCoherentRing S := by
  have : Module.IsCoherent R S := TauCeti.IsCoherentRing.isCoherent_of_finitePresentation
  exact TauCeti.isCoherentRing_iff.mpr (Module.IsCoherent.of_restrictScalars_finite (R := R))

/-- If `R` is a left coherent ring and `S` is finitely generated and free as a left `R`-module, then
`S` is a left coherent ring. -/
theorem TauCeti.IsCoherentRing.of_free_finite_left [TauCeti.IsCoherentRing R]
    [Module.Free R S] [Module.Finite R S] :
    TauCeti.IsCoherentRing S := by
  have : Module.FinitePresentation R S := Module.finitePresentation_of_projective R S
  exact TauCeti.IsCoherentRing.of_finitePresentation_left (R := R)

end NoncommutativeRingTransfer

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness for `RingHom.IsRightFlat`: the canonical inclusion `ℤ →+* ℚ` is right flat. -/
theorem RingHom.isRightFlat_intCast_rat : (Int.castRingHom ℚ).IsRightFlat := by
  have heq : Int.castRingHom ℚ = algebraMap ℤ ℚ := rfl
  rw [heq, RingHom.isRightFlat_algebraMap_iff_flat]
  exact IsLocalization.flat ℚ (nonZeroDivisors ℤ)

/-- Negative witness for `RingHom.IsRightFlat`: for every `n > 1`, the quotient map
`Int.castRingHom (ZMod n) : ℤ →+* ZMod n` is not right flat, as the relation `1 * (n : ZMod n) = 0`
cannot be lifted to `ℤ`-relations on `n`. -/
theorem RingHom.not_isRightFlat_intCast_zmod {n : ℕ} (hn : 1 < n) :
    ¬ (Int.castRingHom (ZMod n)).IsRightFlat := by
  intro hflat
  have : NeZero n := ⟨by omega⟩
  have hrel : ∑ _k : Fin 1, (1 : ZMod n) * Int.castRingHom (ZMod n) (n : ℤ) = 0 := by simp
  obtain ⟨m, c, r, h1, hr⟩ := hflat 1 (fun _ ↦ (n : ℤ)) (fun _ ↦ (1 : ZMod n)) hrel
  have hr0 (l : Fin m) : r l 0 = 0 := by
    have hmul : r l 0 * (n : ℤ) = 0 := by simpa using hr l
    exact (mul_eq_zero.mp hmul).resolve_right (by omega)
  have h10 : (1 : ZMod n) = 0 := by
    have h0 := h1 0
    simp only [hr0, map_zero, mul_zero, Finset.sum_const_zero] at h0
    exact h0
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  exact one_ne_zero h10

/-- Negative witness for `RingHom.IsRightFlat` at `ZMod 2`: `ℤ →+* ZMod 2` is not right flat. -/
theorem RingHom.not_isRightFlat_intCast_zmod_two :
    ¬ (Int.castRingHom (ZMod 2)).IsRightFlat :=
  RingHom.not_isRightFlat_intCast_zmod (by omega)

/-- Positive witness for directed-union coherence: `MvPolynomial ℕ ℤ` is coherent (yet not
Noetherian), proved directly by realizing it as the flat directed union of the Noetherian
finite-variable polynomial subrings `MvPolynomial (Fin n) ℤ`. -/
theorem TauCeti.isCoherentRing_mvPolynomial_nat_int_via_directLimit :
    TauCeti.IsCoherentRing (MvPolynomial ℕ ℤ) ∧ ¬ IsNoetherianRing (MvPolynomial ℕ ℤ) := by
  refine ⟨?_, fun h ↦
    not_infinite_iff_finite.mpr (MvPolynomial.isNoetherianRing_iff.mp h).2 inferInstance⟩
  let ιMap (n : ℕ) : MvPolynomial (Fin n) ℤ →+* MvPolynomial ℕ ℤ :=
    (MvPolynomial.rename (Fin.val : Fin n → ℕ) :
      MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ).toRingHom
  let S : ℕ → Subring (MvPolynomial ℕ ℤ) := fun n ↦ (ιMap n).range
  have hι_inj (n : ℕ) : Function.Injective (ιMap n) :=
    MvPolynomial.rename_injective (Fin.val : Fin n → ℕ) Fin.val_injective
  have hS_mono : Monotone S := by
    intro m n hmn p hp
    rcases hp with ⟨q, rfl⟩
    refine ⟨MvPolynomial.rename (Fin.castLE hmn) q, ?_⟩
    simp [ιMap, MvPolynomial.rename_rename, Function.comp_def]
  have hS_top : ⨆ n, S n = ⊤ := by
    rw [eq_top_iff]
    intro p _
    let n : ℕ := p.vars.sup id + 1
    have hvars : ↑p.vars ⊆ Set.range (Fin.val : Fin n → ℕ) := fun k hk ↦
      ⟨⟨k, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩, rfl⟩
    obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range p
      (Fin.val : Fin n → ℕ) Fin.val_injective hvars
    exact le_iSup S n ⟨q, hq⟩
  let e (n : ℕ) : MvPolynomial (Fin n) ℤ ≃+* S n :=
    RingEquiv.ofBijective ((ιMap n).rangeRestrict)
      ⟨fun x y hxy ↦ hι_inj n (congrArg Subtype.val hxy), (ιMap n).rangeRestrict_surjective⟩
  have _ (n : ℕ) : TauCeti.IsCoherentRing (S n) :=
    (RingEquiv.isCoherentRing_iff (e n)).mp inferInstance
  have hflat : ∀ ⦃m n : ℕ⦄ (h : m ≤ n), (Subring.inclusion (hS_mono h)).IsRightFlat := by
    intro m n hmn
    have hcomm :
        (Subring.inclusion (hS_mono hmn)).comp (e m).toRingHom =
          (e n).toRingHom.comp
            (MvPolynomial.rename (Fin.castLE hmn) :
              MvPolynomial (Fin m) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom := by
      refine RingHom.ext fun q ↦ Subtype.ext ?_
      change ιMap m q = ιMap n (MvPolynomial.rename (Fin.castLE hmn) q)
      simp [ιMap, MvPolynomial.rename_rename, Function.comp_def]
    rw [← RingHom.isRightFlat_comp_ringEquiv_iff (e m), hcomm,
      RingHom.isRightFlat_ringEquiv_comp_iff (e n), RingHom.isRightFlat_iff_flat]
    exact MvPolynomial.flat_rename (Fin.castLE_injective hmn)
  exact TauCeti.IsCoherentRing.of_iSup_subring_eq_top S hS_mono hS_top hflat

end Witnesses
