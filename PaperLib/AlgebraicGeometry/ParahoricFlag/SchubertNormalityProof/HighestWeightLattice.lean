module

public import PaperLib.RepresentationTheory.Lie.IntegrableHighestWeight
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Serre
public import TauCeti.Algebra.Module.IntegralOrbit

import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.FreeAlgebra
import TauCeti.Algebra.Lie.Sl2.Straightening
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.LinearAlgebra.Eigenspace.Binomial
import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Universal Enveloping Representation and Kostant Integral Lattice for `hwtSpace A`

This module equips the integrable highest-weight `Matrix.ToLieAlgebra ℚ A`-module `hwtSpace A`
of highest weight $\rho$ (constructed in `IntegrableHighestWeight`) with its universal enveloping
algebra representation `hwtRep` and its `TauCeti.serreKostantForm A`-stable integral lattice
`hwtLattice`, proving Steinberg spanning, finite freeness of every graded piece `hwtLatticeDeg`,
global freeness of `hwtLattice`, and the degree-`0` isomorphism `hwtLatticeDegZeroEquiv`.

## Main declarations

* `AlgebraicGeometry.Parahoric.serreLoweringWord`: lowering divided-power words in `U(L)`.
* `AlgebraicGeometry.Parahoric.hwtLieHom`, `AlgebraicGeometry.Parahoric.hwtRep`: Lie algebra and
  universal enveloping algebra representations on `hwtSpace A`.
* `AlgebraicGeometry.Parahoric.hwtLattice`,
  `AlgebraicGeometry.Parahoric.hwtLattice_eq_span_loweringWord`,
  `AlgebraicGeometry.Parahoric.span_rat_hwtLattice_eq_top`: the Kostant-stable integral lattice.
* `AlgebraicGeometry.Parahoric.hwtLatticeDeg`,
  `AlgebraicGeometry.Parahoric.isInternal_hwtLatticeDeg`,
  `AlgebraicGeometry.Parahoric.instFiniteHwtLatticeDeg`,
  `AlgebraicGeometry.Parahoric.instFreeHwtLatticeDeg`,
  `AlgebraicGeometry.Parahoric.instFreeHwtLattice`,
  `AlgebraicGeometry.Parahoric.hwtLatticeDegZeroEquiv`: graded decomposition into finite free
  `ℤ`-modules and degree-`0` isomorphism.
-/

public section

namespace AlgebraicGeometry.Parahoric

open TauCeti PaperLib.LieModule

universe u

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat

section LatticeHelpers

variable {B : Type u}

private abbrev T (B : Type u) := FreeAlgebra ℚ B

private noncomputable def monom (w : List B) : T B :=
  (w.map (FreeAlgebra.ι ℚ)).prod

private theorem monom_cons (i : B) (w : List B) :
    monom (i :: w) = FreeAlgebra.ι ℚ i * monom w := by simp [monom]

private theorem freeBasis_apply_eq (w : FreeMonoid B) :
    FreeAlgebra.basisFreeMonoid ℚ B w = monom w.toList :=
  TauCeti.basisFreeMonoid_apply ℚ B w

private noncomputable def loweringWordDeg (l : List (B × ℕ)) : B →₀ ℕ :=
  (l.map fun p ↦ Finsupp.single p.1 p.2).sum

private theorem loweringWordDeg_cons (p : B × ℕ) (l : List (B × ℕ)) :
    loweringWordDeg (p :: l) = Finsupp.single p.1 p.2 + loweringWordDeg l := by
  simp [loweringWordDeg]

private theorem loweringWordDeg_filter_ne_zero (l : List (B × ℕ)) :
    loweringWordDeg (l.filter fun p ↦ p.2 ≠ 0) = loweringWordDeg l := by
  induction l with
  | nil => rfl
  | cons p l ih => by_cases hp : p.2 = 0 <;> simp_all [loweringWordDeg_cons]

private noncomputable def wordDeg (w : List B) : B →₀ ℕ :=
  (w.map fun i ↦ Finsupp.single i 1).sum

private theorem wordDeg_cons (i : B) (w : List B) :
    wordDeg (i :: w) = Finsupp.single i 1 + wordDeg w := by
  simp [wordDeg]

private noncomputable def totDeg (β : B →₀ ℕ) : ℕ :=
  β.sum fun _ n ↦ n

private theorem totDeg_add (α β : B →₀ ℕ) : totDeg (α + β) = totDeg α + totDeg β :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem totDeg_wordDeg (w : List B) : totDeg (wordDeg w) = w.length := by
  induction w with
  | nil => simp [wordDeg, totDeg]
  | cons i w ih =>
    rw [List.length_cons, wordDeg_cons, totDeg_add, totDeg, Finsupp.sum_single_index rfl, ih,
      Nat.add_comm]

private theorem wordDeg_eq_zero_iff (w : List B) : wordDeg w = 0 ↔ w = [] := by
  constructor
  · intro h
    have hlen : w.length = 0 := by rw [← totDeg_wordDeg, h]; simp [totDeg]
    cases w with
    | nil => rfl
    | cons _ _ => simp at hlen
  · rintro rfl; simp [wordDeg]

private theorem exists_coeff_add_monom_sum (x : T B) :
    ∃ (c₀ : ℚ) (L : List (ℚ × List B)),
      (∀ p ∈ L, p.2 ≠ []) ∧ x = c₀ • 1 + (L.map fun p ↦ p.1 • monom p.2).sum := by
  have hmem : x ∈ Submodule.span ℚ (Set.range (FreeAlgebra.basisFreeMonoid ℚ B)) := by
    rw [(FreeAlgebra.basisFreeMonoid ℚ B).span_eq]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [freeBasis_apply_eq]
    by_cases hw : w.toList = []
    · exact ⟨1, [], by simp, by simp [monom, hw]⟩
    · exact ⟨0, [(1, w.toList)], by simpa using hw, by simp⟩
  | zero => exact ⟨0, [], by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c₁, L₁, hL₁, rfl⟩ := ha
    obtain ⟨c₂, L₂, hL₂, rfl⟩ := hb
    refine ⟨c₁ + c₂, L₁ ++ L₂, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hL₁ p hp
      · exact hL₂ p hp
    · simp only [add_smul, List.map_append, List.sum_append]; abel
  | smul r a _ ha =>
    obtain ⟨c, L, hL, rfl⟩ := ha
    refine ⟨r * c, L.map fun p ↦ (r * p.1, p.2), ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact hL q hq
    · rw [smul_add, ← mul_smul]
      congr 1
      have hscale : ∀ L' : List (ℚ × List B),
          r • (L'.map fun p ↦ p.1 • monom p.2).sum =
            ((L'.map fun p ↦ (r * p.1, p.2)).map fun p ↦ p.1 • monom p.2).sum := by
        intro L'
        induction L' with
        | nil => simp
        | cons p L' ih => simp [List.map_cons, List.sum_cons, smul_add, mul_smul, ih]
      exact hscale L

private theorem hwtF_pow_apply_mem_hwtDeg (A : Matrix B B ℤ) (i : B) (n : ℕ) {β : B →₀ ℕ}
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    (hwtF A (fun _ ↦ 1) i ^ n) v ∈ hwtDeg A (fun _ ↦ 1) (β + Finsupp.single i n) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, show Finsupp.single i (n + 1) =
      Finsupp.single i n + Finsupp.single i 1 by rw [← Finsupp.single_add], ← add_assoc]
    exact hwtF_apply_mem_hwtDeg A (fun _ ↦ 1) i ih

private theorem finite_loweringWords_of_deg (β : B →₀ ℕ) :
    {l : List (B × ℕ) | (∀ p ∈ l, p.2 ≠ 0) ∧ loweringWordDeg l = β}.Finite := by
  classical
  set N := β.sum fun _ k ↦ k
  set P : Finset (B × ℕ) := β.support ×ˢ Finset.Icc 1 N
  have hfin : (List.map (Subtype.val : {p : B × ℕ // p ∈ P} → B × ℕ) ''
      {l : List {p : B × ℕ // p ∈ P} | l.length ≤ N}).Finite :=
    (List.finite_length_le {p : B × ℕ // p ∈ P} N).image _
  refine hfin.subset ?_
  intro l ⟨hne, hdeg⟩
  have hsum : (l.map Prod.snd).sum = N := by
    change (l.map Prod.snd).sum = β.sum fun _ k ↦ k
    rw [← hdeg]; clear hdeg hne N P hfin
    induction l with
    | nil => simp [loweringWordDeg]
    | cons p l ih =>
      rw [List.map_cons, List.sum_cons, loweringWordDeg_cons,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, ih]
  have hlen : l.length ≤ N := by
    rw [← hsum]; clear hsum hdeg
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp : 1 ≤ p.2 := Nat.pos_of_ne_zero (hne p (List.mem_cons_self ..))
      have ih' := ih fun q hq ↦ hne q (List.mem_cons_of_mem p hq)
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hmemP : ∀ p ∈ l, p ∈ P := fun p hp ↦ by
    have hp0 : 0 < p.2 := Nat.pos_of_ne_zero (hne p hp)
    have hle_sum : p.2 ≤ N := by rw [← hsum]; exact List.le_sum_of_mem (List.mem_map_of_mem hp)
    have hle_β : p.2 ≤ β p.1 := by
      rw [← hdeg]; clear hdeg hne hsum hlen hle_sum
      induction l with
      | nil => cases hp
      | cons q l ih =>
        rw [loweringWordDeg_cons, Finsupp.add_apply]
        rcases List.mem_cons.mp hp with rfl | hmem
        · simp
        · exact le_trans (ih hmem) (Nat.le_add_left _ _)
    exact Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (by omega),
      Finset.mem_Icc.mpr ⟨hp0, hle_sum⟩⟩
  refine ⟨l.pmap (fun p hp ↦ ⟨p, hp⟩) hmemP, ?_, ?_⟩
  · simpa [List.length_pmap] using hlen
  · simp [List.map_pmap]

private noncomputable def hwtFWord (A : Matrix B B ℤ) :
    List B → Module.End ℚ (hwtSpace A (fun _ ↦ 1))
  | [] => 1
  | i :: w => (hwtF A (fun _ ↦ 1) i).comp (hwtFWord A w)

private theorem hwtFWord_mkQ (A : Matrix B B ℤ) (w : List B) :
    hwtFWord A w ((hwtKernel A (fun _ ↦ 1)).mkQ 1) =
      (hwtKernel A (fun _ ↦ 1)).mkQ (monom w) := by
  induction w with
  | nil => simp [hwtFWord, monom]
  | cons i w ih => rw [hwtFWord, LinearMap.comp_apply, ih, hwtF_mkQ, monom_cons]

private theorem hwtFWord_apply_mem_hwtDeg (A : Matrix B B ℤ) (w : List B) {γ : B →₀ ℕ}
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtDeg A (fun _ ↦ 1) γ) :
    hwtFWord A w v ∈ hwtDeg A (fun _ ↦ 1) (wordDeg w + γ) := by
  induction w with
  | nil => simpa [hwtFWord, wordDeg] using hv
  | cons i w ih =>
    rw [hwtFWord, LinearMap.comp_apply, wordDeg_cons, add_assoc,
      add_comm (Finsupp.single i 1)]
    exact hwtF_apply_mem_hwtDeg A (fun _ ↦ 1) i ih

private theorem exists_finset_sum_hwtProj (A : Matrix B B ℤ) (v : hwtSpace A (fun _ ↦ 1)) :
    ∃ E : Finset (B →₀ ℕ), ∑ γ ∈ E, hwtProj A (fun _ ↦ 1) γ v = v := by
  classical
  have hmem : v ∈ ⨆ γ : B →₀ ℕ, hwtDeg A (fun _ ↦ 1) γ := by
    have hi := isInternal_hwtDeg A (fun _ ↦ 1)
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hi
    rw [hi.2]
    trivial
  refine Submodule.iSup_induction (motive := fun w ↦ ∃ E : Finset (B →₀ ℕ),
      ∑ γ ∈ E, hwtProj A (fun _ ↦ 1) γ w = w) (hwtDeg A (fun _ ↦ 1)) hmem ?_ ⟨∅, by simp⟩ ?_
  · intro γ y hy
    exact ⟨{γ}, by simpa using hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1) hy⟩
  · rintro a b ⟨E₁, h₁⟩ ⟨E₂, h₂⟩
    have extend (y : hwtSpace A (fun _ ↦ 1)) (S₁ S₂ : Finset (B →₀ ℕ))
        (h : ∑ γ ∈ S₁, hwtProj A (fun _ ↦ 1) γ y = y) :
        ∑ γ ∈ S₁ ∪ S₂, hwtProj A (fun _ ↦ 1) γ y = y := by
      refine (Finset.sum_subset Finset.subset_union_left fun γ _ hnot ↦ ?_).symm.trans h
      rw [← h, map_sum]
      exact Finset.sum_eq_zero fun δ hδ ↦
        hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) (by rintro rfl; exact hnot hδ)
          (hwtProj_apply_mem_hwtDeg A (fun _ ↦ 1) δ y)
    refine ⟨E₁ ∪ E₂, ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [extend a E₁ E₂ h₁, Finset.union_comm, extend b E₂ E₁ h₂]

end LatticeHelpers

/-! ### 5. Universal Enveloping Algebra Representation and Kostant Integral Lattice -/

section SerreRepAndLattice

variable {B : Type u} [DecidableEq B] (A : Matrix B B ℤ)

/-- A lowering word `F_{i₁}^{(n₁)} ⋯ F_{iₖ}^{(nₖ)}` in the universal enveloping algebra of
`Matrix.ToLieAlgebra ℚ A`. -/
noncomputable def serreLoweringWord (l : List (B × ℕ)) :
    UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A) :=
  (l.map fun p ↦
    TauCeti.Associative.dividedPower p.2
      (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreF ℚ A p.1))).prod

/-- The empty lowering word equals `1`. -/
@[simp]
theorem serreLoweringWord_nil : serreLoweringWord A [] = 1 := by
  simp [serreLoweringWord]

/-- Recursive expansion of `serreLoweringWord` on a cons list. -/
@[simp]
theorem serreLoweringWord_cons (p : B × ℕ) (l : List (B × ℕ)) :
    serreLoweringWord A (p :: l) =
      TauCeti.Associative.dividedPower p.2
          (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreF ℚ A p.1)) *
        serreLoweringWord A l := by
  simp [serreLoweringWord]

private theorem serreLoweringWord_filter_ne_zero (l : List (B × ℕ)) :
    serreLoweringWord A (l.filter fun p ↦ p.2 ≠ 0) = serreLoweringWord A l := by
  induction l with
  | nil => rfl
  | cons p l ih => by_cases hp : p.2 = 0 <;> simp_all

private theorem serreLoweringWord_mem_serreKostantForm (l : List (B × ℕ)) :
    serreLoweringWord A l ∈ TauCeti.serreKostantForm A := by
  induction l with
  | nil => rw [serreLoweringWord_nil]; exact (TauCeti.serreKostantForm A).one_mem
  | cons p l ih =>
    rw [serreLoweringWord_cons]
    exact (TauCeti.serreKostantForm A).mul_mem (TauCeti.dividedPower_serreF_mem A p.1 p.2) ih

section CartanHypotheses

variable (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)

/-- The Lie algebra representation `Matrix.ToLieAlgebra ℚ A →ₗ⁅ℚ⁆ Module.End ℚ (hwtSpace A)`
of the integrable highest-weight module of weight `ρ`. -/
noncomputable def hwtLieHom :
    Matrix.ToLieAlgebra ℚ A →ₗ⁅ℚ⁆ Module.End ℚ (hwtSpace A (fun _ ↦ 1)) :=
  TauCeti.serreLift (isSerreSystem_hwt A (fun _ ↦ 1) hdiag hoff hsymm)

/-- The universal enveloping algebra representation of `Matrix.ToLieAlgebra ℚ A` on
`hwtSpace A`. -/
noncomputable def hwtRep :
    UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A) →ₐ[ℚ]
      Module.End ℚ (hwtSpace A (fun _ ↦ 1)) :=
  UniversalEnvelopingAlgebra.lift ℚ (hwtLieHom A hdiag hoff hsymm)

/-- `hwtRep` sends the Cartan generator `ι (serreH ℚ A i)` to `hwtH A i`. -/
theorem hwtRep_ι_serreH (i : B) :
    hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreH ℚ A i)) =
      hwtH A (fun _ ↦ 1) i := by
  rw [hwtRep, UniversalEnvelopingAlgebra.lift_ι_apply, hwtLieHom, TauCeti.serreLift_serreH]

/-- `hwtRep` sends the raising generator `ι (serreE ℚ A i)` to `hwtE A ... i`. -/
theorem hwtRep_ι_serreE (i : B) :
    hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreE ℚ A i)) =
      hwtE A (fun _ ↦ 1) hdiag hoff hsymm i := by
  rw [hwtRep, UniversalEnvelopingAlgebra.lift_ι_apply, hwtLieHom, TauCeti.serreLift_serreE]

/-- `hwtRep` sends the lowering generator `ι (serreF ℚ A i)` to `hwtF A i`. -/
theorem hwtRep_ι_serreF (i : B) :
    hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreF ℚ A i)) =
      hwtF A (fun _ ↦ 1) i := by
  rw [hwtRep, UniversalEnvelopingAlgebra.lift_ι_apply, hwtLieHom, TauCeti.serreLift_serreF]

private theorem hwtRep_serreLoweringWord_mem_hwtDeg (l : List (B × ℕ)) :
    hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1)) ∈
      hwtDeg A (fun _ ↦ 1) (loweringWordDeg l) := by
  induction l with
  | nil =>
    rw [serreLoweringWord_nil, map_one, one_apply_eq_self]
    exact hwtGen_mem_hwtDeg_zero A (fun _ ↦ 1)
  | cons p l ih =>
    rw [serreLoweringWord_cons, map_mul, mul_apply_eq_comp,
      TauCeti.Associative.map_dividedPower, hwtRep_ι_serreF,
      TauCeti.Associative.dividedPower_def, LinearMap.smul_apply, loweringWordDeg_cons, add_comm]
    exact Submodule.smul_mem _ _ (hwtF_pow_apply_mem_hwtDeg A p.1 p.2 ih)

/-- The Kostant-stable integral lattice `V_ℤ = U_ℤ · hwtGen A` inside `hwtSpace A`. -/
noncomputable def hwtLattice : Submodule ℤ (hwtSpace A (fun _ ↦ 1)) :=
  Subring.orbitOfRep (TauCeti.serreKostantForm A) (hwtRep A hdiag hoff hsymm)
    {hwtGen A (fun _ ↦ 1)}

/-- Definitional unfolding of `hwtLattice`. -/
theorem hwtLattice_def :
    hwtLattice A hdiag hoff hsymm =
      Subring.orbitOfRep (TauCeti.serreKostantForm A) (hwtRep A hdiag hoff hsymm)
        {hwtGen A (fun _ ↦ 1)} := by
  rw [hwtLattice]

/-- The highest-weight generator belongs to `hwtLattice`. -/
theorem hwtGen_mem_hwtLattice : hwtGen A (fun _ ↦ 1) ∈ hwtLattice A hdiag hoff hsymm :=
  Subring.subset_orbitOfRep _ _ _ rfl

/-- `hwtLattice` is stable under the action of `TauCeti.serreKostantForm A`. -/
theorem serreKostantForm_apply_mem_hwtLattice
    {u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)}
    (hu : u ∈ TauCeti.serreKostantForm A) {v : hwtSpace A (fun _ ↦ 1)}
    (hv : v ∈ hwtLattice A hdiag hoff hsymm) :
    hwtRep A hdiag hoff hsymm u v ∈ hwtLattice A hdiag hoff hsymm :=
  Subring.apply_mem_orbitOfRep_of_mem _ _ _ hu hv

private theorem dividedPower_f_apply_mem_span_loweringWord (i : B) (n : ℕ)
    {x : hwtSpace A (fun _ ↦ 1)}
    (hx : x ∈ Submodule.span ℤ
      (Set.range fun l ↦
        hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1)))) :
    hwtRep A hdiag hoff hsymm
        (TauCeti.Associative.dividedPower n
          (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreF ℚ A i))) x ∈
      Submodule.span ℤ
        (Set.range fun l ↦
          hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1))) :=
  (Submodule.image_span_subset (LinearMap.restrictScalars ℤ _) _ _).2 (by
    rintro _ ⟨l, rfl⟩
    rw [LinearMap.restrictScalars_apply, ← mul_apply_eq_comp, ← map_mul]
    exact Submodule.subset_span ⟨(i, n) :: l, by dsimp only; rw [serreLoweringWord_cons]⟩)
    ⟨x, hx, rfl⟩

private theorem ringChoose_add_intCast_apply_mem_span_loweringWord (j : B) (c : ℤ) (k : ℕ)
    {x : hwtSpace A (fun _ ↦ 1)}
    (hx : x ∈ Submodule.span ℤ
      (Set.range fun l ↦
        hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1)))) :
    Ring.choose (hwtRep A hdiag hoff hsymm
        (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreH ℚ A j)) +
        (c : Module.End ℚ (hwtSpace A (fun _ ↦ 1)))) k x ∈
      Submodule.span ℤ
        (Set.range fun l ↦
          hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1))) := by
  refine TauCeti.ringChoose_end_apply_mem_span_of_apply_eq_intCast_smul
    (weight := fun l ↦ (1 - (loweringWordDeg l).sum fun r n ↦ (n : ℤ) * A j r) + c)
    (fun l ↦ ?_) k hx
  rw [LinearMap.add_apply, hwtRep_ι_serreH, hwtH_apply_of_mem_hwtDeg A (fun _ ↦ 1) j
    (hwtRep_serreLoweringWord_mem_hwtDeg A hdiag hoff hsymm l)]
  simp [add_smul, Int.cast_smul_eq_zsmul]

private theorem dividedPower_e_apply_loweringWord_mem_span (l : List (B × ℕ)) (j : B) (m : ℕ) :
    hwtRep A hdiag hoff hsymm
        (TauCeti.Associative.dividedPower m
          (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreE ℚ A j)))
        (hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1))) ∈
      Submodule.span ℤ
        (Set.range fun l ↦
          hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1))) := by
  induction l generalizing m with
  | nil =>
    rw [serreLoweringWord_nil, map_one, one_apply_eq_self]
    rcases m with _ | m
    · rw [TauCeti.Associative.dividedPower_zero, map_one, one_apply_eq_self]
      exact Submodule.subset_span ⟨[], by simp⟩
    · rw [TauCeti.Associative.map_dividedPower, hwtRep_ι_serreE,
        TauCeti.Associative.dividedPower_def, LinearMap.smul_apply, pow_succ,
        mul_apply_eq_comp, hwtE_hwtGen, map_zero, smul_zero]
      exact zero_mem _
  | cons p l ih =>
    obtain ⟨i, n⟩ := p
    rw [serreLoweringWord_cons, map_mul, mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul]
    by_cases hji : j = i
    · subst hji
      have hhe : ⁅TauCeti.serreH ℚ A j, TauCeti.serreE ℚ A j⁆ = 2 • TauCeti.serreE ℚ A j := by
        rw [TauCeti.lie_serreH_serreE, hdiag j]; rfl
      have hhf : ⁅TauCeti.serreH ℚ A j, TauCeti.serreF ℚ A j⁆ = -(2 • TauCeti.serreF ℚ A j) := by
        rw [TauCeti.lie_serreH_serreF, hdiag j]; rfl
      rw [TauCeti.Sl2.dividedPower_ι_e_mul_dividedPower_ι_f (TauCeti.lie_serreE_serreF_self ℚ A j)
        hhe hhf m n, map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      refine dividedPower_f_apply_mem_span_loweringWord A hdiag hoff hsymm j _ ?_
      have hshift : hwtRep A hdiag hoff hsymm
            (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreH ℚ A j) -
              ((m + n : ℕ) : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) +
              ((2 * k : ℕ) : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A))) =
          hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreH ℚ A j)) +
            (((2 * k : ℕ) : ℤ) - ((m + n : ℕ) : ℤ) : ℤ) := by
        simp only [map_add, map_sub, map_natCast]; push_cast; abel
      rw [Ring.map_choose, hshift]
      exact ringChoose_add_intCast_apply_mem_span_loweringWord A hdiag hoff hsymm j _ k (ih (m - k))
    · have hc : Commute
          (hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreE ℚ A j)))
          (hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreF ℚ A i))) :=
        TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero _
          (TauCeti.lie_serreE_serreF_of_ne ℚ A hji)
      have hcomm : hwtRep A hdiag hoff hsymm
            (TauCeti.Associative.dividedPower m
                (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreE ℚ A j)) *
              TauCeti.Associative.dividedPower n
                (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreF ℚ A i))) =
          hwtRep A hdiag hoff hsymm
              (TauCeti.Associative.dividedPower n
                (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreF ℚ A i))) *
            hwtRep A hdiag hoff hsymm
              (TauCeti.Associative.dividedPower m
                (UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreE ℚ A j))) := by
        simp only [map_mul, TauCeti.Associative.map_dividedPower]
        exact (TauCeti.Associative.commute_dividedPower_dividedPower hc m n).eq
      rw [hcomm, mul_apply_eq_comp]
      exact dividedPower_f_apply_mem_span_loweringWord A hdiag hoff hsymm i n (ih m)

/-- **Steinberg's spanning theorem for `hwtLattice`**: the Kostant-form orbit of `hwtGen A` equals
the `ℤ`-span of all divided-power lowering words applied to `hwtGen A`. -/
theorem hwtLattice_eq_span_loweringWord :
    hwtLattice A hdiag hoff hsymm =
      Submodule.span ℤ
        (Set.range fun l ↦
          hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1))) := by
  refine le_antisymm ?_ ?_
  · rw [hwtLattice_def, Subring.orbitOfRep_le_iff]
    rintro u hu _ rfl
    refine TauCeti.UniversalEnvelopingAlgebra.kostantForm_apply_mem
      (TauCeti.serreRootGenerator A) (TauCeti.serreH ℚ A) (hwtRep A hdiag hoff hsymm) _
      (fun i n x hx ↦ ?_) (fun j k x hx ↦ ?_) u (by rwa [← TauCeti.serreKostantForm_def])
      (Submodule.subset_span ⟨[], by simp⟩)
    · rcases i with i | i
      · rw [TauCeti.serreRootGenerator_inl]
        exact (Submodule.image_span_subset (LinearMap.restrictScalars ℤ _) _ _).2
          (by rintro _ ⟨l, rfl⟩
              exact dividedPower_e_apply_loweringWord_mem_span A hdiag hoff hsymm l i n)
          ⟨x, hx, rfl⟩
      · rw [TauCeti.serreRootGenerator_inr]
        exact dividedPower_f_apply_mem_span_loweringWord A hdiag hoff hsymm i n hx
    · have h := ringChoose_add_intCast_apply_mem_span_loweringWord A hdiag hoff hsymm j 0 k hx
      rwa [Int.cast_zero, add_zero, ← Ring.map_choose] at h
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Subring.apply_mem_orbitOfRep _ _ _ (serreLoweringWord_mem_serreKostantForm A l) rfl

/-- The `ℚ`-span of `hwtLattice` is the entire space `hwtSpace A`. -/
theorem span_rat_hwtLattice_eq_top :
    Submodule.span ℚ (hwtLattice A hdiag hoff hsymm : Set (hwtSpace A (fun _ ↦ 1))) = ⊤ := by
  let S : Submodule ℚ (hwtSpace A (fun _ ↦ 1)) :=
    Submodule.span ℚ (hwtLattice A hdiag hoff hsymm : Set (hwtSpace A (fun _ ↦ 1)))
  have hgen : hwtGen A (fun _ ↦ 1) ∈ S :=
    Submodule.subset_span (hwtGen_mem_hwtLattice A hdiag hoff hsymm)
  have hF_mem : ∀ i : B, ∀ v ∈ S, hwtF A (fun _ ↦ 1) i v ∈ S := by
    intro i v hv
    have hf : UniversalEnvelopingAlgebra.ι ℚ (TauCeti.serreF ℚ A i) ∈
        TauCeti.serreKostantForm A := by
      simpa using TauCeti.dividedPower_serreF_mem A i 1
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rw [← hwtRep_ι_serreF A hdiag hoff hsymm i]
      exact Submodule.subset_span
        (serreKostantForm_apply_mem_hwtLattice A hdiag hoff hsymm hf hx)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  have hFWord_mem : ∀ (w : List B) {v : hwtSpace A (fun _ ↦ 1)},
      v ∈ S → hwtFWord A w v ∈ S := by
    intro w
    induction w with
    | nil => intro v hv; simpa [hwtFWord] using hv
    | cons i w ih => intro v hv; exact hF_mem i _ (ih hv)
  have he : (hwtKernel A (fun _ ↦ 1)).mkQ 1 ∈ S := by
    set e : hwtSpace A (fun _ ↦ 1) := (hwtKernel A (fun _ ↦ 1)).mkQ 1
    obtain ⟨x, hx⟩ := (hwtKernel A (fun _ ↦ 1)).mkQ_surjective (hwtGen A (fun _ ↦ 1))
    obtain ⟨c₀, L, hL, rfl⟩ := exists_coeff_add_monom_sum x
    have hx' : hwtGen A (fun _ ↦ 1) =
        c₀ • e + (L.map fun p ↦ p.1 • hwtFWord A p.2 e).sum := by
      rw [← hx, map_add, map_smul, map_list_sum, List.map_map]
      refine congrArg (c₀ • e + ·) (congrArg List.sum (List.map_congr_left fun p _ ↦ ?_))
      dsimp only [Function.comp_def]
      rw [map_smul, hwtFWord_mkQ]
    obtain ⟨E, hE⟩ := exists_finset_sum_hwtProj A e
    have hproj_eq : ∀ β : B →₀ ℕ,
        hwtProj A (fun _ ↦ 1) β (hwtGen A (fun _ ↦ 1)) =
          c₀ • hwtProj A (fun _ ↦ 1) β e +
            (L.map fun p ↦ p.1 • ∑ γ ∈ E,
              hwtProj A (fun _ ↦ 1) β (hwtFWord A p.2 (hwtProj A (fun _ ↦ 1) γ e))).sum := by
      intro β
      conv_lhs => rw [hx']
      rw [map_add, map_smul, map_list_sum, List.map_map]
      refine congrArg (c₀ • hwtProj A (fun _ ↦ 1) β e + ·)
        (congrArg List.sum (List.map_congr_left fun p _ ↦ ?_))
      dsimp only [Function.comp_def]
      rw [map_smul]
      congr 1
      conv_lhs => rw [← hE]
      rw [map_sum, map_sum]
    have hgen0 : hwtGen A (fun _ ↦ 1) = c₀ • hwtProj A (fun _ ↦ 1) 0 e := by
      have h0 := hproj_eq 0
      rw [hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1) (hwtGen_mem_hwtDeg_zero A (fun _ ↦ 1))] at h0
      have htail : (L.map fun p ↦ p.1 • ∑ γ ∈ E,
          hwtProj A (fun _ ↦ 1) 0 (hwtFWord A p.2 (hwtProj A (fun _ ↦ 1) γ e))).sum = 0 := by
        refine List.sum_eq_zero fun y hy ↦ ?_
        rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
        have hsum0 : ∑ γ ∈ E,
            hwtProj A (fun _ ↦ 1) 0 (hwtFWord A p.2 (hwtProj A (fun _ ↦ 1) γ e)) = 0 := by
          refine Finset.sum_eq_zero fun γ _ ↦ ?_
          have hne : wordDeg p.2 + γ ≠ 0 := by
            intro hadd
            have hw0 : wordDeg p.2 = 0 := by
              ext i
              have hi := DFunLike.congr_fun hadd i
              simp only [Finsupp.add_apply, Finsupp.zero_apply, Nat.add_eq_zero_iff] at hi
              exact hi.1
            exact hL p hp ((wordDeg_eq_zero_iff p.2).mp hw0)
          exact hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) hne
            (hwtFWord_apply_mem_hwtDeg A p.2 (hwtProj_apply_mem_hwtDeg A (fun _ ↦ 1) γ e))
        rw [hsum0, smul_zero]
      rwa [htail, add_zero] at h0
    have hc₀ : c₀ ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hgen0
      exact hwtGen_ne_zero A (fun _ ↦ 1) hgen0
    have hsum_mem : ∀ (l : List (hwtSpace A (fun _ ↦ 1))), (∀ y ∈ l, y ∈ S) → l.sum ∈ S := by
      intro l hl
      induction l with
      | nil => exact S.zero_mem
      | cons y l ih =>
        exact S.add_mem (hl y (List.mem_cons_self ..))
          (ih fun z hz ↦ hl z (List.mem_cons_of_mem y hz))
    have hcomp : ∀ (d : ℕ) (β : B →₀ ℕ),
        totDeg β = d → hwtProj A (fun _ ↦ 1) β e ∈ S := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro β hβ
        by_cases hβ0 : β = 0
        · subst hβ0
          rw [show hwtProj A (fun _ ↦ 1) 0 e = c₀⁻¹ • hwtGen A (fun _ ↦ 1) by
            rw [hgen0, inv_smul_smul₀ hc₀]]
          exact S.smul_mem _ hgen
        · have hβeq := hproj_eq β
          rw [hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) (Ne.symm hβ0)
            (hwtGen_mem_hwtDeg_zero A (fun _ ↦ 1))] at hβeq
          have hcmul : c₀ • hwtProj A (fun _ ↦ 1) β e = -(L.map fun p ↦ p.1 • ∑ γ ∈ E,
              hwtProj A (fun _ ↦ 1) β (hwtFWord A p.2 (hwtProj A (fun _ ↦ 1) γ e))).sum :=
            eq_neg_of_add_eq_zero_left hβeq.symm
          have htail_mem : (L.map fun p ↦ p.1 • ∑ γ ∈ E,
              hwtProj A (fun _ ↦ 1) β (hwtFWord A p.2 (hwtProj A (fun _ ↦ 1) γ e))).sum ∈ S := by
            refine hsum_mem _ fun y hy ↦ ?_
            rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
            refine S.smul_mem _ (Submodule.sum_mem _ fun γ _ ↦ ?_)
            by_cases hEq : wordDeg p.2 + γ = β
            · rw [hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1)
                (hEq ▸ hwtFWord_apply_mem_hwtDeg A p.2
                  (hwtProj_apply_mem_hwtDeg A (fun _ ↦ 1) γ e))]
              have hlen_pos : 0 < p.2.length := List.length_pos_of_ne_nil (hL p hp)
              have hlt : totDeg γ < d := by
                have hsum_deg : p.2.length + totDeg γ = d := by
                  rw [← totDeg_wordDeg p.2, ← totDeg_add, hEq, hβ]
                omega
              exact hFWord_mem p.2 (ih (totDeg γ) hlt γ rfl)
            · rw [hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) hEq
                (hwtFWord_apply_mem_hwtDeg A p.2 (hwtProj_apply_mem_hwtDeg A (fun _ ↦ 1) γ e))]
              exact S.zero_mem
          have hmem_c : c₀ • hwtProj A (fun _ ↦ 1) β e ∈ S := by
            rw [hcmul]; exact S.neg_mem htail_mem
          rw [show hwtProj A (fun _ ↦ 1) β e = c₀⁻¹ • (c₀ • hwtProj A (fun _ ↦ 1) β e) by
            rw [inv_smul_smul₀ hc₀]]
          exact S.smul_mem _ hmem_c
    rw [← hE]
    exact Submodule.sum_mem _ fun γ _ ↦ hcomp (totDeg γ) γ rfl
  have hmonom : ∀ w : List B, (hwtKernel A (fun _ ↦ 1)).mkQ (monom w) ∈ S := fun w ↦ by
    rw [← hwtFWord_mkQ]
    exact hFWord_mem w he
  have hmkQ : ∀ x : T B, (hwtKernel A (fun _ ↦ 1)).mkQ x ∈ S := fun x ↦ by
    have hmem : x ∈ Submodule.span ℚ (Set.range (FreeAlgebra.basisFreeMonoid ℚ B)) := by
      rw [(FreeAlgebra.basisFreeMonoid ℚ B).span_eq]; trivial
    induction hmem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      rw [freeBasis_apply_eq]
      exact hmonom w.toList
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  rw [eq_top_iff]; intro v _
  obtain ⟨x, rfl⟩ := (hwtKernel A (fun _ ↦ 1)).mkQ_surjective v
  exact hmkQ x

/-- The `β`-multidegree sublattice of `hwtLattice`. -/
noncomputable def hwtLatticeDeg (β : B →₀ ℕ) : Submodule ℤ (hwtLattice A hdiag hoff hsymm) :=
  ((hwtDeg A (fun _ ↦ 1) β).restrictScalars ℤ).comap (hwtLattice A hdiag hoff hsymm).subtype

/-- Membership in `hwtLatticeDeg` is determined by membership of the underlying vector in
`hwtDeg A β`. -/
@[simp]
theorem mem_hwtLatticeDeg_iff {β : B →₀ ℕ} {x : hwtLattice A hdiag hoff hsymm} :
    x ∈ hwtLatticeDeg A hdiag hoff hsymm β ↔
      (x : hwtSpace A (fun _ ↦ 1)) ∈ hwtDeg A (fun _ ↦ 1) β := by
  simp [hwtLatticeDeg]

/-- The highest-weight generator belongs to the degree-`0` sublattice. -/
theorem hwtGen_mem_hwtLatticeDeg_zero :
    (⟨hwtGen A (fun _ ↦ 1), hwtGen_mem_hwtLattice A hdiag hoff hsymm⟩ :
      hwtLattice A hdiag hoff hsymm) ∈ hwtLatticeDeg A hdiag hoff hsymm 0 :=
  (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mpr (hwtGen_mem_hwtDeg_zero A (fun _ ↦ 1))

private theorem map_subtype_hwtLatticeDeg_eq_span (β : B →₀ ℕ) :
    (hwtLatticeDeg A hdiag hoff hsymm β).map (hwtLattice A hdiag hoff hsymm).subtype =
      Submodule.span ℤ
        {v : hwtSpace A (fun _ ↦ 1) | ∃ l : List (B × ℕ),
          (∀ p ∈ l, p.2 ≠ 0) ∧ loweringWordDeg l = β ∧
            hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1)) = v} := by
  have hproj : ∀ x ∈ hwtLattice A hdiag hoff hsymm,
      hwtProj A (fun _ ↦ 1) β x ∈ Submodule.span ℤ
        {v : hwtSpace A (fun _ ↦ 1) | ∃ l : List (B × ℕ),
          (∀ p ∈ l, p.2 ≠ 0) ∧ loweringWordDeg l = β ∧
            hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1)) = v} := by
    intro x hxL
    have hxL' : x ∈ Submodule.span ℤ
        (Set.range fun l ↦
          hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1))) :=
      (hwtLattice_eq_span_loweringWord A hdiag hoff hsymm) ▸ hxL
    clear hxL
    induction hxL' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      by_cases hEq : loweringWordDeg l = β
      · rw [hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1)
            (hEq ▸ hwtRep_serreLoweringWord_mem_hwtDeg A hdiag hoff hsymm l)]
        refine Submodule.subset_span ⟨l.filter fun p ↦ p.2 ≠ 0, ?_, ?_, ?_⟩
        · intro p hp; exact of_decide_eq_true (List.mem_filter.mp hp).2
        · rw [loweringWordDeg_filter_ne_zero, hEq]
        · rw [serreLoweringWord_filter_ne_zero]
      · rw [hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) hEq
          (hwtRep_serreLoweringWord_mem_hwtDeg A hdiag hoff hsymm l)]
        exact zero_mem _
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul z y _ hy => rw [map_zsmul]; exact Submodule.smul_mem _ _ hy
  refine le_antisymm ?_ ?_
  · rintro v ⟨⟨x, hxL⟩, hxβ, rfl⟩
    have hxβ' : x ∈ hwtDeg A (fun _ ↦ 1) β := (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp hxβ
    simpa [hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1) hxβ'] using hproj x hxL
  · rw [Submodule.span_le]
    rintro v ⟨l, _, hdeg, rfl⟩
    have hl : hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1)) ∈
        hwtLattice A hdiag hoff hsymm :=
      Subring.apply_mem_orbitOfRep _ _ _ (serreLoweringWord_mem_serreKostantForm A l)
        (Set.mem_singleton _)
    refine ⟨⟨_, hl⟩, (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mpr ?_, rfl⟩
    rw [← hdeg]
    exact hwtRep_serreLoweringWord_mem_hwtDeg A hdiag hoff hsymm l

/-- `hwtLattice` decomposes internally as the direct sum of its multidegree sublattices
`hwtLatticeDeg`. -/
theorem isInternal_hwtLatticeDeg :
    DirectSum.IsInternal (hwtLatticeDeg A hdiag hoff hsymm) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]; intro β; rw [Submodule.disjoint_def]; intro x hx1 hx2
    apply Subtype.ext
    have h1 : (x : hwtSpace A (fun _ ↦ 1)) ∈ hwtDeg A (fun _ ↦ 1) β :=
      (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp hx1
    have hle : (⨆ (γ : B →₀ ℕ) (_ : γ ≠ β), hwtLatticeDeg A hdiag hoff hsymm γ) ≤
        LinearMap.ker (((hwtProj A (fun _ ↦ 1) β).restrictScalars ℤ).comp
          (hwtLattice A hdiag hoff hsymm).subtype) :=
      iSup₂_le fun _ hγ _ hy ↦
        hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) hγ
          ((mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp hy)
    exact (hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1) h1).symm.trans (hle hx2)
  · have hmem : ∀ v ∈ hwtLattice A hdiag hoff hsymm,
        v ∈ (⨆ β : B →₀ ℕ, hwtLatticeDeg A hdiag hoff hsymm β).map
          (hwtLattice A hdiag hoff hsymm).subtype := by
      intro v hv
      have hv' : v ∈ Submodule.span ℤ
          (Set.range fun l ↦
            hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1))) :=
        (hwtLattice_eq_span_loweringWord A hdiag hoff hsymm) ▸ hv
      clear hv
      induction hv' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        have hl : hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1)) ∈
            hwtLattice A hdiag hoff hsymm :=
          Subring.apply_mem_orbitOfRep _ _ _ (serreLoweringWord_mem_serreKostantForm A l)
            (Set.mem_singleton _)
        refine ⟨⟨_, hl⟩, ?_, rfl⟩
        exact Submodule.mem_iSup_of_mem (loweringWordDeg l)
          ((mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mpr
            (hwtRep_serreLoweringWord_mem_hwtDeg A hdiag hoff hsymm l))
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul z x _ hx => exact Submodule.smul_mem _ _ hx
    rw [eq_top_iff]; rintro ⟨v, hv⟩ _
    obtain ⟨y, hy, hyEq⟩ := hmem v hv
    have : y = ⟨v, hv⟩ := Subtype.ext hyEq
    rwa [← this]

/-- Each multidegree sublattice `hwtLatticeDeg ... β` is finitely generated over `ℤ`. -/
instance instFiniteHwtLatticeDeg (β : B →₀ ℕ) :
    Module.Finite ℤ (hwtLatticeDeg A hdiag hoff hsymm β) := by
  have hfg : ((hwtLatticeDeg A hdiag hoff hsymm β).map
      (hwtLattice A hdiag hoff hsymm).subtype).FG := by
    rw [map_subtype_hwtLatticeDeg_eq_span]
    have hset : {v : hwtSpace A (fun _ ↦ 1) | ∃ l : List (B × ℕ),
          (∀ p ∈ l, p.2 ≠ 0) ∧ loweringWordDeg l = β ∧
            hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1)) = v} =
        (fun l ↦ hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1))) ''
          {l : List (B × ℕ) | (∀ p ∈ l, p.2 ≠ 0) ∧ loweringWordDeg l = β} := by
      ext v; simp [and_assoc]
    rw [hset]
    exact Submodule.fg_span ((finite_loweringWords_of_deg β).image _)
  exact Module.Finite.iff_fg.mpr
    (Submodule.fg_of_fg_map_injective (hwtLattice A hdiag hoff hsymm).subtype
      Subtype.val_injective hfg)

/-- Each multidegree sublattice `hwtLatticeDeg ... β` is a free `ℤ`-module. -/
instance instFreeHwtLatticeDeg (β : B →₀ ℕ) :
    Module.Free ℤ (hwtLatticeDeg A hdiag hoff hsymm β) := by
  have : Module.IsTorsionFree ℤ (hwtSpace A (fun _ ↦ 1)) :=
    Module.IsTorsionFree.of_smul_eq_zero fun {z v} h ↦ by
      rw [← Int.cast_smul_eq_zsmul ℚ] at h
      rcases smul_eq_zero.mp h with hz | hv
      · exact Or.inl (Int.cast_eq_zero.mp hz)
      · exact Or.inr hv
  exact Module.free_of_finite_type_torsion_free'

/-- The entire integral lattice `hwtLattice` is a free `ℤ`-module. -/
instance instFreeHwtLattice : Module.Free ℤ (hwtLattice A hdiag hoff hsymm) :=
  Module.Free.of_basis ((isInternal_hwtLatticeDeg A hdiag hoff hsymm).collectedBasis
    fun β ↦ Module.Free.chooseBasis ℤ (hwtLatticeDeg A hdiag hoff hsymm β))

private theorem bijective_toSpanSingleton_hwtGen :
    Function.Bijective (LinearMap.toSpanSingleton ℤ (hwtLatticeDeg A hdiag hoff hsymm 0)
      ⟨⟨hwtGen A (fun _ ↦ 1), hwtGen_mem_hwtLattice A hdiag hoff hsymm⟩,
        hwtGen_mem_hwtLatticeDeg_zero A hdiag hoff hsymm⟩) := by
  refine ⟨?_, ?_⟩
  · intro z₁ z₂ hEq
    have hval : z₁ • hwtGen A (fun _ ↦ 1) = z₂ • hwtGen A (fun _ ↦ 1) :=
      congrArg (fun x : hwtLatticeDeg A hdiag hoff hsymm 0 ↦
        ((x : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1))) hEq
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at hval
    exact_mod_cast smul_left_injective ℚ (hwtGen_ne_zero A (fun _ ↦ 1)) hval
  · intro x
    have hx : ((x : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)) ∈
        (hwtLatticeDeg A hdiag hoff hsymm 0).map (hwtLattice A hdiag hoff hsymm).subtype :=
      ⟨x.1, x.2, rfl⟩
    rw [map_subtype_hwtLatticeDeg_eq_span] at hx
    have hset : {v : hwtSpace A (fun _ ↦ 1) | ∃ l : List (B × ℕ),
          (∀ p ∈ l, p.2 ≠ 0) ∧ loweringWordDeg l = 0 ∧
            hwtRep A hdiag hoff hsymm (serreLoweringWord A l) (hwtGen A (fun _ ↦ 1)) = v} =
          {hwtGen A (fun _ ↦ 1)} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨l, hne, hdeg, rfl⟩
        cases l with
        | nil => simp
        | cons p l =>
          exfalso
          have hp : p.2 ≠ 0 := hne p (List.mem_cons_self ..)
          have h0 := DFunLike.congr_fun hdeg p.1
          rw [loweringWordDeg_cons, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.zero_apply, Nat.add_eq_zero_iff] at h0
          exact hp h0.1
      · rintro rfl; exact ⟨[], by simp, rfl, by simp⟩
    rw [hset, Submodule.mem_span_singleton] at hx
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, Subtype.ext (Subtype.ext hz)⟩

/-- The degree-`0` sublattice `hwtLatticeDeg ... 0` is isomorphic to `ℤ`, sending `hwtGen A ↦ 1`. -/
noncomputable def hwtLatticeDegZeroEquiv :
    hwtLatticeDeg A hdiag hoff hsymm 0 ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective _ (bijective_toSpanSingleton_hwtGen A hdiag hoff hsymm)).symm

/-- The inverse of `hwtLatticeDegZeroEquiv` sends `z : ℤ` to `z • hwtGen A`. -/
@[simp]
theorem hwtLatticeDegZeroEquiv_symm_coe (z : ℤ) :
    (((hwtLatticeDegZeroEquiv A hdiag hoff hsymm).symm z : hwtLattice A hdiag hoff hsymm) :
      hwtSpace A (fun _ ↦ 1)) = z • hwtGen A (fun _ ↦ 1) := by
  rw [hwtLatticeDegZeroEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply]
  simp

/-- `hwtLatticeDegZeroEquiv` sends the highest-weight generator to `1`. -/
@[simp]
theorem hwtLatticeDegZeroEquiv_gen :
    hwtLatticeDegZeroEquiv A hdiag hoff hsymm
      ⟨⟨hwtGen A (fun _ ↦ 1), hwtGen_mem_hwtLattice A hdiag hoff hsymm⟩,
        hwtGen_mem_hwtLatticeDeg_zero A hdiag hoff hsymm⟩ = 1 := by
  have h : (hwtLatticeDegZeroEquiv A hdiag hoff hsymm).symm 1 =
      ⟨⟨hwtGen A (fun _ ↦ 1), hwtGen_mem_hwtLattice A hdiag hoff hsymm⟩,
        hwtGen_mem_hwtLatticeDeg_zero A hdiag hoff hsymm⟩ := by
    apply Subtype.ext; apply Subtype.ext
    simp
  rw [← h, LinearEquiv.apply_symm_apply]

end CartanHypotheses

end SerreRepAndLattice

end AlgebraicGeometry.Parahoric
