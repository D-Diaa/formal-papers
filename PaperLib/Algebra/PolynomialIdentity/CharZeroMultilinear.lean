module

public import PaperLib.Algebra.PolynomialIdentity.Multilinearization
public import PaperLib.Algebra.PolynomialIdentity.PartialLinearization

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Characteristic-Zero Multilinearization of $T$-Ideals

This module develops multilinear noncommutative polynomials in `FreeAlgebra R X` and proves two
fundamental results on $T$-ideals:

1. **Vandermonde multihomogeneous closure**: over any infinite field `F`, every $T$-ideal `I` of
   `FreeAlgebra F X` is multihomogeneous (`FreeAlgebra.isMultihomogeneous_of_isTIdeal`).
2. **Characteristic-zero multilinearization**: over any field `F` of characteristic zero and any
   infinite variable type `X`, every $T$-ideal `I` of `FreeAlgebra F X` (and in particular every
   verbal $T$-ideal `Algebra.tIdeal F X A`) is generated as a $T$-ideal by its multilinear
   identities (`FreeAlgebra.isTIdeal_eq_tIdealSpan_multilinear`,
   `Algebra.tIdeal_eq_tIdealSpan_multilinear`).

## Main declarations

- `FreeAlgebra.IsMultilinearOn`, `FreeAlgebra.IsMultilinear`,
  `FreeAlgebra.isMultilinearOn_iff_varDegree`, `FreeAlgebra.IsMultilinear.nodup`,
  `FreeAlgebra.not_isMultilinear_ι_sq`, `FreeAlgebra.not_isMultilinear_ι_add_ι`.
- `FreeAlgebra.isMultihomogeneous_of_isTIdeal`,
  `FreeAlgebra.isTIdeal_eq_tIdealSpan_multilinear`,
  `Algebra.tIdeal_eq_tIdealSpan_multilinear`.
-/

@[expose] public section

/-! ### 1. Multilinear Polynomials in `FreeAlgebra R X` -/

namespace FreeAlgebra

section MultilinearPred

variable {R X : Type*} [CommSemiring R]

/-- A noncommutative polynomial `f : FreeAlgebra R X` is **multilinear on `S : Finset X`** if
every word `w` appearing with nonzero coefficient in `f` is duplicate-free (`w.toList.Nodup`) and
uses precisely the variables in `S`. -/
def IsMultilinearOn (S : Finset X) (f : FreeAlgebra R X) : Prop :=
  ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 → w.toList.Nodup ∧ ∀ x : X, x ∈ w.toList ↔ x ∈ S

/-- Definitional expansion of `FreeAlgebra.IsMultilinearOn`. -/
theorem isMultilinearOn_def (S : Finset X) (f : FreeAlgebra R X) :
    IsMultilinearOn S f =
      ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 →
        w.toList.Nodup ∧ ∀ x : X, x ∈ w.toList ↔ x ∈ S := rfl

/-- Characterization of `FreeAlgebra.IsMultilinearOn`. -/
@[grind =] theorem isMultilinearOn_iff {S : Finset X} {f : FreeAlgebra R X} :
    IsMultilinearOn S f ↔
      ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 →
        w.toList.Nodup ∧ ∀ x : X, x ∈ w.toList ↔ x ∈ S :=
  Iff.rfl

/-- Variable-degree characterization of `FreeAlgebra.IsMultilinearOn`: every word in the support
of `f` has degree `1` in each `x ∈ S` and degree `0` outside `S`. -/
theorem isMultilinearOn_iff_varDegree [DecidableEq X] {S : Finset X} {f : FreeAlgebra R X} :
    IsMultilinearOn S f ↔
      ∀ w : FreeMonoid X, wordCoeff f w ≠ 0 →
        ∀ x : X, FreeMonoid.varDegree x w = if x ∈ S then 1 else 0 := by
  refine forall₂_congr fun w _ ↦ ⟨fun ⟨hnod, hmem⟩ x ↦ ?_, fun hdeg ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · by_cases hx : x ∈ S
    · rw [ite_eq_left hx, FreeMonoid.varDegree_def]
      exact Nat.le_antisymm (List.nodup_iff_count_le_one.mp hnod x)
        (List.count_pos_iff.mpr ((hmem x).mpr hx))
    · rw [ite_eq_right hx, FreeMonoid.varDegree_eq_zero_iff]; exact mt (hmem x).mp hx
  · rw [List.nodup_iff_count_le_one]; intro x
    have := hdeg x; rw [FreeMonoid.varDegree_def] at this; split_ifs at this <;> omega
  · rw [← FreeMonoid.one_le_varDegree_iff, hdeg x]; split_ifs <;> simp_all

@[simp] theorem isMultilinearOn_zero (S : Finset X) : IsMultilinearOn S (0 : FreeAlgebra R X) :=
  fun w hw ↦ absurd (wordCoeff_zero w) hw

theorem IsMultilinearOn.add {S : Finset X} {f g : FreeAlgebra R X}
    (hf : IsMultilinearOn S f) (hg : IsMultilinearOn S g) : IsMultilinearOn S (f + g) :=
  fun w hw ↦ by
    by_cases h : wordCoeff f w = 0
    · exact hg w fun h' ↦ hw (by rw [wordCoeff_add, h, h', add_zero])
    · exact hf w h

theorem IsMultilinearOn.smul {S : Finset X} (r : R) {f : FreeAlgebra R X}
    (hf : IsMultilinearOn S f) : IsMultilinearOn S (r • f) := fun w hw ↦
  hf w fun hfw ↦ hw (by rw [wordCoeff_smul, smul_eq_mul, hfw, mul_zero])

@[simp] theorem isMultilinearOn_one_empty :
    IsMultilinearOn (∅ : Finset X) (1 : FreeAlgebra R X) :=
  fun w hw ↦ by rw [wordCoeff_one] at hw; simp [show w.toList = [] by by_contra h; simp [h] at hw]

@[simp] theorem isMultilinearOn_ι_singleton (x : X) :
    IsMultilinearOn ({x} : Finset X) (ι R x) :=
  fun w hw ↦ by
    classical rw [wordCoeff_ι] at hw; simp [show w.toList = [x] by by_contra h; simp [h] at hw]

/-- A noncommutative polynomial `f : FreeAlgebra R X` is **(homogeneous) multilinear** if there
exists a finite variable set `S : Finset X` such that `IsMultilinearOn S f`. -/
def IsMultilinear (f : FreeAlgebra R X) : Prop := ∃ S : Finset X, IsMultilinearOn S f

/-- Definitional expansion of `FreeAlgebra.IsMultilinear`. -/
theorem isMultilinear_def (f : FreeAlgebra R X) :
    IsMultilinear f = ∃ S : Finset X, IsMultilinearOn S f := rfl

/-- Characterization of `FreeAlgebra.IsMultilinear`. -/
@[grind =] theorem isMultilinear_iff {f : FreeAlgebra R X} :
    IsMultilinear f ↔ ∃ S : Finset X, IsMultilinearOn S f := Iff.rfl

@[simp] theorem isMultilinear_zero : IsMultilinear (0 : FreeAlgebra R X) :=
  ⟨∅, isMultilinearOn_zero ∅⟩

@[simp] theorem isMultilinear_one : IsMultilinear (1 : FreeAlgebra R X) :=
  ⟨∅, isMultilinearOn_one_empty⟩

@[simp] theorem isMultilinear_ι (x : X) : IsMultilinear (ι R x) :=
  ⟨{x}, isMultilinearOn_ι_singleton x⟩

/-- Every word in the support of a multilinear polynomial is duplicate-free. -/
theorem IsMultilinear.nodup {f : FreeAlgebra R X} (hf : IsMultilinear f) {w : FreeMonoid X}
    (hw : wordCoeff f w ≠ 0) : w.toList.Nodup := let ⟨_, hS⟩ := hf; (hS w hw).1

theorem IsMultilinear.smul (r : R) {f : FreeAlgebra R X} (hf : IsMultilinear f) :
    IsMultilinear (r • f) := let ⟨S, hS⟩ := hf; ⟨S, hS.smul r⟩

/-- Negative witness: over any nontrivial commutative semiring, `ι R x * ι R x` is not
multilinear. -/
theorem not_isMultilinear_ι_sq [Nontrivial R] (x : X) : ¬ IsMultilinear (ι R x * ι R x) := by
  classical
  rintro ⟨S, hS⟩
  have hne : wordCoeff (ι R x * ι R x) (FreeMonoid.ofList [x, x]) ≠ 0 := by
    rw [show ι R x * ι R x = (([x, x] : List X).map (ι R)).prod by simp,
      wordCoeff_list_prod_map_ι]; simp
  simpa using (hS _ hne).1

/-- Negative witness: over any nontrivial commutative semiring, a sum `ι R x + ι R y` of two
distinct variables is not homogeneous multilinear. -/
theorem not_isMultilinear_ι_add_ι [Nontrivial R] {x y : X} (hxy : x ≠ y) :
    ¬ IsMultilinear (ι R x + ι R y) := by
  classical
  rintro ⟨S, hS⟩
  have hx : wordCoeff (ι R x + ι R y) (FreeMonoid.of x) ≠ 0 := by
    rw [wordCoeff_add, wordCoeff_ι, wordCoeff_ι]; simp [hxy]
  have hy : wordCoeff (ι R x + ι R y) (FreeMonoid.of y) ≠ 0 := by
    rw [wordCoeff_add, wordCoeff_ι, wordCoeff_ι]; simp [hxy.symm]
  have hx_in_y : x ∈ (FreeMonoid.of y).toList := ((hS _ hy).2 x).mpr (((hS _ hx).2 x).mp (by simp))
  simp [hxy] at hx_in_y

end MultilinearPred

section MultilinearPredRing
variable {R X : Type*} [CommRing R]

theorem IsMultilinearOn.neg {S : Finset X} {f : FreeAlgebra R X} (hf : IsMultilinearOn S f) :
    IsMultilinearOn S (-f) := fun w hw ↦ hf w (neg_ne_zero.mp (by rwa [wordCoeff_neg] at hw))

theorem IsMultilinearOn.sub {S : Finset X} {f g : FreeAlgebra R X} (hf : IsMultilinearOn S f)
    (hg : IsMultilinearOn S g) : IsMultilinearOn S (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

end MultilinearPredRing

/-! ### 2. Vandermonde Multihomogeneous Closure and Char-0 Multilinearization -/

section VandermondeAndLinearization

private lemma smul_mem_twoSidedIdeal {R X : Type*} [CommRing R]
    {I : TwoSidedIdeal (FreeAlgebra R X)} (c : R) {f : FreeAlgebra R X} (hf : f ∈ I) :
    c • f ∈ I := Algebra.smul_def c f ▸ I.mul_mem_left _ _ hf

private noncomputable def scaleVar {F X : Type*} [Field F] (x : X) (c : F) :
    FreeAlgebra F X →ₐ[F] FreeAlgebra F X := by
  classical exact FreeAlgebra.lift F fun z : X ↦ if z = x then c • ι F x else ι F z

private lemma scaleVar_list_prod {F X : Type*} [Field F] [DecidableEq X]
    (x : X) (c : F) (l : List X) :
    scaleVar x c ((l.map (ι F)).prod) = c ^ l.count x • (l.map (ι F)).prod := by
  have hdef : ∀ z : X, scaleVar x c (ι F z) = if z = x then c • ι F x else ι F z := fun z ↦ by
    unfold scaleVar; rw [lift_ι_apply]; congr!
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, map_mul, hdef a, ih, List.count_cons]
    by_cases hax : a = x
    · subst hax; simp only [↓reduceIte, beq_self_eq_true, smul_mul_smul_comm, pow_succ']
    · simp only [hax, ↓reduceIte, beq_iff_eq, Algebra.mul_smul_comm, add_zero]

private lemma freeAlgebra_ext_wordCoeff {R X : Type*} [CommSemiring R]
    {f g : FreeAlgebra R X} (h : ∀ w : FreeMonoid X, wordCoeff f w = wordCoeff g w) : f = g :=
  equivMonoidAlgebraFreeMonoid.injective (MonoidAlgebra.ext (Finsupp.ext fun w ↦ by
    simpa [wordCoeff_def] using h w))

private lemma multiVarProj_single_mem_of_isTIdeal {F X : Type*} [Field F] [Infinite F]
    {I : TwoSidedIdeal (FreeAlgebra F X)} (hI : IsTIdeal I)
    (x : X) (k : ℕ) {g : FreeAlgebra F X} (hg : g ∈ I) :
    multiVarProj (fun _ : Fin 1 ↦ x) (fun _ ↦ k) g ∈ I := by
  classical
  set D := g.varDegree x
  by_cases hk : k < D + 1
  · let α : Fin (D + 1) → F := fun i ↦ Infinite.natEmbedding F i.1
    let V : Matrix (Fin (D + 1)) (Fin (D + 1)) F := Matrix.vandermonde α
    have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V <| isUnit_iff_ne_zero.mpr <|
      Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h ↦
        Fin.ext ((Infinite.natEmbedding F).injective h)
    have hsum : g = ∑ j : Fin (D + 1), multiVarProj (fun _ : Fin 1 ↦ x) (fun _ ↦ j.1) g := by
      refine freeAlgebra_ext_wordCoeff fun w ↦ ?_; rw [wordCoeff_sum]
      by_cases hgw : wordCoeff g w = 0
      · rw [hgw]; exact (Finset.sum_eq_zero fun _ _ ↦ by
          rw [wordCoeff_multiVarProj]; split_ifs <;> simp [hgw]).symm
      · rw [Finset.sum_eq_single ⟨FreeMonoid.varDegree x w,
          Nat.lt_succ_of_le (varDegree_le_iff.mp le_rfl w hgw)⟩
          (fun j _ hne ↦ by
            rw [wordCoeff_multiVarProj]; split_ifs with h
            · exact absurd (Fin.ext (h 0).symm) hne
            · rfl)
          (fun h ↦ absurd (Finset.mem_univ _) h), wordCoeff_multiVarProj]; simp
    have hscale : ∀ c : F, scaleVar x c g = ∑ j : Fin (D + 1),
        (c ^ j.1) • multiVarProj (fun _ : Fin 1 ↦ x) (fun _ ↦ j.1) g := fun c ↦ by
      conv_lhs => rw [hsum]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      set h := multiVarProj (fun _ : Fin 1 ↦ x) (fun _ ↦ j.1) g
      conv_lhs => rw [eq_sum_wordCoeff_list_prod_map_ι h]
      conv_rhs => rw [eq_sum_wordCoeff_list_prod_map_ι h]
      rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [map_smul, scaleVar_list_prod, smul_comm, ← FreeMonoid.varDegree_def,
        show FreeMonoid.varDegree x w = j.1 by
          have hw' : wordCoeff h w ≠ 0 := by
            simpa [wordCoeff_def] using Finsupp.mem_support_iff.mp hw
          rw [wordCoeff_multiVarProj] at hw'
          by_contra hne; exact hw' (ite_eq_right fun hall ↦ hne (hall 0))]
    let k' : Fin (D + 1) := ⟨k, hk⟩
    have heq : ∑ i : Fin (D + 1), V⁻¹ k' i • scaleVar x (α i) g =
        multiVarProj (fun _ : Fin 1 ↦ x) (fun _ ↦ k) g := by
      simp_rw [hscale, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have : ∀ j : Fin (D + 1), ∑ i : Fin (D + 1), (V⁻¹ k' i * α i ^ j.1) •
            multiVarProj (fun _ : Fin 1 ↦ x) (fun _ ↦ j.1) g =
          (V⁻¹ * V) k' j • multiVarProj (fun _ : Fin 1 ↦ x) (fun _ ↦ j.1) g :=
        fun _ ↦ by rw [← Finset.sum_smul]; rfl
      simp_rw [this, hinv]; simp [Matrix.one_apply, k']
    exact heq ▸ sum_mem fun i _ ↦ smul_mem_twoSidedIdeal _ (hI (scaleVar x (α i)) g hg)
  · suffices multiVarProj (fun _ : Fin 1 ↦ x) (fun _ ↦ k) g = 0 from this ▸ zero_mem I
    refine freeAlgebra_ext_wordCoeff fun w ↦ ?_; rw [wordCoeff_multiVarProj, wordCoeff_zero]
    by_cases hgw : wordCoeff g w = 0
    · simp [hgw]
    · have := varDegree_le_iff.mp (le_rfl : g.varDegree x ≤ D) w hgw
      rw [ite_eq_right]; intro hall; have := hall 0; omega

/-- **Vandermonde multihomogeneous closure**: over any infinite field `F`, every $T$-ideal `I` of
`FreeAlgebra F X` is multihomogeneous (contains every multidegree component
`FreeAlgebra.multidegreePart f d` of every `f ∈ I`). -/
theorem isMultihomogeneous_of_isTIdeal {F X : Type*} [Field F] [Infinite F]
    {I : TwoSidedIdeal (FreeAlgebra F X)} (hI : IsTIdeal I) : IsMultihomogeneous I := by
  classical
  intro f hf d
  let Svars : Finset X := d.support ∪
    (equivMonoidAlgebraFreeMonoid f).coeff.support.biUnion (fun w ↦ w.toList.toFinset)
  have hrec : ∀ (L : List X) (g : FreeAlgebra F X), g ∈ I →
      ∃ h ∈ I, ∀ w : FreeMonoid X, wordCoeff h w =
        if (∀ x ∈ L, FreeMonoid.varDegree x w = d x) then wordCoeff g w else 0 := fun L ↦ by
    induction L with
    | nil => exact fun g hg ↦ ⟨g, hg, fun _ ↦ by simp⟩
    | cons x xs ih =>
      intro g hg
      obtain ⟨h, hh_mem, hh_wc⟩ := ih _ (multiVarProj_single_mem_of_isTIdeal hI x (d x) hg)
      refine ⟨h, hh_mem, fun w ↦ ?_⟩; rw [hh_wc w, wordCoeff_multiVarProj]
      by_cases hx : FreeMonoid.varDegree x w = d x <;>
        by_cases hxs : ∀ z ∈ xs, FreeMonoid.varDegree z w = d z <;> simp [hx, hxs]
  obtain ⟨h, hh_mem, hh_wc⟩ := hrec Svars.toList f hf
  suffices h = multidegreePart f d from this ▸ hh_mem
  refine freeAlgebra_ext_wordCoeff fun w ↦ ?_; rw [hh_wc w, wordCoeff_multidegreePart]
  by_cases hfw : wordCoeff f w = 0
  · simp [hfw]
  · have hiff : (∀ x ∈ Svars.toList, FreeMonoid.varDegree x w = d x) ↔ w.wordMultidegree = d := by
      refine ⟨fun hall ↦ ?_, fun hwd x _ ↦ by simpa using congrArg (fun p ↦ p x) hwd⟩
      ext z; rw [FreeMonoid.wordMultidegree_apply]
      by_cases hzS : z ∈ Svars
      · exact hall z (Finset.mem_toList.mpr hzS)
      · have hmem : z ∉ w.toList := fun hm ↦ hzS <| Finset.mem_union_right _ <|
          Finset.mem_biUnion.mpr ⟨w, Finsupp.mem_support_iff.mpr hfw, List.mem_toFinset.mpr hm⟩
        rw [FreeMonoid.varDegree_eq_zero_iff.mpr hmem,
          Finsupp.notMem_support_iff.mp fun hm ↦ hzS (Finset.mem_union_left _ hm)]
    by_cases hwd : w.wordMultidegree = d
    · rw [ite_eq_left (hiff.mpr hwd), ite_eq_left hwd]
    · rw [ite_eq_right (mt hiff.mp hwd), ite_eq_right hwd]

private lemma multidegreePart_sum {R X ι : Type*} [CommSemiring R]
    (s : Finset ι) (g : ι → FreeAlgebra R X) (d : X →₀ ℕ) :
    multidegreePart (∑ i ∈ s, g i) d = ∑ i ∈ s, multidegreePart (g i) d := by
  classical
  refine freeAlgebra_ext_wordCoeff fun w ↦ ?_
  simp only [wordCoeff_multidegreePart, wordCoeff_sum]; split_ifs <;> simp

private lemma multidegreePart_smul {R X : Type*} [CommSemiring R]
    (c : R) (g : FreeAlgebra R X) (d : X →₀ ℕ) :
    multidegreePart (c • g) d = c • multidegreePart g d := by
  classical
  refine freeAlgebra_ext_wordCoeff fun w ↦ ?_
  simp only [wordCoeff_multidegreePart, wordCoeff_smul]; split_ifs <;> simp

private lemma multidegreePart_list_prod {R X : Type*} [CommSemiring R] [DecidableEq X]
    (l : List X) (d : X →₀ ℕ) :
    multidegreePart ((l.map (ι R)).prod) d =
      if (FreeMonoid.ofList l).wordMultidegree = d then (l.map (ι R)).prod else 0 := by
  classical
  refine freeAlgebra_ext_wordCoeff fun w ↦ ?_
  rw [wordCoeff_multidegreePart, apply_ite (wordCoeff · w), wordCoeff_zero,
    wordCoeff_list_prod_map_ι]
  by_cases hw : w.toList = l
  · obtain rfl : w = FreeMonoid.ofList l := FreeMonoid.ext (by simpa using hw); simp
  · simp [hw]

private lemma multidegreePart_ι_mul {R X : Type*} [CommSemiring R]
    (a : X) (h : FreeAlgebra R X) (d : X →₀ ℕ) :
    multidegreePart (ι R a * h) d =
      if d a = 0 then 0 else ι R a * multidegreePart h (d - Finsupp.single a 1) := by
  classical
  conv_lhs => rw [eq_sum_wordCoeff_list_prod_map_ι h]
  rw [Finset.mul_sum, multidegreePart_sum]
  by_cases hda : d a = 0
  · rw [ite_eq_left hda]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [Algebra.mul_smul_comm, multidegreePart_smul,
      show ι R a * (w.toList.map (ι R)).prod = ((a :: w.toList).map (ι R)).prod from rfl,
      multidegreePart_list_prod, ite_eq_right fun heq ↦ by
        have := congrArg (fun p : X →₀ ℕ ↦ p a) heq
        simp [FreeMonoid.ofList_cons, FreeMonoid.wordMultidegree_mul, hda] at this, smul_zero]
  · rw [ite_eq_right hda]; conv_rhs => rw [eq_sum_wordCoeff_list_prod_map_ι h]
    rw [multidegreePart_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Algebra.mul_smul_comm, multidegreePart_smul, multidegreePart_smul,
      show ι R a * (w.toList.map (ι R)).prod = ((a :: w.toList).map (ι R)).prod from rfl,
      multidegreePart_list_prod, multidegreePart_list_prod]
    simp only [FreeMonoid.ofList_cons, FreeMonoid.wordMultidegree_mul,
      FreeMonoid.wordMultidegree_of, FreeMonoid.ofList_toList]
    have hiff : Finsupp.single a 1 + w.wordMultidegree = d ↔
        w.wordMultidegree = d - Finsupp.single a 1 := by
      simp only [Finsupp.ext_iff, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      refine forall_congr' fun z ↦ by
        by_cases haz : a = z
        · subst haz; simp only [↓reduceIte]; omega
        · simp only [haz, ↓reduceIte, zero_add, tsub_zero]
    by_cases hc : Finsupp.single a 1 + w.wordMultidegree = d
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), Algebra.mul_smul_comm]; rfl
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]; simp

private lemma finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical induction s using Finset.induction_on <;> simp [*]

private noncomputable def substVarSum {F X : Type*} [Field F] (x : X) {m : ℕ} (y : Fin m → X) :
    FreeAlgebra F X →ₐ[F] FreeAlgebra F X := by
  classical exact FreeAlgebra.lift F fun z : X ↦ if z = x then ∑ k : Fin m, ι F (y k) else ι F z

private lemma rename_multidegreePart_substVarSum_list {F X : Type*} [Field F] [DecidableEq X]
    (x : X) {m : ℕ} {y : Fin m → X} (hy : Function.Injective y) (hyx : ∀ k, y k ≠ x)
    (l : List X) (hl : ∀ k : Fin m, y k ∉ l) (S : Finset (Fin m)) (hcard : l.count x = S.card) :
    rename (fun z ↦ if ∃ k : Fin m, y k = z then x else z)
      (multidegreePart (substVarSum x y ((l.map (ι F)).prod))
        ((FreeMonoid.ofList l).wordMultidegree.erase x + ∑ k ∈ S, Finsupp.single (y k) 1)) =
      (S.card.factorial : F) • (l.map (ι F)).prod := by
  have hsub : ∀ z : X, substVarSum (F := F) x y (ι F z) =
      if z = x then ∑ k : Fin m, ι F (y k) else ι F z := fun z ↦ by
    unfold substVarSum; rw [lift_ι_apply]; congr!
  let dOf : List X → Finset (Fin m) → (X →₀ ℕ) := fun u T ↦
    (FreeMonoid.ofList u).wordMultidegree.erase x + ∑ k ∈ T, Finsupp.single (y k) 1
  induction l generalizing S with
  | nil =>
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hcard.symm
    simp only [List.map_nil, List.prod_nil, map_one, FreeMonoid.ofList_nil,
      FreeMonoid.wordMultidegree_one, Finsupp.erase_zero, Finset.sum_empty, add_zero,
      Finset.card_empty, Nat.factorial_zero, Nat.cast_one, one_smul]
    rw [show (1 : FreeAlgebra F X) = (([] : List X).map (ι F)).prod from rfl,
      multidegreePart_list_prod]; simp
  | cons a as ih =>
    have has : ∀ k : Fin m, y k ∉ as := fun k hm ↦ hl k (List.mem_cons_of_mem a hm)
    change rename _ (multidegreePart (substVarSum x y (((a :: as).map (ι F)).prod))
      (dOf (a :: as) S)) = _
    rw [List.map_cons, List.prod_cons, map_mul, hsub a]
    by_cases hax : a = x
    · subst hax; rw [ite_eq_left rfl, Finset.sum_mul, multidegreePart_sum, map_sum]
      have hcnt : as.count a + 1 = S.card := by simpa [List.count_cons_self] using hcard
      have hterm : ∀ k : Fin m, rename (fun z ↦ if ∃ j : Fin m, y j = z then a else z)
            (multidegreePart (ι F (y k) * substVarSum a y ((as.map (ι F)).prod))
              (dOf (a :: as) S)) =
          if k ∈ S then ((S.card - 1).factorial : F) • (ι F a * (as.map (ι F)).prod) else 0 :=
        fun k ↦ by
          rw [multidegreePart_ι_mul]
          by_cases hkS : k ∈ S
          · have hds : dOf (a :: as) S = dOf as (S.erase k) + Finsupp.single (y k) 1 := by
              simp only [dOf, FreeMonoid.ofList_cons, FreeMonoid.wordMultidegree_mul,
                FreeMonoid.wordMultidegree_of, Finsupp.erase_add, Finsupp.erase_single, zero_add,
                ← Finset.sum_erase_add _ _ hkS, add_assoc]
            rw [hds, add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same,
              ite_eq_right (Nat.succ_ne_zero _), ite_eq_left hkS, map_mul, rename_ι,
              ite_eq_left ⟨k, rfl⟩,
              ih has (S.erase k) (by rw [Finset.card_erase_of_mem hkS]; omega),
              Finset.card_erase_of_mem hkS, Algebra.mul_smul_comm]
          · have h0 : dOf (a :: as) S (y k) = 0 := by
              simp only [dOf, Finsupp.add_apply, finsupp_sum_apply, Finsupp.erase_apply,
                ite_eq_right (hyx k), FreeMonoid.wordMultidegree_apply, FreeMonoid.varDegree_def,
                List.count_eq_zero.mpr (hl k), zero_add]
              exact Finset.sum_eq_zero fun j hj ↦
                Finsupp.single_eq_of_ne fun h ↦ hkS (by rw [hy h]; exact hj)
            rw [h0, ite_eq_left rfl, map_zero, ite_eq_right hkS]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul F, smul_smul]
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show S.card ≠ 0 by omega)
      rw [ht, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
    · have hdn : dOf (a :: as) S = dOf as S + Finsupp.single a 1 := by
        simp only [dOf, FreeMonoid.ofList_cons, FreeMonoid.wordMultidegree_mul,
          FreeMonoid.wordMultidegree_of, Finsupp.erase_add,
          Finsupp.erase_single_ne (Ne.symm hax)]; abel
      rw [ite_eq_right hax, multidegreePart_ι_mul, hdn, add_tsub_cancel_right, Finsupp.add_apply,
        Finsupp.single_eq_same, ite_eq_right (Nat.succ_ne_zero _), map_mul, rename_ι,
        ite_eq_right (fun ⟨k, hk⟩ ↦ hl k (hk ▸ List.mem_cons_self)),
        ih has S (by simpa [List.count_cons, beq_eq_false_iff_ne.mpr hax] using hcard),
        Algebra.mul_smul_comm]

/-- **Characteristic-zero multilinearization of $T$-ideals**: over a field `F` of characteristic
zero and an infinite variable type `X`, every $T$-ideal `I` of `FreeAlgebra F X` is generated as a
$T$-ideal by its multilinear polynomials. -/
theorem isTIdeal_eq_tIdealSpan_multilinear {F X : Type*} [Field F] [CharZero F] [Infinite X]
    {I : TwoSidedIdeal (FreeAlgebra F X)} (hI : IsTIdeal I) :
    I = tIdealSpan F {g ∈ I | IsMultilinear g} := by
  classical
  let _ : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  refine le_antisymm ?_ ((tIdealSpan_le_iff hI).mpr fun _ hg ↦ hg.1)
  set J := tIdealSpan F {g ∈ I | IsMultilinear g}; have hJT : IsTIdeal J := isTIdeal_tIdealSpan _
  have hhom : ∀ (n : ℕ) (d : X →₀ ℕ), (∑ z ∈ d.support, (d z - 1)) = n →
      ∀ f ∈ I, f ∈ multidegreeGrading F X d → f ∈ J := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hn f hf hfd
      by_cases hlin : ∀ z ∈ d.support, d z ≤ 1
      · refine subset_tIdealSpan ⟨hf, d.support, isMultilinearOn_iff_varDegree.mpr fun w hw z ↦ ?_⟩
        rw [← FreeMonoid.wordMultidegree_apply, hfd w hw]
        by_cases hz : z ∈ d.support
        · have := hlin z hz; have := Finsupp.mem_support_iff.mp hz; rw [ite_eq_left hz]; omega
        · rw [ite_eq_right hz, Finsupp.notMem_support_iff.mp hz]
      · push Not at hlin; obtain ⟨x, hx_supp, hx_gt⟩ := hlin; set m := d x
        obtain ⟨T, hTsub, hTcard⟩ := d.support.finite_toSet.infinite_compl.exists_subset_card_eq m
        let eT : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
        let y : Fin m → X := fun k ↦ (eT k).1
        have hy_inj : Function.Injective y := Subtype.val_injective.comp eT.injective
        have hy_not : ∀ k : Fin m, y k ∉ d.support := fun k ↦ hTsub (eT k).2
        have hyx : ∀ k : Fin m, y k ≠ x := fun k h ↦ hy_not k (h ▸ hx_supp)
        let d' : X →₀ ℕ := d.erase x + ∑ k : Fin m, Finsupp.single (y k) 1
        have hd'_apply : ∀ z : X, d' z =
            if z = x then 0 else if ∃ k : Fin m, y k = z then 1 else d z := fun z ↦ by
          simp only [d', Finsupp.add_apply, finsupp_sum_apply, Finsupp.erase_apply,
            Finsupp.single_apply]
          by_cases hzx : z = x
          · subst hzx; simp [Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hyx k)]
          · rw [ite_eq_right hzx, ite_eq_right hzx]; by_cases hzy : ∃ k : Fin m, y k = z
            · obtain ⟨k, rfl⟩ := hzy
              rw [ite_eq_left ⟨k, rfl⟩, Finsupp.notMem_support_iff.mp (hy_not k), zero_add,
                Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right fun h ↦ hjk (hy_inj h))
                  (fun h ↦ absurd (Finset.mem_univ k) h)]; simp
            · rw [ite_eq_right hzy,
                Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hzy ⟨k, h⟩, add_zero]
        let g := multidegreePart (substVarSum x y f) d'
        have hexcess : (∑ z ∈ d'.support, (d' z - 1)) < n := by
          rw [← hn]; let U := d'.support ∪ d.support
          rw [Finset.sum_subset (Finset.subset_union_left : d'.support ⊆ U) fun z _ hz ↦ by
              rw [Finsupp.notMem_support_iff.mp hz]; rfl,
            Finset.sum_subset (Finset.subset_union_right : d.support ⊆ U) fun z _ hz ↦ by
              rw [Finsupp.notMem_support_iff.mp hz]; rfl]
          refine Finset.sum_lt_sum (fun z _ ↦ by rw [hd'_apply z]; split_ifs <;> omega)
            ⟨x, Finset.mem_union_right _ hx_supp, by rw [hd'_apply x, ite_eq_left rfl]; omega⟩
        have hgJ : g ∈ J := ih _ hexcess d' rfl g
          (isMultihomogeneous_of_isTIdeal hI _ (hI (substVarSum x y) f hf) d')
          (multidegreePart_mem_multidegreeGrading _ _)
        let coll : X → X := fun z ↦ if ∃ k : Fin m, y k = z then x else z
        have hcoll : rename coll g = (m.factorial : F) • f := by
          conv_lhs => rw [show g = multidegreePart (substVarSum x y f) d' from rfl,
            eq_sum_wordCoeff_list_prod_map_ι f]
          conv_rhs => rw [eq_sum_wordCoeff_list_prod_map_ι f]
          rw [map_sum, multidegreePart_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [map_smul, multidegreePart_smul, map_smul, smul_comm]; congr 1
          have hwd : w.wordMultidegree = d := hfd w (Finsupp.mem_support_iff.mp hw)
          have hwy : ∀ k : Fin m, y k ∉ w.toList := fun k hm ↦ hy_not k <| by
            rw [Finsupp.mem_support_iff, ← hwd, FreeMonoid.wordMultidegree_apply]
            exact Nat.pos_iff_ne_zero.mp (FreeMonoid.one_le_varDegree_iff.mpr hm)
          simpa [FreeMonoid.ofList_toList, hwd, d'] using
            rename_multidegreePart_substVarSum_list (F := F) x hy_inj hyx w.toList hwy Finset.univ
              (by rw [Finset.card_univ, Fintype.card_fin, ← FreeMonoid.varDegree_def,
                ← FreeMonoid.wordMultidegree_apply, hwd])
        have hinv : (m.factorial : F)⁻¹ • ((m.factorial : F) • f) = f := by
          rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]
        exact hinv ▸ smul_mem_twoSidedIdeal _ (hcoll ▸ hJT (rename coll) g hgJ)
  intro f hf; rw [← sum_multidegreePart_support f]
  exact sum_mem fun d _ ↦ hhom _ d rfl _ (isMultihomogeneous_of_isTIdeal hI f hf d)
    (multidegreePart_mem_multidegreeGrading f d)

end VandermondeAndLinearization

end FreeAlgebra

namespace Algebra

/-- **Characteristic-zero multilinearization of `Algebra.tIdeal`**: over a field `F` of
characteristic zero and an infinite alphabet `X`, the verbal $T$-ideal `Algebra.tIdeal F X A` of
any `F`-algebra `A` is generated as a $T$-ideal by its multilinear identities. -/
theorem tIdeal_eq_tIdealSpan_multilinear (F X A : Type*) [Field F] [CharZero F] [Infinite X]
    [Ring A] [Algebra F A] :
    tIdeal F X A = FreeAlgebra.tIdealSpan F {g ∈ tIdeal F X A | FreeAlgebra.IsMultilinear g} :=
  FreeAlgebra.isTIdeal_eq_tIdealSpan_multilinear isTIdeal_tIdeal

end Algebra
