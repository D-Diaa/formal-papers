module

public import PaperLib.Algebra.Lie.LieTripleSystem.Cohomology.Basic
public import PaperLib.Algebra.Lie.LieTripleSystem.Cohomology.Coboundary
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Yamaguti Cohomology Complex of Lie Triple Systems

Formalization of the Cartan commutation formula, cochain complex identity `δ² = 0`, explicit
cohomology modules `PaperLib.LinearMap.YamagutiCohomology`, and categorical cochain complex
`PaperLib.LinearMap.yamagutiCochainComplex` for Lie triple systems `(L, b)` over an arbitrary
commutative ring `R` with coefficients in a representation `(V, θ)`.

## Main definitions

- `PaperLib.LinearMap.yamagutiCocycleSubmodule`,
  `PaperLib.LinearMap.yamagutiCoboundarySubmodule`
- `PaperLib.LinearMap.YamagutiCohomology`, `PaperLib.LinearMap.mkYamagutiCohomology`
- `PaperLib.LinearMap.yamagutiCochainComplex`,
  `PaperLib.LinearMap.yamagutiCategoryCohomology`

## Main results

- `PaperLib.LinearMap.yamagutiLieDeriv_coboundaryStep`
- `PaperLib.LinearMap.yamagutiCoboundaryStep_apply_apply`,
  `PaperLib.LinearMap.yamagutiCoboundaryStep_comp_eq_zero`
- `PaperLib.LinearMap.mkYamagutiCohomology_eq_zero_iff_zero`,
  `PaperLib.LinearMap.mkYamagutiCohomology_eq_zero_iff_succ`,
  `PaperLib.LinearMap.mkYamagutiCohomology_eq_iff_succ`
- `PaperLib.LinearMap.yamagutiCochainComplex_d_succ`

## References

- K. Yamaguti, *On the Cohomology Space of Lie Triple System*, Kumamoto J. Sci. Ser. A 5 (1960),
  44–52.
- B. Harris, *Cohomology of Lie Triple Systems and Lie Algebras With Involution*,
  Trans. Amer. Math. Soc. 98 (1961), 148–162. DOI: 10.1090/s0002-9947-1961-0120313-0.
- S. Okubo and N. Kamiya, *Jordan-Lie Super Algebra and Jordan-Lie Triple System*, J. Algebra 198
  (1997), 388–411. DOI: 10.1006/jabr.1997.7144.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994. DOI: 10.1017/cbo9781139644136.
- S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics 34, American Mathematical Society, 2001. DOI: 10.1090/gsm/034.
-/

public section

namespace PaperLib

namespace LinearMap

open _root_.LinearMap (IsLieTripleSystem isLieTripleSystem_iff)

section YamagutiComplex

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V] [Module R V]

private lemma yamagutiRawLieDeriv_termA
    (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) (m : ℕ) (a c : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ L) V) (x : Fin (2 * m + 3) → L) :
    (tripleStructureOp θ a c
        (θ (x ⟨2 * m + 1, by omega⟩) (x ⟨2 * m + 2, by omega⟩)
          (f (x ∘ yamagutiPrefixIdx m))) -
      ∑ r : Fin (2 * m + 3),
        θ ((Function.update x r (b a c (x r))) ⟨2 * m + 1, by omega⟩)
          ((Function.update x r (b a c (x r))) ⟨2 * m + 2, by omega⟩)
          (f ((Function.update x r (b a c (x r))) ∘ yamagutiPrefixIdx m))) -
    (θ (x ⟨2 * m + 1, by omega⟩) (x ⟨2 * m + 2, by omega⟩)
        (tripleStructureOp θ a c (f (x ∘ yamagutiPrefixIdx m)) -
          ∑ q : Fin (2 * m + 1),
            f (Function.update (x ∘ yamagutiPrefixIdx m) q
              (b a c ((x ∘ yamagutiPrefixIdx m) q))))) = 0 := by
  rw [← Fintype.sum_equiv (yamagutiPrefixSplitEquiv m) _ _ fun _ ↦ rfl]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, yamagutiPrefixSplitEquiv_inl,
    yamagutiPrefixSplitEquiv_inr_zero, yamagutiPrefixSplitEquiv_inr_one]
  have hsumq :
      (∑ q : Fin (2 * m + 1),
        θ ((Function.update x (yamagutiPrefixIdx m q) (b a c (x (yamagutiPrefixIdx m q))))
            ⟨2 * m + 1, by omega⟩)
          ((Function.update x (yamagutiPrefixIdx m q) (b a c (x (yamagutiPrefixIdx m q))))
            ⟨2 * m + 2, by omega⟩)
          (f ((Function.update x (yamagutiPrefixIdx m q)
            (b a c (x (yamagutiPrefixIdx m q)))) ∘ yamagutiPrefixIdx m))) =
      ∑ q : Fin (2 * m + 1),
        θ (x ⟨2 * m + 1, by omega⟩) (x ⟨2 * m + 2, by omega⟩)
          (f (Function.update (x ∘ yamagutiPrefixIdx m) q
            (b a c ((x ∘ yamagutiPrefixIdx m) q)))) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hne1 : yamagutiPrefixIdx m q ≠ ⟨2 * m + 1, by omega⟩ :=
      fun h ↦ (yamagutiPrefixIdx_notMem_right m).1 ⟨q, h⟩
    have hne2 : yamagutiPrefixIdx m q ≠ ⟨2 * m + 2, by omega⟩ :=
      fun h ↦ (yamagutiPrefixIdx_notMem_right m).2 ⟨q, h⟩
    rw [Function.update_of_ne hne1.symm, Function.update_of_ne hne2.symm,
      update_comp_embedding (yamagutiPrefixIdx m) x q]
    rfl
  have h0 :
      θ ((Function.update x ⟨2 * m + 1, by omega⟩ (b a c (x ⟨2 * m + 1, by omega⟩)))
          ⟨2 * m + 1, by omega⟩)
        ((Function.update x ⟨2 * m + 1, by omega⟩ (b a c (x ⟨2 * m + 1, by omega⟩)))
          ⟨2 * m + 2, by omega⟩)
        (f ((Function.update x ⟨2 * m + 1, by omega⟩ (b a c (x ⟨2 * m + 1, by omega⟩))) ∘
          yamagutiPrefixIdx m)) =
      θ (b a c (x ⟨2 * m + 1, by omega⟩)) (x ⟨2 * m + 2, by omega⟩)
        (f (x ∘ yamagutiPrefixIdx m)) := by
    rw [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff]),
      update_of_notMem_range_comp (yamagutiPrefixIdx m) x (yamagutiPrefixIdx_notMem_right m).1]
  have h1 :
      θ ((Function.update x ⟨2 * m + 2, by omega⟩ (b a c (x ⟨2 * m + 2, by omega⟩)))
          ⟨2 * m + 1, by omega⟩)
        ((Function.update x ⟨2 * m + 2, by omega⟩ (b a c (x ⟨2 * m + 2, by omega⟩)))
          ⟨2 * m + 2, by omega⟩)
        (f ((Function.update x ⟨2 * m + 2, by omega⟩ (b a c (x ⟨2 * m + 2, by omega⟩))) ∘
          yamagutiPrefixIdx m)) =
      θ (x ⟨2 * m + 1, by omega⟩) (b a c (x ⟨2 * m + 2, by omega⟩))
        (f (x ∘ yamagutiPrefixIdx m)) := by
    rw [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff]),
      update_of_notMem_range_comp (yamagutiPrefixIdx m) x (yamagutiPrefixIdx_notMem_right m).2]
  rw [hsumq, h0, h1, map_sub, map_sum]
  have hderiv := hθ.deriv_apply a c (x ⟨2 * m + 1, by omega⟩) (x ⟨2 * m + 2, by omega⟩)
    (f (x ∘ yamagutiPrefixIdx m))
  rw [← neg_zero, ← hderiv]
  abel

private lemma yamagutiRawLieDeriv_termB
    (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) (m : ℕ) (a c : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ L) V) (x : Fin (2 * m + 3) → L) :
    (tripleStructureOp θ a c
        (θ (x ⟨2 * m, by omega⟩) (x ⟨2 * m + 2, by omega⟩) (f (x ∘ yamagutiSnocIdx m))) -
      ∑ r : Fin (2 * m + 3),
        θ ((Function.update x r (b a c (x r))) ⟨2 * m, by omega⟩)
          ((Function.update x r (b a c (x r))) ⟨2 * m + 2, by omega⟩)
          (f ((Function.update x r (b a c (x r))) ∘ yamagutiSnocIdx m))) -
    (θ (x ⟨2 * m, by omega⟩) (x ⟨2 * m + 2, by omega⟩)
        (tripleStructureOp θ a c (f (x ∘ yamagutiSnocIdx m)) -
          ∑ q : Fin (2 * m + 1),
            f (Function.update (x ∘ yamagutiSnocIdx m) q
              (b a c ((x ∘ yamagutiSnocIdx m) q))))) = 0 := by
  rw [← Fintype.sum_equiv (yamagutiSnocSplitEquiv m) _ _ fun _ ↦ rfl]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, yamagutiSnocSplitEquiv_inl,
    yamagutiSnocSplitEquiv_inr_zero, yamagutiSnocSplitEquiv_inr_one]
  have hsumq :
      (∑ q : Fin (2 * m + 1),
        θ ((Function.update x (yamagutiSnocIdx m q) (b a c (x (yamagutiSnocIdx m q))))
            ⟨2 * m, by omega⟩)
          ((Function.update x (yamagutiSnocIdx m q) (b a c (x (yamagutiSnocIdx m q))))
            ⟨2 * m + 2, by omega⟩)
          (f ((Function.update x (yamagutiSnocIdx m q)
            (b a c (x (yamagutiSnocIdx m q)))) ∘ yamagutiSnocIdx m))) =
      ∑ q : Fin (2 * m + 1),
        θ (x ⟨2 * m, by omega⟩) (x ⟨2 * m + 2, by omega⟩)
          (f (Function.update (x ∘ yamagutiSnocIdx m) q
            (b a c ((x ∘ yamagutiSnocIdx m) q)))) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hne1 : yamagutiSnocIdx m q ≠ ⟨2 * m, by omega⟩ :=
      fun h ↦ (yamagutiSnocIdx_notMem_right m).1 ⟨q, h⟩
    have hne2 : yamagutiSnocIdx m q ≠ ⟨2 * m + 2, by omega⟩ :=
      fun h ↦ (yamagutiSnocIdx_notMem_right m).2 ⟨q, h⟩
    rw [Function.update_of_ne hne1.symm, Function.update_of_ne hne2.symm,
      update_comp_embedding (yamagutiSnocIdx m) x q]
    rfl
  have h0 :
      θ ((Function.update x ⟨2 * m, by omega⟩ (b a c (x ⟨2 * m, by omega⟩)))
          ⟨2 * m, by omega⟩)
        ((Function.update x ⟨2 * m, by omega⟩ (b a c (x ⟨2 * m, by omega⟩)))
          ⟨2 * m + 2, by omega⟩)
        (f ((Function.update x ⟨2 * m, by omega⟩ (b a c (x ⟨2 * m, by omega⟩))) ∘
          yamagutiSnocIdx m)) =
      θ (b a c (x ⟨2 * m, by omega⟩)) (x ⟨2 * m + 2, by omega⟩)
        (f (x ∘ yamagutiSnocIdx m)) := by
    rw [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff]),
      update_of_notMem_range_comp (yamagutiSnocIdx m) x (yamagutiSnocIdx_notMem_right m).1]
  have h1 :
      θ ((Function.update x ⟨2 * m + 2, by omega⟩ (b a c (x ⟨2 * m + 2, by omega⟩)))
          ⟨2 * m, by omega⟩)
        ((Function.update x ⟨2 * m + 2, by omega⟩ (b a c (x ⟨2 * m + 2, by omega⟩)))
          ⟨2 * m + 2, by omega⟩)
        (f ((Function.update x ⟨2 * m + 2, by omega⟩ (b a c (x ⟨2 * m + 2, by omega⟩))) ∘
          yamagutiSnocIdx m)) =
      θ (x ⟨2 * m, by omega⟩) (b a c (x ⟨2 * m + 2, by omega⟩))
        (f (x ∘ yamagutiSnocIdx m)) := by
    rw [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff]),
      update_of_notMem_range_comp (yamagutiSnocIdx m) x (yamagutiSnocIdx_notMem_right m).2]
  rw [hsumq, h0, h1, map_sub, map_sum]
  have hderiv := hθ.deriv_apply a c (x ⟨2 * m, by omega⟩) (x ⟨2 * m + 2, by omega⟩)
    (f (x ∘ yamagutiSnocIdx m))
  rw [← neg_zero, ← hderiv]
  abel

private lemma yamagutiRawLieDeriv_termD
    (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) (m : ℕ) (a c : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ L) V)
    (x : Fin (2 * m + 3) → L) (i : Fin (m + 1)) :
    (tripleStructureOp θ a c
        (tripleStructureOp θ (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
          (f (x ∘ yamagutiOmitPairIdx i))) -
      ∑ r : Fin (2 * m + 3),
        tripleStructureOp θ ((Function.update x r (b a c (x r))) ⟨2 * i.1, by omega⟩)
          ((Function.update x r (b a c (x r))) ⟨2 * i.1 + 1, by omega⟩)
          (f ((Function.update x r (b a c (x r))) ∘ yamagutiOmitPairIdx i))) -
    (tripleStructureOp θ (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
        (tripleStructureOp θ a c (f (x ∘ yamagutiOmitPairIdx i)) -
          ∑ q : Fin (2 * m + 1),
            f (Function.update (x ∘ yamagutiOmitPairIdx i) q
              (b a c ((x ∘ yamagutiOmitPairIdx i) q))))) = 0 := by
  rw [← Fintype.sum_equiv (yamagutiPairSplitEquiv m i) _ _ fun _ ↦ rfl]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
    yamagutiPairSplitEquiv_inl_zero, yamagutiPairSplitEquiv_inl_one,
    yamagutiPairSplitEquiv_inr]
  have hsumq :
      (∑ q : Fin (2 * m + 1),
        tripleStructureOp θ
          ((Function.update x (yamagutiOmitPairIdx i q) (b a c (x (yamagutiOmitPairIdx i q))))
            ⟨2 * i.1, by omega⟩)
          ((Function.update x (yamagutiOmitPairIdx i q) (b a c (x (yamagutiOmitPairIdx i q))))
            ⟨2 * i.1 + 1, by omega⟩)
          (f ((Function.update x (yamagutiOmitPairIdx i q)
            (b a c (x (yamagutiOmitPairIdx i q)))) ∘ yamagutiOmitPairIdx i))) =
      ∑ q : Fin (2 * m + 1),
        tripleStructureOp θ (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
          (f (Function.update (x ∘ yamagutiOmitPairIdx i) q
            (b a c ((x ∘ yamagutiOmitPairIdx i) q)))) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hne1 : yamagutiOmitPairIdx i q ≠ ⟨2 * i.1, by omega⟩ :=
      fun h ↦ (yamagutiOmitPairIdx_notMem_pair i).1 ⟨q, h⟩
    have hne2 : yamagutiOmitPairIdx i q ≠ ⟨2 * i.1 + 1, by omega⟩ :=
      fun h ↦ (yamagutiOmitPairIdx_notMem_pair i).2 ⟨q, h⟩
    rw [Function.update_of_ne hne1.symm, Function.update_of_ne hne2.symm,
      update_comp_embedding (yamagutiOmitPairIdx i) x q]
    rfl
  have h0 :
      tripleStructureOp θ
          ((Function.update x ⟨2 * i.1, by omega⟩ (b a c (x ⟨2 * i.1, by omega⟩)))
            ⟨2 * i.1, by omega⟩)
          ((Function.update x ⟨2 * i.1, by omega⟩ (b a c (x ⟨2 * i.1, by omega⟩)))
            ⟨2 * i.1 + 1, by omega⟩)
          (f ((Function.update x ⟨2 * i.1, by omega⟩ (b a c (x ⟨2 * i.1, by omega⟩))) ∘
            yamagutiOmitPairIdx i)) =
      tripleStructureOp θ (b a c (x ⟨2 * i.1, by omega⟩)) (x ⟨2 * i.1 + 1, by omega⟩)
        (f (x ∘ yamagutiOmitPairIdx i)) := by
    rw [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff]),
      update_of_notMem_range_comp (yamagutiOmitPairIdx i) x
        (yamagutiOmitPairIdx_notMem_pair i).1]
  have h1 :
      tripleStructureOp θ
          ((Function.update x ⟨2 * i.1 + 1, by omega⟩ (b a c (x ⟨2 * i.1 + 1, by omega⟩)))
            ⟨2 * i.1, by omega⟩)
          ((Function.update x ⟨2 * i.1 + 1, by omega⟩ (b a c (x ⟨2 * i.1 + 1, by omega⟩)))
            ⟨2 * i.1 + 1, by omega⟩)
          (f ((Function.update x ⟨2 * i.1 + 1, by omega⟩ (b a c (x ⟨2 * i.1 + 1, by omega⟩))) ∘
            yamagutiOmitPairIdx i)) =
      tripleStructureOp θ (x ⟨2 * i.1, by omega⟩) (b a c (x ⟨2 * i.1 + 1, by omega⟩))
        (f (x ∘ yamagutiOmitPairIdx i)) := by
    rw [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff]),
      update_of_notMem_range_comp (yamagutiOmitPairIdx i) x
        (yamagutiOmitPairIdx_notMem_pair i).2]
  rw [hsumq, h0, h1, map_sub, map_sum]
  have hsderiv := DFunLike.congr_fun
    (hθ.structureOp_deriv a c (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩))
    (f (x ∘ yamagutiOmitPairIdx i))
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] at hsderiv
  rw [← neg_zero, ← hsderiv]
  abel

private lemma yamagutiRawLieDeriv_termBr
    {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} (hb : IsLieTripleSystem b)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (m : ℕ) (a c : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ L) V)
    (x : Fin (2 * m + 3) → L) (i : Fin (m + 1)) (k : Fin (2 * m + 1)) :
    (if 2 * i.1 ≤ k.1 then
      tripleStructureOp θ a c
        (f (Function.update (x ∘ yamagutiOmitPairIdx i) k
          (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
            ((x ∘ yamagutiOmitPairIdx i) k))))
    else 0) -
    (∑ r : Fin (2 * m + 3),
      if 2 * i.1 ≤ k.1 then
        f (Function.update ((Function.update x r (b a c (x r))) ∘ yamagutiOmitPairIdx i) k
          (b ((Function.update x r (b a c (x r))) ⟨2 * i.1, by omega⟩)
            ((Function.update x r (b a c (x r))) ⟨2 * i.1 + 1, by omega⟩)
            (((Function.update x r (b a c (x r))) ∘ yamagutiOmitPairIdx i) k)))
      else 0) -
    (if 2 * i.1 ≤ k.1 then
      tripleStructureOp θ a c
        (f (Function.update (x ∘ yamagutiOmitPairIdx i) k
          (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
            ((x ∘ yamagutiOmitPairIdx i) k)))) -
      ∑ q : Fin (2 * m + 1),
        f (Function.update
          (Function.update (x ∘ yamagutiOmitPairIdx i) k
            (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
              ((x ∘ yamagutiOmitPairIdx i) k)))
          q (b a c ((Function.update (x ∘ yamagutiOmitPairIdx i) k
            (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
              ((x ∘ yamagutiOmitPairIdx i) k))) q)))
    else 0) = 0 := by
  by_cases hk : 2 * i.1 ≤ k.1
  · simp only [hk, ↓reduceIte]
    rw [← Fintype.sum_equiv (yamagutiPairSplitEquiv m i) _ _ fun _ ↦ rfl]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
      yamagutiPairSplitEquiv_inl_zero, yamagutiPairSplitEquiv_inl_one,
      yamagutiPairSplitEquiv_inr]
    have hsumq :
        (∑ q : Fin (2 * m + 1),
          f (Function.update
            ((Function.update x (yamagutiOmitPairIdx i q) (b a c (x (yamagutiOmitPairIdx i q)))) ∘
              yamagutiOmitPairIdx i) k
            (b ((Function.update x (yamagutiOmitPairIdx i q)
                (b a c (x (yamagutiOmitPairIdx i q)))) ⟨2 * i.1, by omega⟩)
              ((Function.update x (yamagutiOmitPairIdx i q)
                (b a c (x (yamagutiOmitPairIdx i q)))) ⟨2 * i.1 + 1, by omega⟩)
              (((Function.update x (yamagutiOmitPairIdx i q)
                (b a c (x (yamagutiOmitPairIdx i q)))) ∘ yamagutiOmitPairIdx i) k)))) -
        (∑ q : Fin (2 * m + 1),
          f (Function.update
            (Function.update (x ∘ yamagutiOmitPairIdx i) k
              (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                ((x ∘ yamagutiOmitPairIdx i) k)))
            q (b a c ((Function.update (x ∘ yamagutiOmitPairIdx i) k
              (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                ((x ∘ yamagutiOmitPairIdx i) k))) q)))) =
        f (Function.update (x ∘ yamagutiOmitPairIdx i) k
          (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
            (b a c ((x ∘ yamagutiOmitPairIdx i) k)))) -
        f (Function.update (x ∘ yamagutiOmitPairIdx i) k
          (b a c (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
            ((x ∘ yamagutiOmitPairIdx i) k)))) := by
      rw [← Finset.sum_sub_distrib]
      have hsingle : ∀ q : Fin (2 * m + 1), q ≠ k →
          f (Function.update
            ((Function.update x (yamagutiOmitPairIdx i q) (b a c (x (yamagutiOmitPairIdx i q)))) ∘
              yamagutiOmitPairIdx i) k
            (b ((Function.update x (yamagutiOmitPairIdx i q)
                (b a c (x (yamagutiOmitPairIdx i q)))) ⟨2 * i.1, by omega⟩)
              ((Function.update x (yamagutiOmitPairIdx i q)
                (b a c (x (yamagutiOmitPairIdx i q)))) ⟨2 * i.1 + 1, by omega⟩)
              (((Function.update x (yamagutiOmitPairIdx i q)
                (b a c (x (yamagutiOmitPairIdx i q)))) ∘ yamagutiOmitPairIdx i) k))) -
          f (Function.update
            (Function.update (x ∘ yamagutiOmitPairIdx i) k
              (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                ((x ∘ yamagutiOmitPairIdx i) k)))
            q (b a c ((Function.update (x ∘ yamagutiOmitPairIdx i) k
              (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                ((x ∘ yamagutiOmitPairIdx i) k))) q))) = 0 := by
        intro q hqk
        have hne1 : yamagutiOmitPairIdx i q ≠ ⟨2 * i.1, by omega⟩ :=
          fun h ↦ (yamagutiOmitPairIdx_notMem_pair i).1 ⟨q, h⟩
        have hne2 : yamagutiOmitPairIdx i q ≠ ⟨2 * i.1 + 1, by omega⟩ :=
          fun h ↦ (yamagutiOmitPairIdx_notMem_pair i).2 ⟨q, h⟩
        rw [Function.update_of_ne hne1.symm, Function.update_of_ne hne2.symm,
          update_comp_embedding (yamagutiOmitPairIdx i) x q]
        simp only [Function.update_of_ne hqk.symm, Function.update_of_ne hqk]
        rw [Function.update_comm hqk]
        simp [Function.comp_apply]
      rw [Finset.sum_eq_single k (fun q _ hqk ↦ hsingle q hqk) (by simp)]
      have hne1 : yamagutiOmitPairIdx i k ≠ ⟨2 * i.1, by omega⟩ :=
        fun h ↦ (yamagutiOmitPairIdx_notMem_pair i).1 ⟨k, h⟩
      have hne2 : yamagutiOmitPairIdx i k ≠ ⟨2 * i.1 + 1, by omega⟩ :=
        fun h ↦ (yamagutiOmitPairIdx_notMem_pair i).2 ⟨k, h⟩
      rw [Function.update_of_ne hne1.symm, Function.update_of_ne hne2.symm,
        update_comp_embedding (yamagutiOmitPairIdx i) x k]
      simp only [Function.update_self, Function.update_idem]
      rfl
    have h0 :
        f (Function.update
          ((Function.update x ⟨2 * i.1, by omega⟩ (b a c (x ⟨2 * i.1, by omega⟩))) ∘
            yamagutiOmitPairIdx i) k
          (b ((Function.update x ⟨2 * i.1, by omega⟩ (b a c (x ⟨2 * i.1, by omega⟩)))
              ⟨2 * i.1, by omega⟩)
            ((Function.update x ⟨2 * i.1, by omega⟩ (b a c (x ⟨2 * i.1, by omega⟩)))
              ⟨2 * i.1 + 1, by omega⟩)
            (((Function.update x ⟨2 * i.1, by omega⟩ (b a c (x ⟨2 * i.1, by omega⟩))) ∘
              yamagutiOmitPairIdx i) k))) =
        f (Function.update (x ∘ yamagutiOmitPairIdx i) k
          (b (b a c (x ⟨2 * i.1, by omega⟩)) (x ⟨2 * i.1 + 1, by omega⟩)
            ((x ∘ yamagutiOmitPairIdx i) k))) := by
      rw [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff]),
        update_of_notMem_range_comp (yamagutiOmitPairIdx i) x
          (yamagutiOmitPairIdx_notMem_pair i).1]
    have h1 :
        f (Function.update
          ((Function.update x ⟨2 * i.1 + 1, by omega⟩ (b a c (x ⟨2 * i.1 + 1, by omega⟩))) ∘
            yamagutiOmitPairIdx i) k
          (b ((Function.update x ⟨2 * i.1 + 1, by omega⟩ (b a c (x ⟨2 * i.1 + 1, by omega⟩)))
              ⟨2 * i.1, by omega⟩)
            ((Function.update x ⟨2 * i.1 + 1, by omega⟩ (b a c (x ⟨2 * i.1 + 1, by omega⟩)))
              ⟨2 * i.1 + 1, by omega⟩)
            (((Function.update x ⟨2 * i.1 + 1, by omega⟩ (b a c (x ⟨2 * i.1 + 1, by omega⟩))) ∘
              yamagutiOmitPairIdx i) k))) =
        f (Function.update (x ∘ yamagutiOmitPairIdx i) k
          (b (x ⟨2 * i.1, by omega⟩) (b a c (x ⟨2 * i.1 + 1, by omega⟩))
            ((x ∘ yamagutiOmitPairIdx i) k))) := by
      rw [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff]),
        update_of_notMem_range_comp (yamagutiOmitPairIdx i) x
          (yamagutiOmitPairIdx_notMem_pair i).2]
    rw [h0, h1]
    have hstep :
        (∑ q : Fin (2 * m + 1),
          f (Function.update
            (Function.update (x ∘ yamagutiOmitPairIdx i) k
              (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                ((x ∘ yamagutiOmitPairIdx i) k)))
            q (b a c ((Function.update (x ∘ yamagutiOmitPairIdx i) k
              (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                ((x ∘ yamagutiOmitPairIdx i) k))) q)))) -
        (∑ q : Fin (2 * m + 1),
          f (Function.update
            ((Function.update x (yamagutiOmitPairIdx i q)
              (b a c (x (yamagutiOmitPairIdx i q)))) ∘ yamagutiOmitPairIdx i) k
            (b ((Function.update x (yamagutiOmitPairIdx i q)
                (b a c (x (yamagutiOmitPairIdx i q)))) ⟨2 * i.1, by omega⟩)
              ((Function.update x (yamagutiOmitPairIdx i q)
                (b a c (x (yamagutiOmitPairIdx i q)))) ⟨2 * i.1 + 1, by omega⟩)
              (((Function.update x (yamagutiOmitPairIdx i q)
                (b a c (x (yamagutiOmitPairIdx i q)))) ∘ yamagutiOmitPairIdx i) k)))) =
        f (Function.update (x ∘ yamagutiOmitPairIdx i) k
          (b a c (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
            ((x ∘ yamagutiOmitPairIdx i) k)))) -
        f (Function.update (x ∘ yamagutiOmitPairIdx i) k
          (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
            (b a c ((x ∘ yamagutiOmitPairIdx i) k)))) := by
      rw [← neg_sub, hsumq, neg_sub]
    have hrearr : ∀ u v0 v1 s2 s1 : V,
        (u - (v0 + v1 + s2)) - (u - s1) = (s1 - s2) - v0 - v1 :=
      fun _ _ _ _ _ ↦ by abel
    rw [hrearr, hstep]
    have hderiv := ((isLieTripleSystem_iff b).mp hb).2.2 a c (x ⟨2 * i.1, by omega⟩)
      (x ⟨2 * i.1 + 1, by omega⟩) ((x ∘ yamagutiOmitPairIdx i) k)
    rw [hderiv, f.map_update_add, f.map_update_add]
    abel
  · simp [hk]

private theorem yamagutiRawLieDeriv_rawCoboundary
    {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} (hb : IsLieTripleSystem b)
    {θ : L →ₗ[R] L →ₗ[R] Module.End R V} (hθ : IsTripleRep b θ) (m : ℕ) (a c : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ L) V) :
    yamagutiRawLieDeriv b θ a c (2 * m + 3) (yamagutiRawCoboundary b θ m f) =
      yamagutiRawCoboundary b θ m (yamagutiRawLieDeriv b θ a c (2 * m + 1) f) := by
  ext x
  rw [← sub_eq_zero]
  simp only [yamagutiRawLieDeriv_apply, yamagutiRawCoboundary_apply, map_sub, map_add,
    map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum, smul_sub]
  have htermA := yamagutiRawLieDeriv_termA b hθ m a c f x
  have htermB := yamagutiRawLieDeriv_termB b hθ m a c f x
  simp only [map_sub, map_sum] at htermA htermB
  have hsumD :
      (∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
          tripleStructureOp θ a c
            (tripleStructureOp θ (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
              (f (x ∘ yamagutiOmitPairIdx i))) -
        ∑ r : Fin (2 * m + 3), ∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
          tripleStructureOp θ ((Function.update x r (b a c (x r))) ⟨2 * i.1, by omega⟩)
            ((Function.update x r (b a c (x r))) ⟨2 * i.1 + 1, by omega⟩)
            (f ((Function.update x r (b a c (x r))) ∘ yamagutiOmitPairIdx i))) -
      (∑ i : Fin (m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
          tripleStructureOp θ (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
            (tripleStructureOp θ a c (f (x ∘ yamagutiOmitPairIdx i))) -
        ∑ i : Fin (m + 1), ∑ q : Fin (2 * m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
          tripleStructureOp θ (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
            (f (Function.update (x ∘ yamagutiOmitPairIdx i) q
              (b a c ((x ∘ yamagutiOmitPairIdx i) q))))) = 0 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [← Finset.sum_sub_distrib, ← Finset.smul_sum, ← smul_sub]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have htermD := yamagutiRawLieDeriv_termD b hθ m a c f x i
      simp only [map_sub, map_sum] at htermD
      rw [htermD, smul_zero]
  have hsumBr :
      ((∑ i : Fin (m + 1), ∑ k : Fin (2 * m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
            if 2 * i.1 ≤ k.1 then
              tripleStructureOp θ a c
                (f (Function.update (x ∘ yamagutiOmitPairIdx i) k
                  (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                    ((x ∘ yamagutiOmitPairIdx i) k))))
            else 0) -
        ∑ r : Fin (2 * m + 3), ∑ i : Fin (m + 1), ∑ k : Fin (2 * m + 1),
            ((-1 : ℤ) ^ (i.1 + m)) •
            if 2 * i.1 ≤ k.1 then
              f (Function.update ((Function.update x r (b a c (x r))) ∘ yamagutiOmitPairIdx i) k
                (b ((Function.update x r (b a c (x r))) ⟨2 * i.1, by omega⟩)
                  ((Function.update x r (b a c (x r))) ⟨2 * i.1 + 1, by omega⟩)
                  (((Function.update x r (b a c (x r))) ∘ yamagutiOmitPairIdx i) k)))
            else 0) -
      (∑ i : Fin (m + 1), ∑ k : Fin (2 * m + 1), ((-1 : ℤ) ^ (i.1 + m)) •
            if 2 * i.1 ≤ k.1 then
              tripleStructureOp θ a c
                (f (Function.update (x ∘ yamagutiOmitPairIdx i) k
                  (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                    ((x ∘ yamagutiOmitPairIdx i) k)))) -
              ∑ q : Fin (2 * m + 1),
                f (Function.update
                  (Function.update (x ∘ yamagutiOmitPairIdx i) k
                    (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                      ((x ∘ yamagutiOmitPairIdx i) k)))
                  q (b a c ((Function.update (x ∘ yamagutiOmitPairIdx i) k
                    (b (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)
                      ((x ∘ yamagutiOmitPairIdx i) k))) q)))
            else 0) = 0 := by
    conv_lhs =>
      arg 1
      arg 2
      rw [Finset.sum_comm]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    conv_lhs =>
      arg 1
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [← Finset.smul_sum, ← smul_sub]
    have htermBr := yamagutiRawLieDeriv_termBr hb θ m a c f x i k
    rw [htermBr]
    exact smul_zero _
  have hite_op : ∀ (P : Prop) [Decidable P] (v : V),
      tripleStructureOp θ a c (if P then v else 0) =
        if P then tripleStructureOp θ a c v else 0 :=
    fun P _ v ↦ by split_ifs <;> simp
  have hzsmul_op : ∀ (z : ℤ) (v : V),
      tripleStructureOp θ a c (z • v) = z • tripleStructureOp θ a c v := fun z v ↦ by
    rw [← Int.cast_smul_eq_zsmul R, map_smul, Int.cast_smul_eq_zsmul]
  simp only [hzsmul_op, hite_op]
  have hrearr : ∀ a1 a2 a3 b1 b2 b3 d1 d2 d3 r1 r2 r3 : V,
      ((a1 - b1 + d1 - r1) - (a2 - b2 + d2 - r2)) - (a3 - b3 + d3 - r3) =
        ((a1 - a2) - a3) - ((b1 - b2) - b3) + ((d1 - d2) - d3) - ((r1 - r2) - r3) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by abel
  rw [hrearr, htermA, htermB, hsumD, hsumBr]
  simp

/-- Cartan commutation formula between `yamagutiLieDeriv` and `yamagutiCoboundaryStep`. -/
theorem yamagutiLieDeriv_coboundaryStep {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) (n : ℕ) (a c : L) (f : YamagutiCochain R L V n) :
    yamagutiLieDeriv b θ a c (n + 1) (yamagutiCoboundaryStep b θ hb n f) =
      yamagutiCoboundaryStep b θ hb n (yamagutiLieDeriv b θ a c n f) := by
  ext x
  have h := DFunLike.congr_fun
    (yamagutiRawLieDeriv_rawCoboundary hb hθ n a c f.toMultilinearMap) x
  simp only [yamagutiLieDeriv_apply, yamagutiCoboundaryStep_apply, yamagutiRawLieDeriv_apply,
    yamagutiRawCoboundary_apply, YamagutiCochain.coe_toMultilinearMap] at h ⊢
  exact h

private theorem yamagutiCoboundaryStep_zero_comp_base {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) (f : YamagutiCochain R L V 0) :
    yamagutiCoboundaryStep b θ hb 1 (yamagutiCoboundaryStep b θ hb 0 f) = 0 := by
  refine yamagutiContract_injective fun a c ↦ ?_
  rw [yamagutiContract_coboundaryStep b θ hb 0 a c (yamagutiCoboundaryStep b θ hb 0 f),
    yamagutiLieDeriv_coboundaryStep hb hθ 0 a c f]
  have hcomm :
      ((-1 : ℤ) ^ (0 + 1)) • yamagutiCoboundaryStep b θ hb 0 (yamagutiLieDeriv b θ a c 0 f) +
        yamagutiCoboundaryStep b θ hb 0 (yamagutiContract a c (yamagutiCoboundaryStep b θ hb 0 f)) =
      yamagutiCoboundaryStep b θ hb 0
        (yamagutiContract a c (yamagutiCoboundaryStep b θ hb 0 f) -
          yamagutiLieDeriv b θ a c 0 f) := by
    have hneg1 :
        ((-1 : ℤ) ^ (0 + 1)) • yamagutiCoboundaryStep b θ hb 0 (yamagutiLieDeriv b θ a c 0 f) =
          -yamagutiCoboundaryStep b θ hb 0 (yamagutiLieDeriv b θ a c 0 f) := by
      simp
    rw [hneg1, neg_add_eq_sub, ← map_sub]
  rw [hcomm]
  ext x
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hx, yamagutiCoboundaryStep_zero_apply]
  have hdiff : ∀ z : L,
      (yamagutiContract a c (yamagutiCoboundaryStep b θ hb 0 f) -
        yamagutiLieDeriv b θ a c 0 f) ![z] =
      θ c z (f ![a]) - θ a z (f ![c]) := by
    intro z
    rw [YamagutiCochain.sub_apply, yamagutiContract_apply, yamagutiLieDeriv_apply]
    have hcons : Fin.cons a (Fin.cons c (![z] : Fin 1 → L)) = ![a, c, z] := by
      ext i; fin_cases i <;> rfl
    rw [hcons, yamagutiCoboundaryStep_zero_apply]
    have hsum1 :
        (∑ r : Fin (2 * 0 + 1), f (Function.update (![z] : Fin 1 → L) r
          (b a c ((![z] : Fin 1 → L) r)))) =
        f (Function.update (![z] : Fin 1 → L) 0 (b a c ((![z] : Fin 1 → L) 0))) :=
      Finset.sum_eq_single 0 (fun r _ hr ↦ absurd (Fin.ext (by omega : r.1 = 0)) hr)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    have hup : Function.update (![z] : Fin 1 → L) 0 (b a c ((![z] : Fin 1 → L) 0)) =
        ![b a c z] := by
      ext i; fin_cases i; rfl
    rw [hsum1, hup]
    abel
  rw [hdiff (x 0), hdiff (x 1), hdiff (x 2), hdiff (b (x 0) (x 1) (x 2))]
  have ha := hθ.assoc_apply c (x 0) (x 1) (x 2) (f ![a])
  have hc := hθ.assoc_apply a (x 0) (x 1) (x 2) (f ![c])
  have hrearr :
      θ (x 1) (x 2) (θ c (x 0) (f ![a]) - θ a (x 0) (f ![c])) -
          θ (x 0) (x 2) (θ c (x 1) (f ![a]) - θ a (x 1) (f ![c])) +
          tripleStructureOp θ (x 0) (x 1) (θ c (x 2) (f ![a]) - θ a (x 2) (f ![c])) -
          (θ c (b (x 0) (x 1) (x 2)) (f ![a]) - θ a (b (x 0) (x 1) (x 2)) (f ![c])) =
        (θ (x 1) (x 2) (θ c (x 0) (f ![a])) - θ (x 0) (x 2) (θ c (x 1) (f ![a])) -
            θ c (b (x 0) (x 1) (x 2)) (f ![a]) +
            tripleStructureOp θ (x 0) (x 1) (θ c (x 2) (f ![a]))) -
          (θ (x 1) (x 2) (θ a (x 0) (f ![c])) - θ (x 0) (x 2) (θ a (x 1) (f ![c])) -
            θ a (b (x 0) (x 1) (x 2)) (f ![c]) +
            tripleStructureOp θ (x 0) (x 1) (θ a (x 2) (f ![c]))) := by
    simp only [map_sub]
    abel
  rw [hrearr, ha, hc, sub_self]
  rfl

/-- Fundamental cochain complex identity `δ_{n+2} ∘ δ_{n+1} = 0` for all `n : ℕ`. -/
@[simp]
theorem yamagutiCoboundaryStep_apply_apply {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) :
    ∀ (n : ℕ) (f : YamagutiCochain R L V n),
      yamagutiCoboundaryStep b θ hb (n + 1) (yamagutiCoboundaryStep b θ hb n f) = 0
  | 0, f => yamagutiCoboundaryStep_zero_comp_base hb hθ f
  | m + 1, f => by
    refine yamagutiContract_injective fun a c ↦ ?_
    rw [yamagutiContract_coboundaryStep b θ hb (m + 1) a c
        (yamagutiCoboundaryStep b θ hb (m + 1) f),
      yamagutiLieDeriv_coboundaryStep hb hθ (m + 1) a c f,
      yamagutiContract_coboundaryStep b θ hb m a c f,
      map_add, map_zsmul]
    have hpow : ((-1 : ℤ) ^ (m + 1 + 1)) •
          yamagutiCoboundaryStep b θ hb (m + 1) (yamagutiLieDeriv b θ a c (m + 1) f) +
        ((-1 : ℤ) ^ (m + 1)) •
          yamagutiCoboundaryStep b θ hb (m + 1) (yamagutiLieDeriv b θ a c (m + 1) f) = 0 := by
      rw [← add_smul, pow_succ, mul_neg_one, neg_add_cancel, zero_smul]
    rw [← add_assoc, hpow, zero_add,
      yamagutiCoboundaryStep_apply_apply hb hθ m (yamagutiContract a c f)]

/-- Operator form of the cochain complex identity `δ_{n+2} ∘ δ_{n+1} = 0`. -/
theorem yamagutiCoboundaryStep_comp_eq_zero {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) (n : ℕ) :
    (yamagutiCoboundaryStep b θ hb (n + 1)).comp (yamagutiCoboundaryStep b θ hb n) = 0 :=
  LinearMap.ext (yamagutiCoboundaryStep_apply_apply hb hθ n)

end YamagutiComplex

section YamagutiCohomologyComplex

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V] [Module R V]

/-- Submodule `Z^{2n+1}(L, V) = ker δ_{n+1}` of Yamaguti `(2n + 1)`-cocycles. -/
def yamagutiCocycleSubmodule (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (n : ℕ) :
    Submodule R (YamagutiCochain R L V n) :=
  LinearMap.ker (yamagutiCoboundaryStep b θ hb n)

@[simp, grind =]
theorem mem_yamagutiCocycleSubmodule_iff (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (n : ℕ)
    (f : YamagutiCochain R L V n) :
    f ∈ yamagutiCocycleSubmodule b θ hb n ↔ yamagutiCoboundaryStep b θ hb n f = 0 := by
  exact LinearMap.mem_ker

/-- Submodule `B^{2n+1}(L, V)` of Yamaguti `(2n + 1)`-coboundaries inside `Z^{2n+1}(L, V)`
(`⊥` for `n = 0`, and `im δ_{m+1}` for `n = m + 1`). -/
def yamagutiCoboundarySubmodule (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) :
    (n : ℕ) → Submodule R (yamagutiCocycleSubmodule b θ hb n)
  | 0 => ⊥
  | m + 1 =>
    (LinearMap.range (yamagutiCoboundaryStep b θ hb m)).comap
      (yamagutiCocycleSubmodule b θ hb (m + 1)).subtype

@[simp]
theorem yamagutiCoboundarySubmodule_zero (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) :
    yamagutiCoboundarySubmodule b θ hb 0 = ⊥ := by rfl

@[simp]
theorem mem_yamagutiCoboundarySubmodule_succ (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (m : ℕ)
    (f : yamagutiCocycleSubmodule b θ hb (m + 1)) :
    f ∈ yamagutiCoboundarySubmodule b θ hb (m + 1) ↔
      ∃ g : YamagutiCochain R L V m, yamagutiCoboundaryStep b θ hb m g = f.1 := by
  exact Iff.rfl

/-- The `(2n + 1)`-th Yamaguti cohomology `R`-module
`H^{2n+1}(L, V) = Z^{2n+1}(L, V) / B^{2n+1}(L, V)`. -/
@[expose] def YamagutiCohomology (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (n : ℕ) : Type _ :=
  yamagutiCocycleSubmodule b θ hb n ⧸ yamagutiCoboundarySubmodule b θ hb n

instance instAddCommGroupYamagutiCohomology (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (n : ℕ) :
    AddCommGroup (YamagutiCohomology b θ hb n) :=
  Submodule.Quotient.addCommGroup _

instance instModuleYamagutiCohomology (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (n : ℕ) :
    Module R (YamagutiCohomology b θ hb n) :=
  Submodule.Quotient.module _

/-- Cohomology class in `YamagutiCohomology b θ hb n` of a `(2n + 1)`-cocycle. -/
def mkYamagutiCohomology (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) {n : ℕ}
    (f : YamagutiCochain R L V n) (hf : yamagutiCoboundaryStep b θ hb n f = 0) :
    YamagutiCohomology b θ hb n :=
  Submodule.Quotient.mk ⟨f, hf⟩

@[simp]
theorem mkYamagutiCohomology_eq_zero_iff_zero (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b)
    (f : YamagutiCochain R L V 0) (hf : yamagutiCoboundaryStep b θ hb 0 f = 0) :
    mkYamagutiCohomology b θ hb f hf = 0 ↔ f = 0 := by
  change Submodule.Quotient.mk (⟨f, hf⟩ : yamagutiCocycleSubmodule b θ hb 0) = 0 ↔ f = 0
  rw [Submodule.Quotient.mk_eq_zero, yamagutiCoboundarySubmodule_zero,
    Submodule.mem_bot, Subtype.ext_iff]
  rfl

@[simp]
theorem mkYamagutiCohomology_eq_zero_iff_succ (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (m : ℕ)
    (f : YamagutiCochain R L V (m + 1)) (hf : yamagutiCoboundaryStep b θ hb (m + 1) f = 0) :
    mkYamagutiCohomology b θ hb f hf = 0 ↔
      ∃ g : YamagutiCochain R L V m, yamagutiCoboundaryStep b θ hb m g = f := by
  exact Submodule.Quotient.mk_eq_zero _

theorem mkYamagutiCohomology_eq_iff_succ (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (hb : IsLieTripleSystem b) (m : ℕ)
    (f₁ f₂ : YamagutiCochain R L V (m + 1))
    (hf₁ : yamagutiCoboundaryStep b θ hb (m + 1) f₁ = 0)
    (hf₂ : yamagutiCoboundaryStep b θ hb (m + 1) f₂ = 0) :
    mkYamagutiCohomology b θ hb f₁ hf₁ = mkYamagutiCohomology b θ hb f₂ hf₂ ↔
      ∃ g : YamagutiCochain R L V m, f₁ - f₂ = yamagutiCoboundaryStep b θ hb m g := by
  exact (Submodule.Quotient.eq _).trans
    ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩⟩

/-- Categorical Yamaguti cochain complex `(C^{2n+1}(L, V), δ_{n+1})_{n ≥ 0}` in `ModuleCat R`. -/
@[expose] noncomputable def yamagutiCochainComplex {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (YamagutiCochain R L V n))
    (fun n ↦ ModuleCat.ofHom (yamagutiCoboundaryStep b θ hb n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, yamagutiCoboundaryStep_comp_eq_zero hb hθ n,
        ModuleCat.ofHom_zero]

@[simp]
theorem yamagutiCochainComplex_X {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) (n : ℕ) :
    (yamagutiCochainComplex hb hθ).X n = ModuleCat.of R (YamagutiCochain R L V n) := by rfl

@[simp]
theorem yamagutiCochainComplex_d_succ {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) (n : ℕ) :
    (yamagutiCochainComplex hb hθ).d n (n + 1) =
      ModuleCat.ofHom (yamagutiCoboundaryStep b θ hb n) := by
  simp [yamagutiCochainComplex]

/-- Categorical `n`-th Yamaguti cohomology `(yamagutiCochainComplex hb hθ).homology n`. -/
noncomputable def yamagutiCategoryCohomology {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) (n : ℕ) : ModuleCat R :=
  (yamagutiCochainComplex hb hθ).homology n

theorem yamagutiCategoryCohomology_def {b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L}
    (hb : IsLieTripleSystem b) {θ : L →ₗ[R] L →ₗ[R] Module.End R V}
    (hθ : IsTripleRep b θ) (n : ℕ) :
    yamagutiCategoryCohomology hb hθ n = (yamagutiCochainComplex hb hθ).homology n := by rfl

end YamagutiCohomologyComplex

end LinearMap

end PaperLib
