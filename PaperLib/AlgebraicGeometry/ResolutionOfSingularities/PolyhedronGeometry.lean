module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.Basic
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.RegularBlowup
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.AdicCompletion.Noetherian

import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.Ideal.Order

/-!
# Weighted Filtrations, Directrix, Ridge Theorem, and Completion Derivations

Pure commutative-algebra engine for 3-dimensional regular local rings `(S, 𝔪)`:

1. Maximal-ideal vanishing order (`ordMax`), homogeneous initial forms (`initialForm`),
   rational weighted filtrations (`weightedIdeal`, `weightedIdealGT`), weighted initial forms
   (`weightedInitialForm`), and section-based Taylor expansions (`taylorCoeff`).
2. Directrix `directrix F` and invariant `tau F` for homogeneous forms in three variables over
   an arbitrary (possibly imperfect) field `k`, the arbitrary-field Ridge Theorem in `ℙ²_k`
   (`ridge_theorem_proj2`), and its affine-blowup corollaries for `τ = 3`, `τ = 2`, and `τ = 1`.
3. Continuous extension of `ℤ`-derivations to the `𝔪`-adic completion (`derivationAdicCompletion`)
   and the 3-line Derivation Lemma (`not_sq_dvd_adicCompletion_of_derivation`,
   `height_comap_eq_two_of_mem_sq_adicCompletion`).
-/

universe u

open IsLocalRing MvPolynomial

namespace AlgebraicGeometry

public section

/-! ### 1. Vanishing Orders, Initial Forms, and Weighted Filtrations -/

section OrdMax

variable {S : Type u} [CommRing S]

/-- The `𝔪`-adic vanishing order of `f : S` as a natural number (returning `0` when `f = 0`). -/
@[expose] noncomputable def ordMax [IsLocalRing S] (f : S) : ℕ :=
  (Ideal.span {f}).localOrder.toNat

theorem ordMax_def [IsLocalRing S] (f : S) :
    ordMax f = (Ideal.span {f}).localOrder.toNat := rfl

@[simp]
theorem ordMax_zero [IsLocalRing S] : ordMax (0 : S) = 0 := by simp [ordMax]

theorem localOrder_span_singleton_ne_top [IsLocalRing S] [IsNoetherianRing S]
    {f : S} (hf : f ≠ 0) : (Ideal.span {f}).localOrder ≠ ⊤ := by
  rwa [Ne, Ideal.localOrder_eq_top_iff_eq_bot, Ideal.span_singleton_eq_bot]

theorem localOrder_span_singleton_eq_ordMax [IsLocalRing S] [IsNoetherianRing S]
    {f : S} (hf : f ≠ 0) : (Ideal.span {f}).localOrder = ordMax f :=
  (ENat.natCast_toNat (localOrder_span_singleton_ne_top hf)).symm

theorem le_ordMax_iff [IsLocalRing S] [IsNoetherianRing S] {f : S} (hf : f ≠ 0) (m : ℕ) :
    m ≤ ordMax f ↔ f ∈ maximalIdeal S ^ m := by
  rw [← Nat.cast_le (α := ℕ∞), ← localOrder_span_singleton_eq_ordMax hf,
    Ideal.natCast_le_localOrder_iff, Ideal.span_singleton_le_iff_mem]

theorem mem_maximalIdeal_pow_ordMax [IsLocalRing S] [IsNoetherianRing S]
    {f : S} (hf : f ≠ 0) : f ∈ maximalIdeal S ^ ordMax f :=
  (le_ordMax_iff hf (ordMax f)).mp le_rfl

theorem notMem_maximalIdeal_pow_ordMax_succ [IsLocalRing S] [IsNoetherianRing S]
    {f : S} (hf : f ≠ 0) : f ∉ maximalIdeal S ^ (ordMax f + 1) := fun h ↦ by
  have := (le_ordMax_iff hf (ordMax f + 1)).mpr h; omega

theorem ordMax_eq_iff [IsLocalRing S] [IsNoetherianRing S] {f : S} (hf : f ≠ 0) (m : ℕ) :
    ordMax f = m ↔ f ∈ maximalIdeal S ^ m ∧ f ∉ maximalIdeal S ^ (m + 1) := by
  constructor
  · rintro rfl; exact ⟨mem_maximalIdeal_pow_ordMax hf, notMem_maximalIdeal_pow_ordMax_succ hf⟩
  · rintro ⟨hm, hsucc⟩
    have h1 := (le_ordMax_iff hf m).mpr hm
    have h2 : ¬ m + 1 ≤ ordMax f := fun h ↦ hsucc ((le_ordMax_iff hf (m + 1)).mp h)
    omega

theorem ordMax_mul [IsRegularLocalRing S] {f g : S} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordMax (f * g) = ordMax f + ordMax g := by
  have h := IsRegularLocalRing.localOrder_span_singleton_mul f g
  rw [localOrder_span_singleton_eq_ordMax (mul_ne_zero hf hg),
    localOrder_span_singleton_eq_ordMax hf, localOrder_span_singleton_eq_ordMax hg,
    ← Nat.cast_add] at h
  exact Nat.cast_injective h

theorem ordMax_adicCompletion [IsLocalRing S] [IsNoetherianRing S] {f : S} (hf : f ≠ 0) :
    ordMax (algebraMap S (AdicCompletion (maximalIdeal S) S) f) = ordMax f := by
  have : IsHausdorff (maximalIdeal S) S := ⟨fun x hx ↦ by
    by_contra hx0
    have htop : (Ideal.span {x}).localOrder = ⊤ :=
      (Ideal.localOrder_eq_top_iff _).mpr fun n ↦ Ideal.span_singleton_le_iff_mem _ |>.mpr <| by
        simpa [SModEq.zero, Ideal.smul_top_eq_map] using hx n
    exact localOrder_span_singleton_ne_top hx0 htop⟩
  have hinj := AdicCompletion.of_injective (maximalIdeal S) S
  have hf' : algebraMap S (AdicCompletion (maximalIdeal S) S) f ≠ 0 :=
    fun h ↦ hf (hinj (h.trans (map_zero _).symm))
  rw [ordMax_eq_iff hf']
  have hmem (k : ℕ) : algebraMap S (AdicCompletion (maximalIdeal S) S) f ∈
      maximalIdeal (AdicCompletion (maximalIdeal S) S) ^ k ↔ f ∈ maximalIdeal S ^ k := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow,
      AdicCompletion.algebraMap_mem_map_pow_iff]
  exact ⟨(hmem _).mpr (mem_maximalIdeal_pow_ordMax hf),
    fun h ↦ notMem_maximalIdeal_pow_ordMax_succ hf ((hmem _).mp h)⟩

end OrdMax

/-- The 3-tuple of regular parameters `![u, v, z]`. -/
@[expose] def paramTuple {α : Type*} (u v z : α) : Fin 3 → α := ![u, v, z]

@[simp] theorem paramTuple_zero {α : Type*} (u v z : α) : paramTuple u v z 0 = u := rfl
@[simp] theorem paramTuple_one {α : Type*} (u v z : α) : paramTuple u v z 1 = v := rfl
@[simp] theorem paramTuple_two {α : Type*} (u v z : α) : paramTuple u v z 2 = z := rfl

theorem range_paramTuple {α : Type*} (u v z : α) :
    Set.range (paramTuple u v z) = {u, v, z} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, paramTuple_zero,
    Fin.succ_zero_eq_one, paramTuple_one, Fin.succ_one_eq_two, paramTuple_two,
    IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma weight_one_fin3 (s : Fin 3 →₀ ℕ) :
    Finsupp.weight 1 s = s 0 + s 1 + s 2 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]

private lemma degree_fin3 (s : Fin 3 →₀ ℕ) :
    Finsupp.degree s = s 0 + s 1 + s 2 := by
  change s.sum (fun _ n ↦ n) = s 0 + s 1 + s 2
  rw [Finsupp.sum_fintype s (fun _ n ↦ n) (fun _ ↦ rfl), Fin.sum_univ_three]

private lemma prod_paramTuple_pow {S : Type*} [CommSemiring S] (u v z : S) (s : Fin 3 →₀ ℕ) :
    (s.prod fun j k ↦ paramTuple u v z j ^ k) = u ^ (s 0) * v ^ (s 1) * z ^ (s 2) := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]; rfl

section InitialForm

variable {S : Type u} [CommRing S] [IsRegularLocalRing S]

theorem span_range_paramTuple {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    Ideal.span (Set.range (paramTuple u v z)) = maximalIdeal S := by
  rw [range_paramTuple, hspan]

theorem spanFinrank_maximalIdeal_eq_three (hdim : ringKrullDim S = 3) :
    (maximalIdeal S).spanFinrank = 3 := by
  have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)
  rw [hdim] at h; exact_mod_cast h

/-- Ring isomorphism `(S ⧸ 𝔪)[X₀, X₁, X₂] ≃+* gr_𝔪(S)` for a 3D regular local ring. -/
@[expose] noncomputable def tangentConeEquiv3 (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    MvPolynomial (Fin 3) (ResidueField S) ≃+* (maximalIdeal S).AssociatedGraded :=
  (IsRegularLocalRing.tangentConeAlgEquivMvPolynomial
    (span_range_paramTuple hspan) (spanFinrank_maximalIdeal_eq_three hdim)).toRingEquiv

/-- The homogeneous degree-`m` initial form of `f ∈ 𝔪^m` in `k[X₀, X₁, X₂]`. -/
@[expose] noncomputable def initialForm (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (m : ℕ) {f : S}
    (hf : f ∈ maximalIdeal S ^ m) : MvPolynomial (Fin 3) (ResidueField S) :=
  (tangentConeEquiv3 hdim hspan).symm (Ideal.AssociatedGraded.mk (maximalIdeal S) m ⟨f, hf⟩)

theorem initialForm_def (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (m : ℕ) {f : S}
    (hf : f ∈ maximalIdeal S ^ m) :
    initialForm hdim hspan m hf = (tangentConeEquiv3 hdim hspan).symm
      (Ideal.AssociatedGraded.mk (maximalIdeal S) m ⟨f, hf⟩) := rfl

private lemma monomial_eval_mem_pow {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (s : Fin 3 →₀ ℕ) :
    u ^ (s 0) * v ^ (s 1) * z ^ (s 2) ∈ maximalIdeal S ^ (s 0 + s 1 + s 2) := by
  have hu : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  have hv : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  have hz : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  rw [pow_add, pow_add]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow hu _) (Ideal.pow_mem_pow hv _))
    (Ideal.pow_mem_pow hz _)

private lemma tangentConeEquiv3_monomial (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (s : Fin 3 →₀ ℕ) (r : S) :
    tangentConeEquiv3 hdim hspan (monomial s (residue S r)) =
      Ideal.AssociatedGraded.mk (maximalIdeal S) (s 0 + s 1 + s 2)
        ⟨r * (u ^ (s 0) * v ^ (s 1) * z ^ (s 2)),
          Ideal.mul_mem_left _ r (monomial_eval_mem_pow hspan s)⟩ := by
  have hX (j : Fin 3) : tangentConeEquiv3 hdim hspan (X j) =
      Ideal.AssociatedGraded.mk (maximalIdeal S) 1
        ⟨paramTuple u v z j, by
          rw [pow_one, ← span_range_paramTuple hspan]; exact Ideal.subset_span ⟨j, rfl⟩⟩ :=
    IsRegularLocalRing.tangentConeAlgEquivMvPolynomial_X
      (span_range_paramTuple hspan) (spanFinrank_maximalIdeal_eq_three hdim) j
  have hmon : monomial s (residue S r) =
      C (residue S r) * (X 0 ^ s 0 * X 1 ^ s 1 * X 2 ^ s 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  have hC : tangentConeEquiv3 hdim hspan (C (residue S r)) =
      Ideal.AssociatedGraded.mk (maximalIdeal S) 0 ⟨r, Ideal.mem_pow_zero _ r⟩ := by
    let e := IsRegularLocalRing.tangentConeAlgEquivMvPolynomial
      (span_range_paramTuple hspan) (spanFinrank_maximalIdeal_eq_three hdim)
    change e (algebraMap (S ⧸ maximalIdeal S) _ (Ideal.Quotient.mk _ r)) = _
    rw [e.commutes, Ideal.AssociatedGraded.algebraMap_quotient_mk,
      ← Ideal.AssociatedGraded.mk_zero ⟨r, Ideal.mem_pow_zero _ r⟩]
  rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hX 0, hX 1, hX 2, hC,
    Ideal.AssociatedGraded.mk_pow, Ideal.AssociatedGraded.mk_pow, Ideal.AssociatedGraded.mk_pow,
    Ideal.AssociatedGraded.mk_congr (Nat.mul_one (s 0)),
    Ideal.AssociatedGraded.mk_congr (Nat.mul_one (s 1)),
    Ideal.AssociatedGraded.mk_congr (Nat.mul_one (s 2)),
    Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_mul_mk,
    Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_congr (zero_add _)]
  rfl

private lemma eval_homogeneous_mem_pow {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m : ℕ}
    {P : MvPolynomial (Fin 3) S} (hP : P.IsHomogeneous m) :
    eval (paramTuple u v z) P ∈ maximalIdeal S ^ m := by
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun s hs ↦ ?_
  have hdeg : s 0 + s 1 + s 2 = m := by rw [← weight_one_fin3]; exact hP (mem_support_iff.mp hs)
  rw [eval_monomial, prod_paramTuple_pow]
  simpa [hdeg] using Ideal.mul_mem_left _ (P.coeff s) (monomial_eval_mem_pow hspan s)

private lemma tangentConeEquiv3_map_homogeneous (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m : ℕ}
    {P : MvPolynomial (Fin 3) S} (hP : P.IsHomogeneous m) :
    tangentConeEquiv3 hdim hspan (MvPolynomial.map (residue S) P) =
      Ideal.AssociatedGraded.mk (maximalIdeal S) m
        ⟨eval (paramTuple u v z) P, eval_homogeneous_mem_pow hspan hP⟩ := by
  classical
  have hdeg (s : {s // s ∈ P.support}) : s.1 0 + s.1 1 + s.1 2 = m := by
    rw [← weight_one_fin3]; exact hP (mem_support_iff.mp s.2)
  have hsum : MvPolynomial.map (residue S) P =
      ∑ s ∈ P.support.attach, monomial s.1 (residue S (P.coeff s.1)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun s _ ↦ MvPolynomial.map_monomial _ _ _
  have hrhs : (⟨eval (paramTuple u v z) P, eval_homogeneous_mem_pow hspan hP⟩ :
      ↥(maximalIdeal S ^ m)) =
      ∑ s ∈ P.support.attach,
        ⟨P.coeff s.1 * (u ^ (s.1 0) * v ^ (s.1 1) * z ^ (s.1 2)),
          hdeg s ▸ Ideal.mul_mem_left _ (P.coeff s.1) (monomial_eval_mem_pow hspan s.1)⟩ := by
    ext
    rw [Submodule.coe_sum]
    change eval (paramTuple u v z) P = _
    conv_lhs => rw [P.as_sum, map_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [eval_monomial, prod_paramTuple_pow]
  rw [hsum, map_sum, hrhs, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [tangentConeEquiv3_monomial hdim hspan s.1 (P.coeff s.1),
      Ideal.AssociatedGraded.mk_congr (hdeg s)]

end InitialForm

/-- Fixed set-theoretic section of `residue S : S →+* ResidueField S` sending `0 ↦ 0`. -/
noncomputable def residueSection (S : Type u) [CommRing S] [IsLocalRing S] :
    ResidueField S → S := fun c ↦
  let _ := Classical.propDecidable (c = 0)
  if c = 0 then 0 else Classical.choose (Ideal.Quotient.mk_surjective c)

section LiftForm

variable {S : Type u} [CommRing S] [IsLocalRing S]

@[simp] theorem residueSection_zero : residueSection S 0 = 0 := by simp [residueSection]

@[simp]
theorem residue_residueSection (c : ResidueField S) : residue S (residueSection S c) = c := by
  dsimp only [residueSection]; split_ifs with hc
  · rw [hc, map_zero]
  · exact Classical.choose_spec (Ideal.Quotient.mk_surjective c)

/-- Lift a polynomial over `ResidueField S` to `S` via `residueSection S`. -/
noncomputable def liftForm (F : MvPolynomial (Fin 3) (ResidueField S)) :
    MvPolynomial (Fin 3) S :=
  let _ := Classical.decEq (Fin 3 →₀ ℕ)
  ∑ s ∈ F.support, monomial s (residueSection S (F.coeff s))

private lemma coeff_liftForm (F : MvPolynomial (Fin 3) (ResidueField S)) (s : Fin 3 →₀ ℕ) :
    (liftForm F).coeff s = residueSection S (F.coeff s) := by
  classical
  dsimp only [liftForm]; rw [coeff_sum]
  by_cases hs : s ∈ F.support
  · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [coeff_monomial, hts])
      (fun h ↦ absurd hs h), coeff_monomial]; simp
  · rw [Finset.sum_eq_zero fun t ht ↦ by
      simp [coeff_monomial, show t ≠ s from fun h ↦ hs (h ▸ ht)],
      notMem_support_iff.mp hs, residueSection_zero]

private lemma map_residue_liftForm (F : MvPolynomial (Fin 3) (ResidueField S)) :
    MvPolynomial.map (residue S) (liftForm F) = F := by
  ext s; rw [coeff_map, coeff_liftForm, residue_residueSection]

private lemma liftForm_isHomogeneous {m : ℕ} {F : MvPolynomial (Fin 3) (ResidueField S)}
    (hF : F.IsHomogeneous m) : (liftForm F).IsHomogeneous m := fun s hs ↦ by
  rw [coeff_liftForm] at hs
  exact hF fun h0 ↦ hs (by rw [h0, residueSection_zero])

end LiftForm

section InitialForm2

variable {S : Type u} [CommRing S] [IsRegularLocalRing S]

theorem initialForm_isHomogeneous (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (m : ℕ) {f : S}
    (hf : f ∈ maximalIdeal S ^ m) : (initialForm hdim hspan m hf).IsHomogeneous m := by
  classical
  set F := initialForm hdim hspan m hf
  have hF_eq : tangentConeEquiv3 hdim hspan F =
      Ideal.AssociatedGraded.mk (maximalIdeal S) m ⟨f, hf⟩ :=
    (tangentConeEquiv3 hdim hspan).apply_symm_apply _
  have hev (j : ℕ) : ∃ y : ↥(maximalIdeal S ^ j),
      tangentConeEquiv3 hdim hspan (F.homogeneousComponent j) =
        Ideal.AssociatedGraded.mk (maximalIdeal S) j y := by
    let P := liftForm (F.homogeneousComponent j)
    have hP : P.IsHomogeneous j := liftForm_isHomogeneous (homogeneousComponent_isHomogeneous j F)
    refine ⟨⟨eval (paramTuple u v z) P, eval_homogeneous_mem_pow hspan hP⟩, ?_⟩
    have hmap : MvPolynomial.map (residue S) P = F.homogeneousComponent j := map_residue_liftForm _
    rw [← hmap]; exact tangentConeEquiv3_map_homogeneous hdim hspan hP
  choose y hy using hev
  have hds : (DirectSum.of (maximalIdeal S).GradedPiece m (Submodule.Quotient.mk ⟨f, hf⟩) :
      (maximalIdeal S).AssociatedGraded) =
      ∑ j ∈ Finset.range (F.totalDegree + 1),
        DirectSum.of (maximalIdeal S).GradedPiece j (Submodule.Quotient.mk (y j)) := by
    have h1 : tangentConeEquiv3 hdim hspan F =
        ∑ j ∈ Finset.range (F.totalDegree + 1),
          tangentConeEquiv3 hdim hspan (F.homogeneousComponent j) := by
      conv_lhs => rw [← sum_homogeneousComponent F]; rw [map_sum]
    rw [hF_eq] at h1; simpa only [Ideal.AssociatedGraded.mk_apply, hy] using h1
  have hcomp_zero : ∀ k ≠ m, F.homogeneousComponent k = 0 := fun k hk ↦ by
    by_cases hklt : k ∈ Finset.range (F.totalDegree + 1)
    · have hkval := congrArg (fun g : (maximalIdeal S).AssociatedGraded ↦ g k) hds
      simp only [DirectSum.of_eq_of_ne m k _ hk, DirectSum.sum_apply] at hkval
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ DirectSum.of_eq_of_ne j k _ hjk.symm)
        (fun h ↦ absurd hklt h), DirectSum.of_eq_same] at hkval
      have hzero : tangentConeEquiv3 hdim hspan (F.homogeneousComponent k) = 0 := by
        rw [hy k, Ideal.AssociatedGraded.mk_apply, ← hkval, map_zero]
      exact (tangentConeEquiv3 hdim hspan).injective (hzero.trans (map_zero _).symm)
    · exact homogeneousComponent_eq_zero k F (by simpa using hklt)
  have hF_is : F = F.homogeneousComponent m := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    by_cases hmlt : m ∈ Finset.range (F.totalDegree + 1)
    · exact Finset.sum_eq_single m (fun j _ hjm ↦ hcomp_zero j hjm) (fun h ↦ absurd hmlt h)
    · rw [Finset.sum_eq_zero (fun j hj ↦ hcomp_zero j (fun h ↦ hmlt (h ▸ hj)))]
      exact (homogeneousComponent_eq_zero m F (by simpa using hmlt)).symm
  rw [hF_is]; exact homogeneousComponent_isHomogeneous m F

@[simp]
theorem initialForm_eq_zero_iff (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (m : ℕ) {f : S}
    (hf : f ∈ maximalIdeal S ^ m) :
    initialForm hdim hspan m hf = 0 ↔ f ∈ maximalIdeal S ^ (m + 1) := by
  rw [initialForm, map_eq_zero_iff _ (tangentConeEquiv3 hdim hspan).symm.injective,
    Ideal.AssociatedGraded.mk_eq_zero_iff]

theorem initialForm_add (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (m : ℕ) {f g : S}
    (hf : f ∈ maximalIdeal S ^ m) (hg : g ∈ maximalIdeal S ^ m) :
    initialForm hdim hspan m (add_mem hf hg) =
      initialForm hdim hspan m hf + initialForm hdim hspan m hg := by
  simp only [initialForm, ← map_add]; rfl

theorem initialForm_mul (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m n : ℕ} {f g : S}
    (hf : f ∈ maximalIdeal S ^ m) (hg : g ∈ maximalIdeal S ^ n) :
    initialForm hdim hspan (m + n) (pow_add (maximalIdeal S) m n ▸ Ideal.mul_mem_mul hf hg) =
      initialForm hdim hspan m hf * initialForm hdim hspan n hg := by
  rw [initialForm, initialForm, initialForm, ← map_mul, Ideal.AssociatedGraded.mk_mul_mk]

theorem sub_eval_lift_mem_pow_succ (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m : ℕ} {f : S}
    (hf : f ∈ maximalIdeal S ^ m) {P : MvPolynomial (Fin 3) S} (hP : P.IsHomogeneous m)
    (hlift : MvPolynomial.map (residue S) P = initialForm hdim hspan m hf) :
    f - eval (paramTuple u v z) P ∈ maximalIdeal S ^ (m + 1) := by
  have hPmem := eval_homogeneous_mem_pow hspan hP
  have h1 : Ideal.AssociatedGraded.mk (maximalIdeal S) m ⟨f, hf⟩ =
      Ideal.AssociatedGraded.mk (maximalIdeal S) m ⟨eval (paramTuple u v z) P, hPmem⟩ := by
    rw [← tangentConeEquiv3_map_homogeneous hdim hspan hP, hlift, initialForm,
      RingEquiv.apply_symm_apply]
  exact (Ideal.AssociatedGraded.mk_eq_zero_iff
    ⟨f - eval (paramTuple u v z) P, sub_mem hf hPmem⟩).mp <| by
      change Ideal.AssociatedGraded.mk (maximalIdeal S) m
        (⟨f, hf⟩ - ⟨eval (paramTuple u v z) P, hPmem⟩) = 0
      rw [map_sub, h1, sub_self]

theorem initialForm_eq_of_sub_eval_mem (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m : ℕ} {f : S}
    (hf : f ∈ maximalIdeal S ^ m) {P : MvPolynomial (Fin 3) S} (hP : P.IsHomogeneous m)
    (hsub : f - eval (paramTuple u v z) P ∈ maximalIdeal S ^ (m + 1)) :
    initialForm hdim hspan m hf = MvPolynomial.map (residue S) P := by
  have hPmem := eval_homogeneous_mem_pow hspan hP
  apply (tangentConeEquiv3 hdim hspan).injective
  rw [initialForm, RingEquiv.apply_symm_apply, tangentConeEquiv3_map_homogeneous hdim hspan hP,
    ← sub_eq_zero, ← map_sub]
  exact (Ideal.AssociatedGraded.mk_eq_zero_iff
    ⟨f - eval (paramTuple u v z) P, sub_mem hf hPmem⟩).mpr hsub

end InitialForm2

section WeightedFiltration

variable {S : Type u} [CommRing S]

/-- The rational weight of a 3-variable exponent `s : Fin 3 →₀ ℕ` for weights `(α, β, 1)`. -/
@[expose] def monomialWeight (α β : ℚ) (s : Fin 3 →₀ ℕ) : ℚ :=
  (s 0 : ℚ) * α + (s 1 : ℚ) * β + (s 2 : ℚ)

theorem monomialWeight_def (α β : ℚ) (s : Fin 3 →₀ ℕ) :
    monomialWeight α β s = (s 0 : ℚ) * α + (s 1 : ℚ) * β + (s 2 : ℚ) := rfl

@[simp]
theorem monomialWeight_add (α β : ℚ) (s t : Fin 3 →₀ ℕ) :
    monomialWeight α β (s + t) = monomialWeight α β s + monomialWeight α β t := by
  simp only [monomialWeight, Finsupp.add_apply, Nat.cast_add]; ring

/-- The weighted ideal `I_{α, β, ≥ r}` generated by monomials `u^i v^j z^l` of weight `≥ r`. -/
@[expose] def weightedIdeal (u v z : S) (α β r : ℚ) : Ideal S :=
  Ideal.span {x : S | ∃ i j l : ℕ, (i : ℚ) * α + (j : ℚ) * β + (l : ℚ) ≥ r ∧
    x = u ^ i * v ^ j * z ^ l}

/-- The strict weighted ideal `I_{α, β, > r}` generated by `u^i v^j z^l` of weight `> r`. -/
@[expose] def weightedIdealGT (u v z : S) (α β r : ℚ) : Ideal S :=
  Ideal.span {x : S | ∃ i j l : ℕ, (i : ℚ) * α + (j : ℚ) * β + (l : ℚ) > r ∧
    x = u ^ i * v ^ j * z ^ l}

theorem weightedIdeal_anti (u v z : S) (α β : ℚ) {r₁ r₂ : ℚ} (h : r₁ ≤ r₂) :
    weightedIdeal u v z α β r₂ ≤ weightedIdeal u v z α β r₁ :=
  Ideal.span_mono fun _ ⟨i, j, l, hw, hx⟩ ↦ ⟨i, j, l, h.trans hw, hx⟩

theorem weightedIdealGT_le_weightedIdeal (u v z : S) (α β r : ℚ) :
    weightedIdealGT u v z α β r ≤ weightedIdeal u v z α β r :=
  Ideal.span_mono fun _ ⟨i, j, l, hw, hx⟩ ↦ ⟨i, j, l, hw.le, hx⟩

theorem weightedIdeal_le_weightedIdealGT_of_lt (u v z : S) (α β : ℚ) {r₁ r₂ : ℚ} (h : r₁ < r₂) :
    weightedIdeal u v z α β r₂ ≤ weightedIdealGT u v z α β r₁ :=
  Ideal.span_mono fun _ ⟨i, j, l, hw, hx⟩ ↦ ⟨i, j, l, lt_of_lt_of_le h hw, hx⟩

theorem monomial_mem_weightedIdeal (u v z : S) {α β r : ℚ} {i j l : ℕ}
    (hw : (i : ℚ) * α + (j : ℚ) * β + (l : ℚ) ≥ r) :
    u ^ i * v ^ j * z ^ l ∈ weightedIdeal u v z α β r :=
  Ideal.subset_span ⟨i, j, l, hw, rfl⟩

theorem monomial_mem_weightedIdealGT (u v z : S) {α β r : ℚ} {i j l : ℕ}
    (hw : (i : ℚ) * α + (j : ℚ) * β + (l : ℚ) > r) :
    u ^ i * v ^ j * z ^ l ∈ weightedIdealGT u v z α β r :=
  Ideal.subset_span ⟨i, j, l, hw, rfl⟩

theorem weightedIdeal_mul_le (u v z : S) (α β r₁ r₂ : ℚ) :
    weightedIdeal u v z α β r₁ * weightedIdeal u v z α β r₂ ≤
      weightedIdeal u v z α β (r₁ + r₂) := by
  rw [weightedIdeal, weightedIdeal, Ideal.span_mul_span]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨_, ⟨i₁, j₁, l₁, h₁, rfl⟩, _, ⟨i₂, j₂, l₂, h₂, rfl⟩, rfl⟩
  dsimp only
  rw [show u ^ i₁ * v ^ j₁ * z ^ l₁ * (u ^ i₂ * v ^ j₂ * z ^ l₂) =
    u ^ (i₁ + i₂) * v ^ (j₁ + j₂) * z ^ (l₁ + l₂) by rw [pow_add, pow_add, pow_add]; ring]
  exact monomial_mem_weightedIdeal u v z (by push_cast; linarith)

theorem weightedIdeal_mul_weightedIdealGT_le (u v z : S) (α β r₁ r₂ : ℚ) :
    weightedIdeal u v z α β r₁ * weightedIdealGT u v z α β r₂ ≤
      weightedIdealGT u v z α β (r₁ + r₂) := by
  rw [weightedIdeal, weightedIdealGT, Ideal.span_mul_span]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨_, ⟨i₁, j₁, l₁, h₁, rfl⟩, _, ⟨i₂, j₂, l₂, h₂, rfl⟩, rfl⟩
  dsimp only
  rw [show u ^ i₁ * v ^ j₁ * z ^ l₁ * (u ^ i₂ * v ^ j₂ * z ^ l₂) =
    u ^ (i₁ + i₂) * v ^ (j₁ + j₂) * z ^ (l₁ + l₂) by rw [pow_add, pow_add, pow_add]; ring]
  exact monomial_mem_weightedIdealGT u v z (by push_cast; linarith)

theorem span_pow_le_weightedIdeal (u v z : S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (r : ℚ) :
    ∃ N : ℕ, Ideal.span ({u, v, z} : Set S) ^ N ≤ weightedIdeal u v z α β r := by
  let c : ℚ := min (min α β) 1
  have hc : 0 < c := lt_min (lt_min hα hβ) one_pos
  have hcα : c ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have hcβ : c ≤ β := (min_le_left _ _).trans (min_le_right _ _)
  have hc1 : c ≤ 1 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (r / c)
  refine ⟨N, ?_⟩
  have hle : ∀ n : ℕ, Ideal.span ({u, v, z} : Set S) ^ n ≤
      Ideal.span {x : S | ∃ i j l : ℕ, i + j + l = n ∧ x = u ^ i * v ^ j * z ^ l} := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff]
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, 0, 0, rfl, by simp⟩) isUnit_one
    | succ n ih =>
      rw [pow_succ]; refine (Ideal.mul_mono ih le_rfl).trans ?_
      rw [Ideal.span_mul_span]; refine Ideal.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, j, l, hijl, rfl⟩, y, hy, rfl⟩
      rcases hy with rfl | rfl | rfl
      · exact Ideal.subset_span ⟨i + 1, j, l, by omega, by dsimp only; rw [pow_succ]; ring⟩
      · exact Ideal.subset_span ⟨i, j + 1, l, by omega, by dsimp only; rw [pow_succ]; ring⟩
      · exact Ideal.subset_span ⟨i, j, l + 1, by omega, by dsimp only; rw [pow_succ]; ring⟩
  refine (hle N).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, j, l, hijl, rfl⟩
  apply monomial_mem_weightedIdeal
  have hrc : r < (N : ℚ) * c := (div_lt_iff₀ hc).mp hN
  have hNcast : (N : ℚ) = (i : ℚ) + (j : ℚ) + (l : ℚ) := by exact_mod_cast hijl.symm
  nlinarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) j, Nat.cast_nonneg (α := ℚ) l]

theorem span_pow_le_weightedIdealGT (u v z : S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (r : ℚ) :
    ∃ N : ℕ, Ideal.span ({u, v, z} : Set S) ^ N ≤ weightedIdealGT u v z α β r := by
  obtain ⟨N, hN⟩ := span_pow_le_weightedIdeal u v z hα hβ (r + 1)
  exact ⟨N, hN.trans (weightedIdeal_le_weightedIdealGT_of_lt u v z α β (by linarith))⟩

theorem weightedIdeal_le_span_of_pos (u v z : S) {α β r : ℚ} (hr : 0 < r) :
    weightedIdeal u v z α β r ≤ Ideal.span ({u, v, z} : Set S) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, j, l, hw, rfl⟩
  have hne : i ≠ 0 ∨ j ≠ 0 ∨ l ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl, rfl⟩; simp at hw; linarith
  rcases hne with hi | hj | hl
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [pow_succ]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [pow_succ]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
  · obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
    rw [pow_succ]; exact Ideal.mul_mem_left _ _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

theorem radical_weightedIdeal_eq_maximalIdeal [IsLocalRing S] {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β r : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) :
    (weightedIdeal u v z α β r).radical = maximalIdeal S := by
  obtain ⟨N, hN⟩ := span_pow_le_weightedIdeal u v z hα hβ r
  rw [hspan] at hN
  refine le_antisymm ((Ideal.radical_mono ((weightedIdeal_le_span_of_pos u v z hr).trans
    hspan.le)).trans (maximalIdeal.isMaximal S).isPrime.radical.le) fun x hx ↦
      ⟨N, hN (Ideal.pow_mem_pow hx N)⟩

theorem map_weightedIdeal {T : Type*} [CommRing T] (φ : S →+* T) (u v z : S) (α β r : ℚ) :
    (weightedIdeal u v z α β r).map φ = weightedIdeal (φ u) (φ v) (φ z) α β r := by
  rw [weightedIdeal, weightedIdeal, Ideal.map_span]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨i, j, l, hw, rfl⟩, rfl⟩; exact ⟨i, j, l, hw, by simp⟩
  · rintro ⟨i, j, l, hw, rfl⟩; exact ⟨u ^ i * v ^ j * z ^ l, ⟨i, j, l, hw, rfl⟩, by simp⟩

theorem map_weightedIdealGT {T : Type*} [CommRing T] (φ : S →+* T) (u v z : S) (α β r : ℚ) :
    (weightedIdealGT u v z α β r).map φ = weightedIdealGT (φ u) (φ v) (φ z) α β r := by
  rw [weightedIdealGT, weightedIdealGT, Ideal.map_span]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨i, j, l, hw, rfl⟩, rfl⟩; exact ⟨i, j, l, hw, by simp⟩
  · rintro ⟨i, j, l, hw, rfl⟩; exact ⟨u ^ i * v ^ j * z ^ l, ⟨i, j, l, hw, rfl⟩, by simp⟩

/-- For any ideal `I` containing `𝔪^N`, completion induces `S ⧸ I ≃+* S^∧ ⧸ I S^∧`. -/
noncomputable def quotientEquivAdicCompletionOfPowLe [IsLocalRing S] [IsNoetherianRing S]
    {I : Ideal S} {N : ℕ} (hN : maximalIdeal S ^ N ≤ I) :
    S ⧸ I ≃+* AdicCompletion (maximalIdeal S) S ⧸
      I.map (algebraMap S (AdicCompletion (maximalIdeal S) S)) := by
  let ι := algebraMap S (AdicCompletion (maximalIdeal S) S)
  have hfg : (maximalIdeal S).FG := (maximalIdeal S).fg_of_isNoetherianRing
  refine RingEquiv.ofBijective (Ideal.quotientMap (I.map ι) ι Ideal.le_comap_map) ⟨?_, ?_⟩
  · refine Ideal.quotientMap_injective' fun x hx ↦ ?_
    rw [Ideal.mem_comap] at hx
    let eN : S ⧸ maximalIdeal S ^ N ≃+* AdicCompletion (maximalIdeal S) S ⧸
        (maximalIdeal S).map ι ^ N :=
      RingEquiv.ofBijective _ (AdicCompletion.quotientMap_algebraMap_bijective hfg N
        (H := by rw [← Ideal.map_pow]; exact Ideal.le_comap_map))
    have hmap : eN (Ideal.Quotient.mk (maximalIdeal S ^ N) x) ∈
        (I.map (Ideal.Quotient.mk (maximalIdeal S ^ N))).map eN.toRingHom := by
      rw [Ideal.map_map]
      have hcomp : eN.toRingHom.comp (Ideal.Quotient.mk (maximalIdeal S ^ N)) =
          (Ideal.Quotient.mk _).comp ι := by ext s; rfl
      rw [hcomp, ← Ideal.map_map]; exact Ideal.mem_map_of_mem _ hx
    obtain ⟨q, hqI, hqe⟩ := (Ideal.mem_map_iff_of_surjective _ eN.surjective).mp hmap
    have hmk : Ideal.Quotient.mk (maximalIdeal S ^ N) x ∈
        I.map (Ideal.Quotient.mk (maximalIdeal S ^ N)) := eN.injective hqe ▸ hqI
    obtain ⟨y, hyI, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmk
    simpa using sub_mem hyI (hN (Ideal.Quotient.eq.mp hyx))
  · intro q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg N y
    refine ⟨Ideal.Quotient.mk I x, Ideal.Quotient.eq.mpr ?_⟩
    exact Ideal.map_mono hN (by simpa [neg_sub] using neg_mem hx)

theorem algebraMap_mem_map_iff_of_pow_le [IsLocalRing S] [IsNoetherianRing S]
    {I : Ideal S} {N : ℕ} (hN : maximalIdeal S ^ N ≤ I) (f : S) :
    algebraMap S (AdicCompletion (maximalIdeal S) S) f ∈
      I.map (algebraMap S (AdicCompletion (maximalIdeal S) S)) ↔ f ∈ I := by
  refine ⟨fun h ↦ ?_, Ideal.mem_map_of_mem _⟩
  have hzero : quotientEquivAdicCompletionOfPowLe hN (Ideal.Quotient.mk I f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((quotientEquivAdicCompletionOfPowLe hN).injective (hzero.trans (map_zero _).symm))

/-- Completion isomorphism `S ⧸ weightedIdeal u v z α β r ≃+* S^∧ ⧸ weightedIdeal (ι u) ...`. -/
noncomputable def weightedIdealQuotientEquivAdicCompletion [IsLocalRing S] [IsNoetherianRing S]
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (r : ℚ) :
    S ⧸ weightedIdeal u v z α β r ≃+*
      AdicCompletion (maximalIdeal S) S ⧸
        weightedIdeal (algebraMap S (AdicCompletion (maximalIdeal S) S) u)
          (algebraMap S (AdicCompletion (maximalIdeal S) S) v)
          (algebraMap S (AdicCompletion (maximalIdeal S) S) z) α β r := by
  have hN : maximalIdeal S ^ Classical.choose (span_pow_le_weightedIdeal u v z hα hβ r) ≤
      weightedIdeal u v z α β r :=
    hspan ▸ Classical.choose_spec (span_pow_le_weightedIdeal u v z hα hβ r)
  exact (quotientEquivAdicCompletionOfPowLe hN).trans
    (Ideal.quotEquivOfEq (map_weightedIdeal _ u v z α β r))

theorem algebraMap_mem_weightedIdeal_iff [IsLocalRing S] [IsNoetherianRing S]
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (r : ℚ) (f : S) :
    algebraMap S (AdicCompletion (maximalIdeal S) S) f ∈
      weightedIdeal (algebraMap S (AdicCompletion (maximalIdeal S) S) u)
        (algebraMap S (AdicCompletion (maximalIdeal S) S) v)
        (algebraMap S (AdicCompletion (maximalIdeal S) S) z) α β r ↔
      f ∈ weightedIdeal u v z α β r := by
  obtain ⟨N, hN⟩ := span_pow_le_weightedIdeal u v z hα hβ r
  rw [← map_weightedIdeal, algebraMap_mem_map_iff_of_pow_le (hspan ▸ hN)]

theorem algebraMap_mem_weightedIdealGT_iff [IsLocalRing S] [IsNoetherianRing S]
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (r : ℚ) (f : S) :
    algebraMap S (AdicCompletion (maximalIdeal S) S) f ∈
      weightedIdealGT (algebraMap S (AdicCompletion (maximalIdeal S) S) u)
        (algebraMap S (AdicCompletion (maximalIdeal S) S) v)
        (algebraMap S (AdicCompletion (maximalIdeal S) S) z) α β r ↔
      f ∈ weightedIdealGT u v z α β r := by
  obtain ⟨N, hN⟩ := span_pow_le_weightedIdealGT u v z hα hβ r
  rw [← map_weightedIdealGT, algebraMap_mem_map_iff_of_pow_le (hspan ▸ hN)]

end WeightedFiltration

section WeightedInitialFormAndTaylor

/-- A 3-variable polynomial is `(α, β, 1)`-weighted homogeneous of rational degree `r`. -/
@[expose] def IsWeightedHomogeneous3 {R : Type*} [CommSemiring R]
    (α β r : ℚ) (F : MvPolynomial (Fin 3) R) : Prop :=
  ∀ s ∈ F.support, monomialWeight α β s = r

private lemma mem_support_add_or {R : Type*} [CommRing R] {P Q : MvPolynomial (Fin 3) R}
    {s : Fin 3 →₀ ℕ} (hs : s ∈ (P + Q).support) : s ∈ P.support ∨ s ∈ Q.support :=
  Finset.mem_union.mp (MvPolynomial.support_add hs)

private lemma mem_support_sub_or {R : Type*} [CommRing R] {P Q : MvPolynomial (Fin 3) R}
    {s : Fin 3 →₀ ℕ} (hs : s ∈ (P - Q).support) : s ∈ P.support ∨ s ∈ Q.support := by
  by_contra h; push Not at h
  rw [mem_support_iff, coeff_sub, notMem_support_iff.mp h.1, notMem_support_iff.mp h.2,
    sub_self] at hs
  exact hs rfl

private lemma exists_poly_of_mem_weightedIdealGT {S : Type u} [CommRing S]
    {u v z : S} {α β r : ℚ} {x : S} (hx : x ∈ weightedIdealGT u v z α β r) :
    ∃ G : MvPolynomial (Fin 3) S, (∀ s ∈ G.support, r < monomialWeight α β s) ∧
      eval (paramTuple u v z) G = x := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, j, l, hw, rfl⟩
    let s : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i, j, l]
    refine ⟨monomial s 1, fun t ht ↦ ?_,
      by rw [eval_monomial, one_mul, prod_paramTuple_pow]; simp [s]⟩
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
    simpa [monomialWeight, s] using hw
  · exact ⟨0, by simp, map_zero _⟩
  · rintro _ _ _ _ ⟨G₁, hG₁, rfl⟩ ⟨G₂, hG₂, rfl⟩
    exact ⟨G₁ + G₂, fun s hs ↦ (mem_support_add_or hs).elim (hG₁ s) (hG₂ s), map_add _ _ _⟩
  · rintro a _ _ ⟨G, hG, rfl⟩
    refine ⟨C a * G, fun s hs ↦ hG s (mem_support_iff.mpr fun h0 ↦ ?_), by simp⟩
    rw [mem_support_iff, coeff_C_mul, h0, mul_zero] at hs; exact hs rfl

variable {S : Type u} [CommRing S] [IsRegularLocalRing S]

private lemma mem_span_triple_iff {u v z x : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (hx : x ∈ maximalIdeal S) :
    ∃ a b c : S, x = a * u + b * v + c * z := by
  rw [← hspan, Ideal.mem_span_insert] at hx; obtain ⟨a, y, hy, rfl⟩ := hx
  rw [Ideal.mem_span_insert] at hy; obtain ⟨b, w, hw, rfl⟩ := hy
  rw [Ideal.mem_span_singleton'] at hw; obtain ⟨c, rfl⟩ := hw
  exact ⟨a, b, c, by ring⟩

/-- Weighted linear independence: if an `(α, β, 1)`-weighted homogeneous degree-`r` polynomial
evaluates into `weightedIdealGT u v z α β r`, then all its coefficients lie in `𝔪`. -/
theorem map_residue_eq_zero_of_eval_mem_weightedIdealGT (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β r : ℚ} (hα : 0 < α) (hβ : 0 < β)
    {F : MvPolynomial (Fin 3) S} (hF : IsWeightedHomogeneous3 α β r F)
    (hmem : eval (paramTuple u v z) F ∈ weightedIdealGT u v z α β r) :
    MvPolynomial.map (residue S) F = 0 := by
  classical
  obtain ⟨G₀, hG₀, hG₀_eq⟩ := exists_poly_of_mem_weightedIdealGT hmem
  have hstep : ∀ k : ℕ, ∃ (Fk Gk : MvPolynomial (Fin 3) S),
      IsWeightedHomogeneous3 α β r Fk ∧ (∀ s ∈ Gk.support, r < monomialWeight α β s) ∧
      (∀ s, s 0 + s 1 + s 2 < k → Fk.coeff s = 0 ∧ Gk.coeff s = 0) ∧
      (∀ s, k ≤ s 0 + s 1 + s 2 → Fk.coeff s = F.coeff s) ∧
      (∀ s, s 0 + s 1 + s 2 < k → F.coeff s ∈ maximalIdeal S) ∧
      eval (paramTuple u v z) (Fk - Gk) = 0 := fun k ↦ by
    induction k with
    | zero =>
      exact ⟨F, G₀, hF, hG₀, fun _ h ↦ by omega, fun _ _ ↦ rfl, fun _ h ↦ by omega,
        by rw [map_sub, hG₀_eq, sub_self]⟩
    | succ k ih =>
      obtain ⟨Fk, Gk, hFk, hGk, hlt, hge, hFm, hev⟩ := ih
      let P := Fk - Gk; let Pk := P.homogeneousComponent k
      have hP_ge : ∀ s ∈ P.support, k ≤ s 0 + s 1 + s 2 := fun s hs ↦ by
        by_contra h; push Not at h
        rw [mem_support_iff, coeff_sub, (hlt s h).1, (hlt s h).2, sub_self] at hs; exact hs rfl
      have hrem_mem : eval (paramTuple u v z) (P - Pk) ∈ maximalIdeal S ^ (k + 1) := by
        rw [(P - Pk).as_sum, map_sum]; refine Ideal.sum_mem _ fun s hs ↦ ?_
        have hne : (P - Pk).coeff s ≠ 0 := mem_support_iff.mp hs
        have hPne : P.coeff s ≠ 0 := fun h0 ↦
          hne (by simp [Pk, coeff_homogeneousComponent, h0])
        have hsge := hP_ge s (mem_support_iff.mpr hPne)
        have hsne : s 0 + s 1 + s 2 ≠ k := fun heq ↦ by
          apply hne
          rw [coeff_sub, show Pk.coeff s = P.coeff s by
            rw [coeff_homogeneousComponent, degree_fin3]; simp [heq], sub_self]
        rw [eval_monomial, prod_paramTuple_pow]
        exact Ideal.pow_le_pow_right (by omega)
          (Ideal.mul_mem_left _ _ (monomial_eval_mem_pow hspan s))
      have hPk_zero : MvPolynomial.map (residue S) Pk = 0 := by
        have hPk_eval : eval (paramTuple u v z) Pk ∈ maximalIdeal S ^ (k + 1) := by
          rw [show eval (paramTuple u v z) Pk = - eval (paramTuple u v z) (P - Pk) by
            rw [map_sub, hev, zero_sub, neg_neg]]
          exact neg_mem hrem_mem
        have h0 := initialForm_eq_of_sub_eval_mem hdim hspan (zero_mem (maximalIdeal S ^ k))
          (homogeneousComponent_isHomogeneous k P) (by simpa using neg_mem hPk_eval)
        exact h0.symm.trans ((initialForm_eq_zero_iff hdim hspan k _).mpr (zero_mem _))
      have hP_mem_m : ∀ s, s 0 + s 1 + s 2 = k → P.coeff s ∈ maximalIdeal S := fun s hs ↦ by
        have hc : residue S (Pk.coeff s) = 0 := by
          simpa [coeff_map] using congrArg (fun q ↦ q.coeff s) hPk_zero
        rw [show Pk.coeff s = P.coeff s by
          rw [coeff_homogeneousComponent, degree_fin3]; simp [hs]] at hc
        exact Ideal.Quotient.eq_zero_iff_mem.mp hc
      have hFk_m : ∀ s, s 0 + s 1 + s 2 = k → Fk.coeff s ∈ maximalIdeal S := fun s hs ↦ by
        by_cases hsf : s ∈ Fk.support
        · have hsg : Gk.coeff s = 0 := by
            by_contra hne; exact (ne_of_lt (hGk s (mem_support_iff.mpr hne))) (hFk s hsf).symm
          simpa [P, coeff_sub, hsg] using hP_mem_m s hs
        · rw [notMem_support_iff.mp hsf]; exact zero_mem _
      have hdecomp : ∀ s ∈ Pk.support, ∃ a b c : S, P.coeff s = a * u + b * v + c * z :=
        fun s hs ↦ mem_span_triple_iff hspan (hP_mem_m s (by
          rw [← weight_one_fin3]
          exact homogeneousComponent_isHomogeneous k P (mem_support_iff.mp hs)))
      let push : MvPolynomial (Fin 3) S := ∑ s ∈ Pk.support.attach,
        let a := Classical.choose (hdecomp s.1 s.2)
        let b := Classical.choose (Classical.choose_spec (hdecomp s.1 s.2))
        let c := Classical.choose (Classical.choose_spec (Classical.choose_spec (hdecomp s.1 s.2)))
        monomial (s.1 + Finsupp.single 0 1) a + monomial (s.1 + Finsupp.single 1 1) b +
          monomial (s.1 + Finsupp.single 2 1) c
      have hpush_supp : ∀ t ∈ push.support,
          r < monomialWeight α β t ∧ k + 1 ≤ t 0 + t 1 + t 2 := fun t ht ↦ by
        have hex : ∃ s ∈ Pk.support.attach,
            let a := Classical.choose (hdecomp s.1 s.2)
            let b := Classical.choose (Classical.choose_spec (hdecomp s.1 s.2))
            let c := Classical.choose
              (Classical.choose_spec (Classical.choose_spec (hdecomp s.1 s.2)))
            t ∈ (monomial (s.1 + Finsupp.single 0 1) a + monomial (s.1 + Finsupp.single 1 1) b +
              monomial (s.1 + Finsupp.single 2 1) c).support := by
          by_contra hall; push Not at hall
          apply mem_support_iff.mp ht
          dsimp only [push]; rw [coeff_sum]
          exact Finset.sum_eq_zero fun s hs ↦ notMem_support_iff.mp (hall s hs)
        obtain ⟨⟨s, hs⟩, -, hts⟩ := hex
        have hs_deg : s 0 + s 1 + s 2 = k := by
          rw [← weight_one_fin3]
          exact homogeneousComponent_isHomogeneous k P (mem_support_iff.mp hs)
        have hs_wt : r ≤ monomialWeight α β s := by
          have hPne : P.coeff s ≠ 0 := by
            have h := mem_support_iff.mp hs
            rwa [show Pk.coeff s = P.coeff s by
              rw [coeff_homogeneousComponent, degree_fin3]; simp [hs_deg]] at h
          by_cases hsf : s ∈ Fk.support
          · exact (hFk s hsf).ge
          · exact (hGk s (mem_support_iff.mpr fun h0 ↦ hPne <| by
              simp [P, notMem_support_iff.mp hsf, h0])).le
        rcases mem_support_add_or hts with h12 | h3
        · rcases mem_support_add_or h12 with h1 | h2
          · obtain rfl := Finset.mem_singleton.mp (support_monomial_subset h1)
            have hw0 : monomialWeight α β (Finsupp.single 0 1) = α := by simp [monomialWeight]
            exact ⟨by rw [monomialWeight_add, hw0]; linarith, by simp; omega⟩
          · obtain rfl := Finset.mem_singleton.mp (support_monomial_subset h2)
            have hw1 : monomialWeight α β (Finsupp.single 1 1) = β := by simp [monomialWeight]
            exact ⟨by rw [monomialWeight_add, hw1]; linarith, by simp; omega⟩
        · obtain rfl := Finset.mem_singleton.mp (support_monomial_subset h3)
          have hw2 : monomialWeight α β (Finsupp.single 2 1) = 1 := by simp [monomialWeight]
          exact ⟨by rw [monomialWeight_add, hw2]; linarith, by simp; omega⟩
      have hpush_eval : eval (paramTuple u v z) push = eval (paramTuple u v z) Pk := by
        dsimp only [push]; rw [map_sum]
        conv_rhs => rw [Pk.as_sum, map_sum, ← Finset.sum_attach]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hspec := Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hdecomp s.1 s.2)))
        have hdeg : s.1 0 + s.1 1 + s.1 2 = k := by
          rw [← weight_one_fin3]
          exact homogeneousComponent_isHomogeneous k P (mem_support_iff.mp s.2)
        have hPk_c : Pk.coeff s.1 = P.coeff s.1 := by
          rw [coeff_homogeneousComponent, degree_fin3]; simp [hdeg]
        rw [map_add, map_add, eval_monomial, eval_monomial, eval_monomial, eval_monomial,
          prod_paramTuple_pow, prod_paramTuple_pow, prod_paramTuple_pow, prod_paramTuple_pow,
          hPk_c]
        conv_rhs => rw [hspec]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
          add_zero, pow_succ]
        ring
      refine ⟨Fk - Fk.homogeneousComponent k, Gk - Gk.homogeneousComponent k - push,
        fun s hs ↦ hFk s (mem_support_iff.mpr fun h0 ↦
          mem_support_iff.mp hs (by simp [coeff_homogeneousComponent, h0])),
        fun s hs ↦ (mem_support_sub_or hs).elim
          (fun h1 ↦ hGk s (mem_support_iff.mpr fun h0 ↦
            mem_support_iff.mp h1 (by simp [coeff_homogeneousComponent, h0])))
          (fun h2 ↦ (hpush_supp s h2).1),
        fun s hs ↦ ⟨?_, ?_⟩, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
      · rw [coeff_sub, coeff_homogeneousComponent, degree_fin3]
        split_ifs with hsk
        · exact sub_self _
        · rw [sub_zero]; exact (hlt s (by omega)).1
      · have hp0 : push.coeff s = 0 := notMem_support_iff.mp fun h ↦ by
          have := (hpush_supp s h).2; omega
        rw [coeff_sub, hp0, sub_zero, coeff_sub, coeff_homogeneousComponent, degree_fin3]
        split_ifs with hsk
        · exact sub_self _
        · rw [sub_zero]; exact (hlt s (by omega)).2
      · rw [coeff_sub, coeff_homogeneousComponent, degree_fin3]
        split_ifs with hsk
        · omega
        · rw [sub_zero]; exact hge s (by omega)
      · by_cases hsk : s 0 + s 1 + s 2 = k
        · rw [← hge s (by omega)]; exact hFk_m s hsk
        · exact hFm s (by omega)
      · have hdiff : (Fk - Fk.homogeneousComponent k) - (Gk - Gk.homogeneousComponent k - push) =
            (P - Pk) + push := by
          have hPk_split : Pk = Fk.homogeneousComponent k - Gk.homogeneousComponent k :=
            map_sub (homogeneousComponent k) Fk Gk
          rw [hPk_split]; dsimp only [P]; ring
        rw [hdiff, map_add, map_sub, hpush_eval, sub_add_cancel, hev]
  ext s
  change residue S (F.coeff s) = 0
  rw [residue_eq_zero_iff]
  obtain ⟨_, _, _, _, _, _, hFm, _⟩ := hstep (s 0 + s 1 + s 2 + 1)
  exact hFm s (Nat.lt_succ_self _)

/-- Recursive Taylor remainders `R_d ∈ 𝔪^d` of `f : S` with respect to `(u, v, z)`. -/
noncomputable def taylorRemainder (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) :
    (d : ℕ) → {r : S // r ∈ maximalIdeal S ^ d}
  | 0 => ⟨f, Ideal.mem_pow_zero _ f⟩
  | d + 1 =>
    let rd := taylorRemainder hdim hspan f d
    let F := initialForm hdim hspan d rd.2
    ⟨rd.1 - eval (paramTuple u v z) (liftForm F),
      sub_eval_lift_mem_pow_succ hdim hspan rd.2
        (fun s hs ↦ initialForm_isHomogeneous hdim hspan d rd.2 <| by
          rw [coeff_liftForm] at hs
          exact fun h0 ↦ hs (by rw [h0, residueSection_zero]))
        (map_residue_liftForm F)⟩

/-- The `s`-Taylor coefficient of `f : S` in `ResidueField S` with respect to `(u, v, z)`. -/
noncomputable def taylorCoeff (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (s : Fin 3 →₀ ℕ) :
    ResidueField S :=
  (initialForm hdim hspan (s 0 + s 1 + s 2)
    (taylorRemainder hdim hspan f (s 0 + s 1 + s 2)).2).coeff s

/-- The degree-`< N` Taylor partial sum of `f` in `MvPolynomial (Fin 3) S`. -/
noncomputable def taylorPoly (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (N : ℕ) :
    MvPolynomial (Fin 3) S :=
  ∑ d ∈ Finset.range N,
    liftForm (initialForm hdim hspan d (taylorRemainder hdim hspan f d).2)

theorem sub_eval_taylorPoly_eq_remainder (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (N : ℕ) :
    f - eval (paramTuple u v z) (taylorPoly hdim hspan f N) =
      (taylorRemainder hdim hspan f N).1 := by
  induction N with
  | zero => simp [taylorPoly, taylorRemainder]
  | succ N ih =>
    have hstep : taylorPoly hdim hspan f (N + 1) = taylorPoly hdim hspan f N +
        liftForm (initialForm hdim hspan N (taylorRemainder hdim hspan f N).2) :=
      Finset.sum_range_succ _ N
    rw [hstep, map_add, sub_add_eq_sub_sub, ih]; rfl

theorem coeff_taylorPoly (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (N : ℕ) (s : Fin 3 →₀ ℕ) :
    (taylorPoly hdim hspan f N).coeff s =
      if s 0 + s 1 + s 2 < N then residueSection S (taylorCoeff hdim hspan f s) else 0 := by
  dsimp only [taylorPoly]; rw [coeff_sum]
  have hdeg_zero (d : ℕ) (hne : d ≠ s 0 + s 1 + s 2) :
      (liftForm (initialForm hdim hspan d (taylorRemainder hdim hspan f d).2)).coeff s = 0 := by
    rw [coeff_liftForm]
    have h0 : (initialForm hdim hspan d (taylorRemainder hdim hspan f d).2).coeff s = 0 := by
      by_contra hc
      have hdeg := initialForm_isHomogeneous hdim hspan d (taylorRemainder hdim hspan f d).2 hc
      rw [weight_one_fin3] at hdeg; exact hne hdeg.symm
    rw [h0, residueSection_zero]
  split_ifs with hlt
  · rw [Finset.sum_eq_single (s 0 + s 1 + s 2) (fun d _ hne ↦ hdeg_zero d hne)
      (fun h ↦ absurd (Finset.mem_range.mpr hlt) h), coeff_liftForm]; rfl
  · exact Finset.sum_eq_zero fun d hd ↦ hdeg_zero d (by have := Finset.mem_range.mp hd; omega)

private lemma exists_deg_bound_of_weight {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (r : ℚ) :
    ∃ B : ℕ, ∀ t : Fin 3 →₀ ℕ, monomialWeight α β t ≤ r → t 0 + t 1 + t 2 < B := by
  let c : ℚ := min (min α β) 1
  have hc : 0 < c := lt_min (lt_min hα hβ) one_pos
  have hcα : c ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have hcβ : c ≤ β := (min_le_left _ _).trans (min_le_right _ _)
  have hc1 : c ≤ 1 := min_le_right _ _
  obtain ⟨B, hB⟩ := exists_nat_gt (r / c)
  refine ⟨B, fun t ht ↦ ?_⟩
  have hrc : r < (B : ℚ) * c := (div_lt_iff₀ hc).mp hB
  have hmul : ((t 0 + t 1 + t 2 : ℕ) : ℚ) * c ≤ monomialWeight α β t := by
    simp only [monomialWeight, Nat.cast_add]
    nlinarith [Nat.cast_nonneg (α := ℚ) (t 0), Nat.cast_nonneg (α := ℚ) (t 1),
      Nat.cast_nonneg (α := ℚ) (t 2)]
  exact_mod_cast (show ((t 0 + t 1 + t 2 : ℕ) : ℚ) < (B : ℚ) by nlinarith)

/-- Core weighted Taylor decomposition: if every nonzero Taylor coefficient of `f` has weight `≥ r`,
then `f` equals the evaluation of its weight-`r` Taylor slice modulo `weightedIdealGT`. -/
private lemma taylor_weighted_decomp (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (r : ℚ) (f : S)
    (hge : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → r ≤ monomialWeight α β s) :
    ∃ Peq : MvPolynomial (Fin 3) S,
      IsWeightedHomogeneous3 α β r Peq ∧
      (∀ s, Peq.coeff s =
        if monomialWeight α β s = r then residueSection S (taylorCoeff hdim hspan f s) else 0) ∧
      f - eval (paramTuple u v z) Peq ∈ weightedIdealGT u v z α β r := by
  classical
  obtain ⟨B, hbound⟩ := exists_deg_bound_of_weight hα hβ r
  obtain ⟨N, hN⟩ := span_pow_le_weightedIdealGT u v z hα hβ r
  let M := max B N; let P := taylorPoly hdim hspan f M
  let Peq := ∑ t ∈ P.support.filter (fun t ↦ monomialWeight α β t = r), monomial t (P.coeff t)
  let Pgt := ∑ t ∈ P.support.filter (fun t ↦ r < monomialWeight α β t), monomial t (P.coeff t)
  have hP_ge : ∀ t ∈ P.support, r ≤ monomialWeight α β t := fun t ht ↦ by
    have ht' := mem_support_iff.mp ht; rw [coeff_taylorPoly] at ht'
    split_ifs at ht' with hltM
    · exact hge t (fun h0 ↦ ht' (by rw [h0, residueSection_zero]))
    · exact absurd rfl ht'
  have hPeq_coeff : ∀ s, Peq.coeff s =
      if monomialWeight α β s = r then residueSection S (taylorCoeff hdim hspan f s) else 0 := by
    intro s; dsimp only [Peq]; rw [coeff_sum]
    split_ifs with hw
    · have hsM : s 0 + s 1 + s 2 < M := (hbound s hw.le).trans_le (le_max_left B N)
      by_cases hs : s ∈ P.support.filter (fun t ↦ monomialWeight α β t = r)
      · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [coeff_monomial, hts])
          (fun h ↦ absurd hs h), coeff_monomial]; simp [P, coeff_taylorPoly, hsM]
      · rw [Finset.sum_eq_zero fun t ht ↦ by
          simp [coeff_monomial, show t ≠ s from fun h ↦ hs (h ▸ ht)]]
        by_contra hne
        exact hs (Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by
          rw [coeff_taylorPoly]; simp [hsM, Ne.symm hne]), hw⟩)
    · exact Finset.sum_eq_zero fun t ht ↦ by
        simp [coeff_monomial, show t ≠ s from fun h ↦ hw (h ▸ (Finset.mem_filter.mp ht).2)]
  have hP_split : P = Peq + Pgt := by
    conv_lhs => rw [P.as_sum]
    rw [← Finset.sum_filter_add_sum_filter_not P.support (fun t ↦ monomialWeight α β t = r)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext t
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro ht; exact ⟨fun hne ↦ lt_of_le_of_ne (hP_ge t ht) (Ne.symm hne), ne_of_gt⟩
  have hPgt_mem : eval (paramTuple u v z) Pgt ∈ weightedIdealGT u v z α β r := by
    dsimp only [Pgt]; rw [map_sum]; refine Ideal.sum_mem _ fun t ht ↦ ?_
    rw [eval_monomial, prod_paramTuple_pow]
    exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z (Finset.mem_filter.mp ht).2)
  have hrem : f - eval (paramTuple u v z) P ∈ weightedIdealGT u v z α β r := by
    rw [sub_eval_taylorPoly_eq_remainder]
    exact (hspan ▸ hN)
      (Ideal.pow_le_pow_right (le_max_right B N) (taylorRemainder hdim hspan f M).2)
  refine ⟨Peq, fun s hs ↦ ?_, hPeq_coeff, ?_⟩
  · rw [mem_support_iff, hPeq_coeff] at hs; split_ifs at hs with hw
    · exact hw
    · exact absurd rfl hs
  · rw [show f - eval (paramTuple u v z) Peq =
      (f - eval (paramTuple u v z) P) + eval (paramTuple u v z) Pgt by
        rw [hP_split, map_add]; ring]
    exact add_mem hrem hPgt_mem

/-- **Weighted membership criterion via Taylor coefficients**: `f ∈ weightedIdeal u v z α β r`
if and only if every nonzero Taylor coefficient of `f` has `(α, β, 1)`-weight `≥ r`. -/
theorem mem_weightedIdeal_iff_taylorCoeff (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (r : ℚ) (f : S) :
    f ∈ weightedIdeal u v z α β r ↔
      ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → r ≤ monomialWeight α β s := by
  classical
  constructor
  · intro hf s hs
    by_contra hlt; push Not at hlt
    obtain ⟨B, hbound⟩ := exists_deg_bound_of_weight hα hβ r
    let badFin := (taylorPoly hdim hspan f B).support.filter fun t ↦ monomialWeight α β t < r
    have hs_mem : s ∈ badFin := Finset.mem_filter.mpr
      ⟨mem_support_iff.mpr (by
        rw [coeff_taylorPoly]; simp only [hbound s hlt.le, ↓reduceIte]
        exact fun h0 ↦ hs (by simpa using congrArg (residue S) h0)), hlt⟩
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := badFin.exists_min_image (monomialWeight α β) ⟨s, hs_mem⟩
    let r₀ := monomialWeight α β s₀
    have hr₀_lt : r₀ < r := (Finset.mem_filter.mp hs₀_mem).2
    have hcoeff_s₀ : taylorCoeff hdim hspan f s₀ ≠ 0 := fun h0 ↦ by
      have hsup := mem_support_iff.mp (Finset.mem_filter.mp hs₀_mem).1
      rw [coeff_taylorPoly] at hsup; simp [hbound s₀ hr₀_lt.le, h0] at hsup
    have hge₀ : ∀ t, taylorCoeff hdim hspan f t ≠ 0 → r₀ ≤ monomialWeight α β t := fun t ht ↦ by
      by_cases htr : monomialWeight α β t < r
      · exact hs₀_min t (Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by
          rw [coeff_taylorPoly]; simp only [hbound t htr.le, ↓reduceIte]
          exact fun h0 ↦ ht (by simpa using congrArg (residue S) h0)), htr⟩)
      · linarith
    obtain ⟨Peq, hPeq_hom, hPeq_c, hsub⟩ :=
      taylor_weighted_decomp hdim hspan hα hβ r₀ f hge₀
    have hPeq_gt : eval (paramTuple u v z) Peq ∈ weightedIdealGT u v z α β r₀ := by
      simpa using sub_mem (weightedIdeal_le_weightedIdealGT_of_lt u v z α β hr₀_lt hf) hsub
    have h0 := map_residue_eq_zero_of_eval_mem_weightedIdealGT hdim hspan hα hβ hPeq_hom hPeq_gt
    have hc0 : residue S (Peq.coeff s₀) = 0 := by
      simpa [coeff_map] using congrArg (fun q ↦ q.coeff s₀) h0
    rw [hPeq_c] at hc0
    have hc1 : taylorCoeff hdim hspan f s₀ = 0 := by
      simpa only [r₀, ↓reduceIte, residue_residueSection] using hc0
    exact hcoeff_s₀ hc1
  · intro hall
    obtain ⟨Peq, hPeq_hom, _, hsub⟩ := taylor_weighted_decomp hdim hspan hα hβ r f hall
    have hPeq_mem : eval (paramTuple u v z) Peq ∈ weightedIdeal u v z α β r := by
      rw [Peq.as_sum, map_sum]; refine Ideal.sum_mem _ fun s hs ↦ ?_
      rw [eval_monomial, prod_paramTuple_pow]
      exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdeal u v z (hPeq_hom s hs).ge)
    simpa using add_mem (weightedIdealGT_le_weightedIdeal u v z α β r hsub) hPeq_mem

/-- Strict weighted membership criterion via Taylor coefficients. -/
theorem mem_weightedIdealGT_iff_taylorCoeff (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (r : ℚ) (f : S) :
    f ∈ weightedIdealGT u v z α β r ↔
      ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan f s ≠ 0 → r < monomialWeight α β s := by
  constructor
  · intro hf
    have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ r f).mp
      (weightedIdealGT_le_weightedIdeal u v z α β r hf)
    obtain ⟨Peq, hPeq_hom, hPeq_c, hsub⟩ := taylor_weighted_decomp hdim hspan hα hβ r f hge
    have h0 := map_residue_eq_zero_of_eval_mem_weightedIdealGT hdim hspan hα hβ hPeq_hom
      (by simpa using sub_mem hf hsub)
    intro s hs
    refine lt_of_le_of_ne (hge s hs) fun heq ↦ hs ?_
    have hc0 : residue S (Peq.coeff s) = 0 := by
      simpa [coeff_map] using congrArg (fun q ↦ q.coeff s) h0
    rw [hPeq_c] at hc0; simpa [heq.symm] using hc0
  · intro hall
    obtain ⟨Peq, _, hPeq_c, hsub⟩ := taylor_weighted_decomp hdim hspan hα hβ r f
      (fun s hs ↦ (hall s hs).le)
    have hPeq0 : Peq = 0 := by
      ext s; change Peq.coeff s = 0; rw [hPeq_c]; split_ifs with hw
      · have h0 : taylorCoeff hdim hspan f s = 0 := by
          by_contra hne; exact (ne_of_lt (hall s hne)) hw.symm
        rw [h0, residueSection_zero]
      · rfl
    simpa [hPeq0] using hsub

/-- The `(α, β, 1)`-weighted initial form of `f ∈ weightedIdeal u v z α β r` in `k[X₀, X₁, X₂]`. -/
noncomputable def weightedInitialForm (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (r : ℚ) {f : S} (_hf : f ∈ weightedIdeal u v z α β r) :
    MvPolynomial (Fin 3) (ResidueField S) :=
  let _ := Classical.decEq (Fin 3 →₀ ℕ)
  let B := Classical.choose (exists_deg_bound_of_weight hα hβ r)
  let P := taylorPoly hdim hspan f B
  ∑ s ∈ P.support.filter (fun s ↦ monomialWeight α β s = r),
    monomial s (taylorCoeff hdim hspan f s)

theorem coeff_weightedInitialForm (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (r : ℚ) {f : S} (hf : f ∈ weightedIdeal u v z α β r) (s : Fin 3 →₀ ℕ) :
    (weightedInitialForm hdim hspan hα hβ r hf).coeff s =
      if monomialWeight α β s = r then taylorCoeff hdim hspan f s else 0 := by
  classical
  dsimp only [weightedInitialForm]; rw [coeff_sum]
  set B := Classical.choose (exists_deg_bound_of_weight hα hβ r)
  have hbound := Classical.choose_spec (exists_deg_bound_of_weight hα hβ r)
  set P := taylorPoly hdim hspan f B
  split_ifs with hw
  · by_cases hs : s ∈ P.support.filter (fun t ↦ monomialWeight α β t = r)
    · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [coeff_monomial, hts])
        (fun h ↦ absurd hs h), coeff_monomial]; simp
    · rw [Finset.sum_eq_zero fun t ht ↦ by
        simp [coeff_monomial, show t ≠ s from fun h ↦ hs (h ▸ ht)]]
      by_contra hne
      apply hs
      refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr ?_, hw⟩
      dsimp only [P]; rw [coeff_taylorPoly]
      have hsB : s 0 + s 1 + s 2 < B := hbound s hw.le
      simp only [hsB, ↓reduceIte]
      intro h0
      have h1 := congrArg (residue S) h0
      rw [residue_residueSection, map_zero] at h1
      exact hne h1.symm
  · exact Finset.sum_eq_zero fun t ht ↦ by
      simp [coeff_monomial, show t ≠ s from fun h ↦ hw (h ▸ (Finset.mem_filter.mp ht).2)]

theorem weightedInitialForm_isWeightedHomogeneous (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (r : ℚ) {f : S} (hf : f ∈ weightedIdeal u v z α β r) :
    IsWeightedHomogeneous3 α β r (weightedInitialForm hdim hspan hα hβ r hf) := fun s hs ↦ by
  rw [mem_support_iff, coeff_weightedInitialForm] at hs
  split_ifs at hs with hw
  · exact hw
  · exact absurd rfl hs

@[simp]
theorem weightedInitialForm_eq_zero_iff (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (r : ℚ) {f : S} (hf : f ∈ weightedIdeal u v z α β r) :
    weightedInitialForm hdim hspan hα hβ r hf = 0 ↔ f ∈ weightedIdealGT u v z α β r := by
  rw [mem_weightedIdealGT_iff_taylorCoeff hdim hspan hα hβ r f, MvPolynomial.ext_iff]
  have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ r f).mp hf
  constructor
  · intro h0 s hs
    refine lt_of_le_of_ne (hge s hs) fun heq ↦ hs ?_
    have hc : (weightedInitialForm hdim hspan hα hβ r hf).coeff s = 0 := h0 s
    rw [coeff_weightedInitialForm] at hc
    simpa [heq.symm] using hc
  · intro hgt s
    change (weightedInitialForm hdim hspan hα hβ r hf).coeff s = 0
    rw [coeff_weightedInitialForm]
    split_ifs with hw
    · by_contra hne; exact (ne_of_lt (hgt s hne)) hw.symm
    · rfl

theorem weightedInitialForm_eq_of_sub_mem (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (r : ℚ) {f : S} (hf : f ∈ weightedIdeal u v z α β r)
    {F : MvPolynomial (Fin 3) S} (hF : IsWeightedHomogeneous3 α β r F)
    (hsub : f - eval (paramTuple u v z) F ∈ weightedIdealGT u v z α β r) :
    weightedInitialForm hdim hspan hα hβ r hf = MvPolynomial.map (residue S) F := by
  obtain ⟨Peq, hPeq_hom, hPeq_c, hrem⟩ := taylor_weighted_decomp hdim hspan hα hβ r f
    ((mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ r f).mp hf)
  have hdiff_mem : eval (paramTuple u v z) (Peq - F) ∈ weightedIdealGT u v z α β r := by
    rw [map_sub, show eval (paramTuple u v z) Peq - eval (paramTuple u v z) F =
      (f - eval (paramTuple u v z) F) - (f - eval (paramTuple u v z) Peq) by ring]
    exact sub_mem hsub hrem
  have h0 := map_residue_eq_zero_of_eval_mem_weightedIdealGT hdim hspan hα hβ
    (fun s hs ↦ (mem_support_sub_or hs).elim (hPeq_hom s) (hF s)) hdiff_mem
  have hmap_Peq : MvPolynomial.map (residue S) Peq =
      weightedInitialForm hdim hspan hα hβ r hf := by
    ext s; rw [coeff_map, hPeq_c, coeff_weightedInitialForm]
    split_ifs <;> simp
  rw [← hmap_Peq]; exact sub_eq_zero.mp (by rwa [← map_sub])

theorem sub_eval_lift_weightedInitialForm_mem (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (r : ℚ) {f : S} (hf : f ∈ weightedIdeal u v z α β r) :
    f - eval (paramTuple u v z) (liftForm (weightedInitialForm hdim hspan hα hβ r hf)) ∈
      weightedIdealGT u v z α β r := by
  obtain ⟨Peq, _, hPeq_c, hrem⟩ := taylor_weighted_decomp hdim hspan hα hβ r f
    ((mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ r f).mp hf)
  have heq : liftForm (weightedInitialForm hdim hspan hα hβ r hf) = Peq := by
    ext s; rw [coeff_liftForm, coeff_weightedInitialForm, hPeq_c]; split_ifs <;> simp
  rwa [heq]

theorem weightedInitialForm_add (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    (r : ℚ) {f g : S} (hf : f ∈ weightedIdeal u v z α β r) (hg : g ∈ weightedIdeal u v z α β r) :
    weightedInitialForm hdim hspan hα hβ r (add_mem hf hg) =
      weightedInitialForm hdim hspan hα hβ r hf + weightedInitialForm hdim hspan hα hβ r hg := by
  let Lf := liftForm (weightedInitialForm hdim hspan hα hβ r hf)
  let Lg := liftForm (weightedInitialForm hdim hspan hα hβ r hg)
  have hL_hom {h : S} (hh : h ∈ weightedIdeal u v z α β r) :
      IsWeightedHomogeneous3 α β r (liftForm (weightedInitialForm hdim hspan hα hβ r hh)) :=
    fun s hs ↦ weightedInitialForm_isWeightedHomogeneous hdim hspan hα hβ r hh s <| by
      rw [mem_support_iff, coeff_liftForm] at hs
      exact mem_support_iff.mpr fun h0 ↦ hs (by rw [h0, residueSection_zero])
  rw [weightedInitialForm_eq_of_sub_mem hdim hspan hα hβ r (add_mem hf hg) (F := Lf + Lg)
    (fun s hs ↦ (mem_support_add_or hs).elim (hL_hom hf s) (hL_hom hg s))
    (by
      rw [map_add, show f + g - (eval (paramTuple u v z) Lf + eval (paramTuple u v z) Lg) =
        (f - eval (paramTuple u v z) Lf) + (g - eval (paramTuple u v z) Lg) by ring]
      exact add_mem (sub_eval_lift_weightedInitialForm_mem hdim hspan hα hβ r hf)
        (sub_eval_lift_weightedInitialForm_mem hdim hspan hα hβ r hg)),
    map_add, map_residue_liftForm, map_residue_liftForm]

theorem weightedInitialForm_mul (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {α β : ℚ} (hα : 0 < α) (hβ : 0 < β)
    {r₁ r₂ : ℚ} {f g : S} (hf : f ∈ weightedIdeal u v z α β r₁)
    (hg : g ∈ weightedIdeal u v z α β r₂) :
    weightedInitialForm hdim hspan hα hβ (r₁ + r₂)
        (weightedIdeal_mul_le u v z α β r₁ r₂ (Ideal.mul_mem_mul hf hg)) =
      weightedInitialForm hdim hspan hα hβ r₁ hf *
        weightedInitialForm hdim hspan hα hβ r₂ hg := by
  classical
  let Lf := liftForm (weightedInitialForm hdim hspan hα hβ r₁ hf)
  let Lg := liftForm (weightedInitialForm hdim hspan hα hβ r₂ hg)
  have hL_hom {r : ℚ} {h : S} (hh : h ∈ weightedIdeal u v z α β r) :
      IsWeightedHomogeneous3 α β r (liftForm (weightedInitialForm hdim hspan hα hβ r hh)) :=
    fun s hs ↦ weightedInitialForm_isWeightedHomogeneous hdim hspan hα hβ r hh s <| by
      rw [mem_support_iff, coeff_liftForm] at hs
      exact mem_support_iff.mpr fun h0 ↦ hs (by rw [h0, residueSection_zero])
  have hLf_mem : eval (paramTuple u v z) Lf ∈ weightedIdeal u v z α β r₁ := by
    simpa using sub_mem hf (weightedIdealGT_le_weightedIdeal u v z α β r₁
      (sub_eval_lift_weightedInitialForm_mem hdim hspan hα hβ r₁ hf))
  have ht1 : (f - eval (paramTuple u v z) Lf) * g ∈ weightedIdealGT u v z α β (r₁ + r₂) := by
    rw [mul_comm, add_comm]
    exact weightedIdeal_mul_weightedIdealGT_le u v z α β r₂ r₁
      (Ideal.mul_mem_mul hg (sub_eval_lift_weightedInitialForm_mem hdim hspan hα hβ r₁ hf))
  have ht2 : eval (paramTuple u v z) Lf * (g - eval (paramTuple u v z) Lg) ∈
      weightedIdealGT u v z α β (r₁ + r₂) :=
    weightedIdeal_mul_weightedIdealGT_le u v z α β r₁ r₂
      (Ideal.mul_mem_mul hLf_mem (sub_eval_lift_weightedInitialForm_mem hdim hspan hα hβ r₂ hg))
  rw [weightedInitialForm_eq_of_sub_mem hdim hspan hα hβ (r₁ + r₂) _ (F := Lf * Lg)
    (fun s hs ↦ by
      obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul Lf Lg hs)
      rw [monomialWeight_add, hL_hom hf t₁ ht₁, hL_hom hg t₂ ht₂])
    (by
      rw [map_mul, show f * g - eval (paramTuple u v z) Lf * eval (paramTuple u v z) Lg =
        (f - eval (paramTuple u v z) Lf) * g +
          eval (paramTuple u v z) Lf * (g - eval (paramTuple u v z) Lg) by ring]
      exact add_mem ht1 ht2),
    map_mul, map_residue_liftForm, map_residue_liftForm]

end WeightedInitialFormAndTaylor

end

end AlgebraicGeometry
