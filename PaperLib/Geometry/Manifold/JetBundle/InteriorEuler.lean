module

public import PaperLib.Geometry.Manifold.JetBundle.VariationalBicomplex

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Interior Euler Operator and the Euler–Lagrange Complex on Infinite Jet Spaces

Textbook construction of the interior Euler operator $I$, functional vertical forms $\mathcal{F}^s$,
the variational differential $\delta = I \circ d_V$, and the Euler–Lagrange complex on the infinite
jet space $J^\infty(\mathbb{R}^m, \mathbb{R}^q)$:

1. **Interior Euler operator on `ContactAlgebra`**: `Manifold.interiorEulerAlg`, support invariance
   `Manifold.interiorEulerAlg_eq_sum_of_support`, basis evaluation
   `Manifold.interiorEulerAlg_smul_basis`, preservation of vertical exterior degree
   `Manifold.interiorEulerAlg_mem_exteriorPower`, annihilation of horizontal total derivatives
   `Manifold.interiorEulerAlg_formTotalDeriv`, and integration-by-parts decomposition
   `Manifold.exists_totalDeriv_sub_interiorEulerAlg`.
2. **Interior Euler operator on `TopVertForm` and functional forms**: `Manifold.interiorEuler`,
   `Manifold.formTotalDerivTop`, horizontal divergence `Manifold.horizDiv`, idempotence
   `Manifold.interiorEuler_idem`, exactness `Manifold.ker_interiorEuler_eq_range_horizDiv`,
   functional forms `Manifold.functionalForms`, and the direct-sum decomposition of vertical
   forms for $s \ge 1$.
3. **Vertical and variational differentials and the Euler–Lagrange complex**:
   `Manifold.vertDerivTop`, nilpotency $d_V^2 = 0$, horizontal-vertical commutativity, the
   variational differential `Manifold.variationalDeriv`, the Euler–Lagrange complex identity
   $\delta^2 = 0$ (`Manifold.variationalDeriv_comp_variationalDeriv`), vanishing on horizontal
   divergences, and identification of $\delta$ on $0$-forms (`Manifold.topVertFormZeroOfRing`) with
   the Euler–Lagrange operator `Manifold.higherEuler`.
-/

public section

namespace Manifold

/-! ### 1. Interior Euler operator on `ContactAlgebra` -/

section InteriorEulerAlgebra

private noncomputable def interiorEulerTerm {m q : ℕ} (ω : ContactAlgebra m q)
    (g : ContactGen m q) : ContactAlgebra m q :=
  contactForm g.fiber 0 *
    signedIteratedFormTotalDeriv g.jet (contactContract g.fiber g.jet ω)

private theorem interiorEulerTerm_eq_zero_of_not_mem_biUnion {m q : ℕ}
    (ω : ContactAlgebra m q) {g : ContactGen m q}
    (hg : g ∉ ((contactAlgBasis m q).repr ω).support.biUnion id) :
    interiorEulerTerm ω g = 0 := by
  have hnot : ∀ S ∈ ((contactAlgBasis m q).repr ω).support, g ∉ S := fun S hS hgS ↦
    hg (Finset.mem_biUnion.mpr ⟨S, hS, hgS⟩)
  rw [interiorEulerTerm, contactContract_eq_zero_of_not_mem_support g.fiber g.jet hnot,
    map_zero, mul_zero]

private theorem interiorEulerSum_congr {m q : ℕ} (ω : ContactAlgebra m q)
    (T : Finset (ContactGen m q))
    (hT : ∀ S ∈ ((contactAlgBasis m q).repr ω).support, S ⊆ T) :
    ∑ g ∈ ((contactAlgBasis m q).repr ω).support.biUnion id, interiorEulerTerm ω g =
      ∑ g ∈ T, interiorEulerTerm ω g := by
  refine Finset.sum_subset ?_ fun g _ hg ↦ interiorEulerTerm_eq_zero_of_not_mem_biUnion ω hg
  intro g hg
  rcases Finset.mem_biUnion.mp hg with ⟨S, hS, hgS⟩
  exact hT S hS hgS

private theorem interiorEulerTerm_add {m q : ℕ} (ω₁ ω₂ : ContactAlgebra m q)
    (g : ContactGen m q) :
    interiorEulerTerm (ω₁ + ω₂) g = interiorEulerTerm ω₁ g + interiorEulerTerm ω₂ g := by
  simp only [interiorEulerTerm, map_add, mul_add]

private theorem interiorEulerTerm_smul {m q : ℕ} (c : ℝ) (ω : ContactAlgebra m q)
    (g : ContactGen m q) :
    interiorEulerTerm (c • ω) g = c • interiorEulerTerm ω g := by
  rw [interiorEulerTerm, LinearMapClass.map_smul_of_tower, map_smul, mul_smul_comm]
  rfl

private theorem exists_peel_multiIndex {m n : ℕ} {I : MultiIndex m}
    (hI : MultiIndex.degree I = n + 1) :
    ∃ i : Fin m, I = (I - Pi.single i 1) + Pi.single i 1 ∧
      MultiIndex.degree (I - Pi.single i 1) = n := by
  have hne : I ≠ 0 := fun h ↦ by simp [h] at hI
  rcases (show ∃ i : Fin m, I i ≠ 0 by
    by_contra h; push Not at h; exact hne (funext h)) with ⟨i, hi⟩
  have hIeq : I = (I - Pi.single i 1) + Pi.single i 1 := by
    ext k
    by_cases hki : k = i
    · subst hki; simp; omega
    · simp [hki]
  have h1 := congrArg MultiIndex.degree hIeq
  rw [MultiIndex.degree_add, MultiIndex.degree_single] at h1
  exact ⟨i, hIeq, by omega⟩

private theorem signedIteratedFormTotalDeriv_add_single_eq_neg {m q : ℕ} (I : MultiIndex m)
    (j : Fin m) (ω : ContactAlgebra m q) :
    signedIteratedFormTotalDeriv (I + Pi.single j 1) ω =
      -(signedIteratedFormTotalDeriv I (formTotalDeriv j ω)) := by
  rw [signedIteratedFormTotalDeriv_add, signedIteratedFormTotalDeriv_single, map_neg]

private theorem signedIteratedFormTotalDeriv_smul_one {m q : ℕ} (I : MultiIndex m)
    (f : JetSmoothRing m q) :
    signedIteratedFormTotalDeriv I (f • (1 : ContactAlgebra m q)) =
      signedIteratedTotalDeriv I f • (1 : ContactAlgebra m q) := by
  have hdeg : ∀ (n : ℕ) (I : MultiIndex m), MultiIndex.degree I = n →
      signedIteratedFormTotalDeriv I (f • (1 : ContactAlgebra m q)) =
        signedIteratedTotalDeriv I f • (1 : ContactAlgebra m q) := by
    intro n
    induction n with
    | zero =>
      intro I hI
      rw [MultiIndex.degree_eq_zero_iff.mp hI, signedIteratedFormTotalDeriv_zero,
        signedIteratedTotalDeriv_zero]
    | succ n ih =>
      intro I hI
      rcases exists_peel_multiIndex hI with ⟨i, hIeq, hdeg'⟩
      rw [hIeq, signedIteratedFormTotalDeriv_add_single, ih _ hdeg', formTotalDeriv_smul_ring,
        formTotalDeriv_one, smul_zero, add_zero, ← neg_smul,
        signedIteratedTotalDeriv_add_single]
  exact hdeg (MultiIndex.degree I) I rfl

/-- Interior Euler operator $I_s : \Omega^{0,\bullet}(J^\infty) \to \Omega^{0,\bullet}(J^\infty)$
at vertical degree $s$, defined by
$$I_s(\omega) = \frac{1}{s} \sum_{\alpha, I} \theta^\alpha_0 \wedge (-D)_I (\iota_{\partial/\partial
u^\alpha_I} \omega)$$
with the convention $I_0 = 0$. -/
noncomputable def interiorEulerAlg {m q : ℕ} (s : ℕ) :
    ContactAlgebra m q →ₗ[ℝ] ContactAlgebra m q where
  toFun ω :=
    ((1 : ℝ) / (s : ℝ)) •
      ∑ g ∈ ((contactAlgBasis m q).repr ω).support.biUnion id,
        contactForm g.fiber 0 *
          signedIteratedFormTotalDeriv g.jet (contactContract g.fiber g.jet ω)
  map_add' ω₁ ω₂ := by
    let T : Finset (ContactGen m q) :=
      ((contactAlgBasis m q).repr ω₁).support.biUnion id ∪
        ((contactAlgBasis m q).repr ω₂).support.biUnion id
    have hT₁ : ∀ S ∈ ((contactAlgBasis m q).repr ω₁).support, S ⊆ T := fun S hS g hg ↦
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hS, hg⟩)
    have hT₂ : ∀ S ∈ ((contactAlgBasis m q).repr ω₂).support, S ⊆ T := fun S hS g hg ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hS, hg⟩)
    have hT₁₂ : ∀ S ∈ ((contactAlgBasis m q).repr (ω₁ + ω₂)).support, S ⊆ T := by
      intro S hS
      rw [map_add] at hS
      rcases Finset.mem_union.mp (Finsupp.support_add hS) with h₁ | h₂
      · exact hT₁ S h₁
      · exact hT₂ S h₂
    change ((1 : ℝ) / (s : ℝ)) •
        ∑ g ∈ ((contactAlgBasis m q).repr (ω₁ + ω₂)).support.biUnion id,
          interiorEulerTerm (ω₁ + ω₂) g =
      ((1 : ℝ) / (s : ℝ)) •
        ∑ g ∈ ((contactAlgBasis m q).repr ω₁).support.biUnion id, interiorEulerTerm ω₁ g +
      ((1 : ℝ) / (s : ℝ)) •
        ∑ g ∈ ((contactAlgBasis m q).repr ω₂).support.biUnion id, interiorEulerTerm ω₂ g
    rw [interiorEulerSum_congr (ω₁ + ω₂) T hT₁₂, interiorEulerSum_congr ω₁ T hT₁,
      interiorEulerSum_congr ω₂ T hT₂, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun g _ ↦ interiorEulerTerm_add ω₁ ω₂ g
  map_smul' c ω := by
    let T : Finset (ContactGen m q) := ((contactAlgBasis m q).repr ω).support.biUnion id
    have hT : ∀ S ∈ ((contactAlgBasis m q).repr ω).support, S ⊆ T := fun S hS g hg ↦
      Finset.mem_biUnion.mpr ⟨S, hS, hg⟩
    have hTc : ∀ S ∈ ((contactAlgBasis m q).repr (c • ω)).support, S ⊆ T := by
      intro S hS
      rw [LinearMapClass.map_smul_of_tower] at hS
      exact hT S (Finsupp.support_smul hS)
    change ((1 : ℝ) / (s : ℝ)) •
        ∑ g ∈ ((contactAlgBasis m q).repr (c • ω)).support.biUnion id,
          interiorEulerTerm (c • ω) g =
      c • (((1 : ℝ) / (s : ℝ)) •
        ∑ g ∈ ((contactAlgBasis m q).repr ω).support.biUnion id, interiorEulerTerm ω g)
    rw [interiorEulerSum_congr (c • ω) T hTc, interiorEulerSum_congr ω T hT, smul_comm c]
    congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ interiorEulerTerm_smul c ω g

/-- Evaluation of `interiorEulerAlg s ω` over any finite generator set `T` containing the basis
support of `ω`. -/
theorem interiorEulerAlg_eq_sum_of_support {m q : ℕ} (s : ℕ) (ω : ContactAlgebra m q)
    (T : Finset (ContactGen m q))
    (hT : ∀ S ∈ ((contactAlgBasis m q).repr ω).support, S ⊆ T) :
    interiorEulerAlg s ω =
      ((1 : ℝ) / (s : ℝ)) • ∑ g ∈ T, contactForm g.fiber 0 *
        signedIteratedFormTotalDeriv g.jet (contactContract g.fiber g.jet ω) :=
  congrArg (((1 : ℝ) / (s : ℝ)) • ·) (interiorEulerSum_congr ω T hT)

/-- Explicit action of `interiorEulerAlg s` on a basis term `f • contactAlgBasis m q S`. -/
theorem interiorEulerAlg_smul_basis {m q : ℕ} (s : ℕ) (f : JetSmoothRing m q)
    (S : Finset (ContactGen m q)) :
    interiorEulerAlg s (f • contactAlgBasis m q S) =
      ((1 : ℝ) / (s : ℝ)) • ∑ g ∈ S, contactForm g.fiber 0 *
        signedIteratedFormTotalDeriv g.jet
          (f • contactContract g.fiber g.jet (contactAlgBasis m q S)) := by
  have hsupp : ∀ U ∈ ((contactAlgBasis m q).repr (f • contactAlgBasis m q S)).support,
      U ⊆ S := by
    intro U hU
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at hU
    have hUeq : U = S := Finset.mem_singleton.mp (Finsupp.support_single_subset hU)
    rw [hUeq]
  rw [interiorEulerAlg_eq_sum_of_support s (f • contactAlgBasis m q S) S hsupp]
  refine congrArg (((1 : ℝ) / (s : ℝ)) • ·) (Finset.sum_congr rfl fun g _ ↦ ?_)
  rw [LinearMap.map_smul]

/-- `interiorEulerAlg 0` vanishes identically. -/
@[simp] theorem interiorEulerAlg_zero_degree {m q : ℕ} (ω : ContactAlgebra m q) :
    interiorEulerAlg (m := m) (q := q) 0 ω = 0 := by
  rw [interiorEulerAlg_eq_sum_of_support 0 ω (((contactAlgBasis m q).repr ω).support.biUnion id)
    fun S hS g hg ↦ Finset.mem_biUnion.mpr ⟨S, hS, hg⟩]
  simp

/-- Action of `interiorEulerAlg 1` on a rescaled basic contact $1$-form `f • contactForm α I`. -/
theorem interiorEulerAlg_smul_contactForm {m q : ℕ} (f : JetSmoothRing m q) (α : Fin q)
    (I : MultiIndex m) :
    interiorEulerAlg 1 (f • contactForm (m := m) (q := q) α I) =
      signedIteratedTotalDeriv I f • contactForm α 0 := by
  rw [← contactAlgBasis_singleton, interiorEulerAlg_smul_basis, contactAlgBasis_singleton]
  simp only [Nat.cast_one, div_one, one_smul, Finset.sum_singleton, contactContract_contactForm,
    and_self, ↓reduceIte, signedIteratedFormTotalDeriv_smul_one, mul_smul_comm, mul_one]

/-- `interiorEulerAlg s` preserves homogeneous vertical degree `s`. -/
theorem interiorEulerAlg_mem_exteriorPower {m q s : ℕ} {ω : ContactAlgebra m q}
    (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    interiorEulerAlg s ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) := by
  cases s with
  | zero =>
    rw [interiorEulerAlg_zero_degree]
    exact zero_mem _
  | succ s =>
    rw [interiorEulerAlg_eq_sum_of_support (s + 1) ω
      (((contactAlgBasis m q).repr ω).support.biUnion id)
      fun S hS g hg ↦ Finset.mem_biUnion.mpr ⟨S, hS, hg⟩]
    rw [← algebraMap_smul (JetSmoothRing m q) ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ ↦ ?_)
    rw [contactForm_def]
    exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _
      (signedIteratedFormTotalDeriv_mem_exteriorPower g.jet
        (contactContract_mem_exteriorPower g.fiber g.jet hω))

/-- `interiorEulerAlg s` annihilates every horizontal total derivative `formTotalDeriv j ω`. -/
theorem interiorEulerAlg_formTotalDeriv {m q : ℕ} (s : ℕ) (j : Fin m)
    (ω : ContactAlgebra m q) :
    interiorEulerAlg s (formTotalDeriv j ω) = 0 := by
  let T₁ : Finset (ContactGen m q) := ((contactAlgBasis m q).repr ω).support.biUnion id
  let T₂ : Finset (ContactGen m q) :=
    ((contactAlgBasis m q).repr (formTotalDeriv j ω)).support.biUnion id
  let U : Finset (ContactGen m q) := T₁ ∪ T₂
  let T : Finset (ContactGen m q) := U ∪ U.image (ContactGen.shift j)
  have hTsupp : ∀ S ∈ ((contactAlgBasis m q).repr (formTotalDeriv j ω)).support, S ⊆ T := by
    intro S hS g hg
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hS, hg⟩))
  have hvan : ∀ g : ContactGen m q, g ∉ U → contactContract g.fiber g.jet ω = 0 := by
    intro g hg
    refine contactContract_eq_zero_of_not_mem_support g.fiber g.jet fun S hS hgS ↦
      hg (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hS, hgS⟩))
  have hback : ∀ {g : ContactGen m q}, 0 < g.jet j →
      ContactGen.shift j ⟨g.fiber, g.jet - Pi.single j 1⟩ = g := by
    intro g hj
    ext k
    · rfl
    · simp only [ContactGen.shift_jet, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs with hkj
      · subst hkj; omega
      · simp
  rw [interiorEulerAlg_eq_sum_of_support s (formTotalDeriv j ω) T hTsupp]
  have hsplit : (∑ g ∈ T, contactForm g.fiber 0 *
        signedIteratedFormTotalDeriv g.jet (contactContract g.fiber g.jet (formTotalDeriv j ω))) =
      (∑ g ∈ T, contactForm g.fiber 0 *
        signedIteratedFormTotalDeriv g.jet (formTotalDeriv j (contactContract g.fiber g.jet ω))) +
      ∑ g ∈ T, contactForm g.fiber 0 * signedIteratedFormTotalDeriv g.jet
        (if 0 < g.jet j then contactContract g.fiber (g.jet - Pi.single j 1) ω else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [contactContract_formTotalDeriv, map_add, mul_add]
  have hsumA : (∑ g ∈ T, contactForm g.fiber 0 *
        signedIteratedFormTotalDeriv g.jet (formTotalDeriv j (contactContract g.fiber g.jet ω))) =
      ∑ g ∈ U, contactForm g.fiber 0 *
        signedIteratedFormTotalDeriv g.jet
          (formTotalDeriv j (contactContract g.fiber g.jet ω)) := by
    refine (Finset.sum_subset Finset.subset_union_left fun g _ hgU ↦ ?_).symm
    rw [hvan g hgU, map_zero, map_zero, mul_zero]
  have hsumB : (∑ g ∈ T, contactForm g.fiber 0 * signedIteratedFormTotalDeriv g.jet
        (if 0 < g.jet j then contactContract g.fiber (g.jet - Pi.single j 1) ω else 0)) =
      -(∑ g ∈ U, contactForm g.fiber 0 *
        signedIteratedFormTotalDeriv g.jet
          (formTotalDeriv j (contactContract g.fiber g.jet ω))) := by
    have hfilt : (∑ g ∈ T, contactForm g.fiber 0 * signedIteratedFormTotalDeriv g.jet
          (if 0 < g.jet j then contactContract g.fiber (g.jet - Pi.single j 1) ω else 0)) =
        ∑ g ∈ T.filter (fun g ↦ 0 < g.jet j), contactForm g.fiber 0 *
          signedIteratedFormTotalDeriv g.jet (contactContract g.fiber (g.jet - Pi.single j 1) ω)
        := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      split_ifs <;> simp
    have himg : (∑ g ∈ U.image (ContactGen.shift j), contactForm g.fiber 0 *
          signedIteratedFormTotalDeriv g.jet (contactContract g.fiber (g.jet - Pi.single j 1) ω))
        = ∑ g ∈ T.filter (fun g ↦ 0 < g.jet j), contactForm g.fiber 0 *
          signedIteratedFormTotalDeriv g.jet (contactContract g.fiber (g.jet - Pi.single j 1) ω)
        := by
      refine Finset.sum_subset (fun g hg ↦ ?_) fun g hg hnot ↦ ?_
      · rcases Finset.mem_image.mp hg with ⟨h, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hg, by simp⟩
      · have hmem : (⟨g.fiber, g.jet - Pi.single j 1⟩ : ContactGen m q) ∉ U := fun hm ↦
          hnot (Finset.mem_image.mpr ⟨_, hm, hback (Finset.mem_filter.mp hg).2⟩)
        rw [hvan ⟨g.fiber, g.jet - Pi.single j 1⟩ hmem, map_zero, mul_zero]
    rw [hfilt, ← himg, Finset.sum_image (fun g₁ _ g₂ _ h ↦ ContactGen.shift_injective j h),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hsj : (h.shift j).jet - Pi.single j 1 = h.jet := by
      ext k
      by_cases hkj : k = j <;> simp [hkj]
    rw [ContactGen.shift_fiber, hsj, ContactGen.shift_jet,
      signedIteratedFormTotalDeriv_add_single_eq_neg, mul_neg]
  rw [hsplit, hsumA, hsumB, add_neg_cancel, smul_zero]

private theorem exists_totalDeriv_sub_signedIterated {m q s : ℕ} (hs : 1 ≤ s)
    (α : Fin q) (I : MultiIndex m) {ξ : ContactAlgebra m q}
    (hξ : ξ ∈ ⋀[JetSmoothRing m q]^(s - 1) (ContactOneForm m q)) :
    ∃ η : Fin m → TopVertForm m q s,
      contactForm α I * ξ - contactForm α 0 * signedIteratedFormTotalDeriv I ξ =
        ∑ j : Fin m, formTotalDeriv j (η j : ContactAlgebra m q) := by
  have hmain : ∀ (n : ℕ) (I : MultiIndex m), MultiIndex.degree I = n →
      ∀ (ξ : ContactAlgebra m q), ξ ∈ ⋀[JetSmoothRing m q]^(s - 1) (ContactOneForm m q) →
        ∃ η : Fin m → TopVertForm m q s,
          contactForm α I * ξ - contactForm α 0 * signedIteratedFormTotalDeriv I ξ =
            ∑ j : Fin m, formTotalDeriv j (η j : ContactAlgebra m q) := by
    intro n
    induction n with
    | zero =>
      intro I hI ξ _
      rw [MultiIndex.degree_eq_zero_iff.mp hI, signedIteratedFormTotalDeriv_zero, sub_self]
      exact ⟨0, by simp⟩
    | succ n ih =>
      intro I hI ξ hξ
      rcases exists_peel_multiIndex hI with ⟨i, hIeq, hdeg'⟩
      let I' : MultiIndex m := I - Pi.single i 1
      have hξ' : formTotalDeriv i ξ ∈ ⋀[JetSmoothRing m q]^(s - 1) (ContactOneForm m q) :=
        formTotalDeriv_mem_exteriorPower i hξ
      rcases ih I' hdeg' (formTotalDeriv i ξ) hξ' with ⟨η', hη'⟩
      have hθmem : contactForm α I' * ξ ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) := by
        rw [← Nat.sub_add_cancel hs, contactForm_def]
        exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ hξ
      let θ₀ : TopVertForm m q s := ⟨contactForm α I' * ξ, hθmem⟩
      refine ⟨fun j ↦ (if j = i then θ₀ else 0) - η' j, ?_⟩
      have hsum : (∑ j : Fin m, formTotalDeriv j
            (((if j = i then θ₀ else 0) - η' j : TopVertForm m q s) : ContactAlgebra m q)) =
          formTotalDeriv i (contactForm α I' * ξ) -
            ∑ j : Fin m, formTotalDeriv j (η' j : ContactAlgebra m q) := by
        have hterm : ∀ j : Fin m, formTotalDeriv j
              (((if j = i then θ₀ else 0) - η' j : TopVertForm m q s) : ContactAlgebra m q) =
            (if j = i then formTotalDeriv i (contactForm α I' * ξ) else 0) -
              formTotalDeriv j (η' j : ContactAlgebra m q) := by
          intro j
          rw [Submodule.coe_sub, map_sub]
          by_cases hji : j = i
          · subst hji; simp [θ₀]
          · simp [hji]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      rw [hsum, ← hη', formTotalDeriv_mul, formTotalDeriv_contactForm]
      conv_lhs => rw [hIeq]
      rw [signedIteratedFormTotalDeriv_add_single_eq_neg, mul_neg, sub_neg_eq_add]
      change contactForm α (I' + Pi.single i 1) * ξ +
          contactForm α 0 * signedIteratedFormTotalDeriv I' (formTotalDeriv i ξ) =
        (contactForm α (I' + Pi.single i 1) * ξ + contactForm α I' * formTotalDeriv i ξ) -
          (contactForm α I' * formTotalDeriv i ξ -
            contactForm α 0 * signedIteratedFormTotalDeriv I' (formTotalDeriv i ξ))
      abel
  exact hmain (MultiIndex.degree I) I rfl ξ hξ

/-- Integration-by-parts decomposition on `ContactAlgebra`: every vertical $s$-form ($s \ge 1$)
differs from `interiorEulerAlg s ω` by a horizontal total divergence. -/
theorem exists_totalDeriv_sub_interiorEulerAlg {m q s : ℕ} (hs : 1 ≤ s)
    {ω : ContactAlgebra m q} (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    ∃ η : Fin m → TopVertForm m q s,
      ω = interiorEulerAlg s ω + ∑ j : Fin m, formTotalDeriv j (η j : ContactAlgebra m q) := by
  let T : Finset (ContactGen m q) := ((contactAlgBasis m q).repr ω).support.biUnion id
  have hT : ∀ S ∈ ((contactAlgBasis m q).repr ω).support, S ⊆ T := fun S hS g hg ↦
    Finset.mem_biUnion.mpr ⟨S, hS, hg⟩
  have hω' : ω ∈ ⋀[JetSmoothRing m q]^((s - 1) + 1) (ContactOneForm m q) := by
    rwa [Nat.sub_add_cancel hs]
  have hpt : ∀ g : ContactGen m q, ∃ ηg : Fin m → TopVertForm m q s,
      contactForm g.fiber g.jet * contactContract g.fiber g.jet ω -
          contactForm g.fiber 0 *
            signedIteratedFormTotalDeriv g.jet (contactContract g.fiber g.jet ω) =
        ∑ j : Fin m, formTotalDeriv j (ηg j : ContactAlgebra m q) := fun g ↦
    exists_totalDeriv_sub_signedIterated hs g.fiber g.jet
      (contactContract_mem_exteriorPower g.fiber g.jet hω')
  choose ηg hηg using hpt
  let c : ℝ := (1 : ℝ) / (s : ℝ)
  refine ⟨fun j ↦ c • ∑ g ∈ T, ηg g j, ?_⟩
  have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (∑ g ∈ T, (contactForm g.fiber g.jet * contactContract g.fiber g.jet ω -
        contactForm g.fiber 0 *
          signedIteratedFormTotalDeriv g.jet (contactContract g.fiber g.jet ω))) =
      ∑ g ∈ T, ∑ j : Fin m, formTotalDeriv j (ηg g j : ContactAlgebra m q) :=
    Finset.sum_congr rfl fun g _ ↦ hηg g
  rw [Finset.sum_sub_distrib, sum_contactForm_mul_contactContract hω T hT] at hsum
  have hscaled := congrArg (c • ·) hsum
  rw [smul_sub, smul_smul, show c * (s : ℝ) = 1 from one_div_mul_cancel hsne, one_smul,
    ← interiorEulerAlg_eq_sum_of_support s ω T hT, Finset.sum_comm, Finset.smul_sum] at hscaled
  have hrhs : (∑ j : Fin m, c • ∑ g ∈ T, formTotalDeriv j (ηg g j : ContactAlgebra m q)) =
      ∑ j : Fin m, formTotalDeriv j (((c • ∑ g ∈ T, ηg g j : TopVertForm m q s) :
        ContactAlgebra m q)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, Submodule.coe_sum, map_smul, map_sum]
  rw [hrhs] at hscaled
  exact (eq_add_of_sub_eq hscaled).trans (add_comm _ _)

end InteriorEulerAlgebra

/-! ### 2. Interior Euler operator on `TopVertForm` and functional forms -/

section TopVertForms

/-- Interior Euler projection $I_s : \Omega^{0,s}(J^\infty) \to \Omega^{0,s}(J^\infty)$ on
homogeneous vertical $s$-forms. -/
noncomputable def interiorEuler (m q s : ℕ) :
    TopVertForm m q s →ₗ[ℝ] TopVertForm m q s where
  toFun ω := ⟨interiorEulerAlg s (ω : ContactAlgebra m q), interiorEulerAlg_mem_exteriorPower ω.2⟩
  map_add' ω₁ ω₂ := Subtype.ext (by simp)
  map_smul' c ω := Subtype.ext (by simp)

/-- Coercion of `interiorEuler m q s ω` to `ContactAlgebra m q`. -/
@[simp] theorem coe_interiorEuler {m q s : ℕ} (ω : TopVertForm m q s) :
    (interiorEuler m q s ω : ContactAlgebra m q) =
      interiorEulerAlg s (ω : ContactAlgebra m q) := by rfl

/-- `interiorEuler m q 0` vanishes identically. -/
@[simp] theorem interiorEuler_zero_degree {m q : ℕ} (ω : TopVertForm m q 0) :
    interiorEuler m q 0 ω = 0 :=
  Subtype.ext (by simp)

/-- Horizontal total derivative $D_j : \Omega^{0,s}(J^\infty) \to \Omega^{0,s}(J^\infty)$ on
homogeneous vertical $s$-forms. -/
noncomputable def formTotalDerivTop (m q s : ℕ) (j : Fin m) :
    TopVertForm m q s →ₗ[ℝ] TopVertForm m q s where
  toFun ω := ⟨formTotalDeriv j (ω : ContactAlgebra m q), formTotalDeriv_mem_exteriorPower j ω.2⟩
  map_add' ω₁ ω₂ := Subtype.ext (by simp)
  map_smul' c ω := Subtype.ext (by simp)

/-- Coercion of `formTotalDerivTop m q s j ω` to `ContactAlgebra m q`. -/
@[simp] theorem coe_formTotalDerivTop {m q s : ℕ} (j : Fin m) (ω : TopVertForm m q s) :
    (formTotalDerivTop m q s j ω : ContactAlgebra m q) =
      formTotalDeriv j (ω : ContactAlgebra m q) := by rfl

/-- Horizontal divergence operator $\eta \mapsto \sum_{j=1}^m D_j \eta^j$ on
$m$-tuples of homogeneous vertical $s$-forms. -/
noncomputable def horizDiv (m q s : ℕ) :
    (Fin m → TopVertForm m q s) →ₗ[ℝ] TopVertForm m q s where
  toFun η := ∑ j : Fin m, formTotalDerivTop m q s j (η j)
  map_add' η₁ η₂ := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c η := by simp [map_smul, Finset.smul_sum]

/-- Evaluation formula for `horizDiv`. -/
@[simp] theorem horizDiv_apply {m q s : ℕ} (η : Fin m → TopVertForm m q s) :
    horizDiv m q s η = ∑ j : Fin m, formTotalDerivTop m q s j (η j) := by rfl

/-- Coercion of `horizDiv m q s η` to `ContactAlgebra m q`. -/
theorem coe_horizDiv {m q s : ℕ} (η : Fin m → TopVertForm m q s) :
    (horizDiv m q s η : ContactAlgebra m q) =
      ∑ j : Fin m, formTotalDeriv j (η j : ContactAlgebra m q) := by
  simp

/-- The interior Euler operator annihilates every horizontal total derivative on `TopVertForm`. -/
@[simp] theorem interiorEuler_formTotalDerivTop {m q s : ℕ} (j : Fin m)
    (ω : TopVertForm m q s) :
    interiorEuler m q s (formTotalDerivTop m q s j ω) = 0 :=
  Subtype.ext (by simp [interiorEulerAlg_formTotalDeriv])

/-- The interior Euler operator annihilates every horizontal divergence. -/
theorem interiorEuler_comp_horizDiv {m q s : ℕ} (η : Fin m → TopVertForm m q s) :
    interiorEuler m q s (horizDiv m q s η) = 0 := by
  simp [horizDiv_apply, map_sum]

/-- Integration-by-parts decomposition on `TopVertForm`: for $1 \le s$, every vertical $s$-form
decomposes as `interiorEuler m q s ω + horizDiv m q s η`. -/
theorem exists_horizDiv_eq_sub_interiorEuler {m q s : ℕ} (hs : 1 ≤ s)
    (ω : TopVertForm m q s) :
    ∃ η : Fin m → TopVertForm m q s, ω = interiorEuler m q s ω + horizDiv m q s η := by
  rcases exists_totalDeriv_sub_interiorEulerAlg hs ω.2 with ⟨η, hη⟩
  exact ⟨η, Subtype.ext (by simpa [coe_horizDiv] using hη)⟩

/-- Idempotence of the interior Euler operator on `TopVertForm` for $1 \le s$. -/
theorem interiorEuler_idem {m q s : ℕ} (hs : 1 ≤ s) (ω : TopVertForm m q s) :
    interiorEuler m q s (interiorEuler m q s ω) = interiorEuler m q s ω := by
  rcases exists_horizDiv_eq_sub_interiorEuler hs ω with ⟨η, hη⟩
  have h := congrArg (interiorEuler m q s) hη
  rw [map_add, interiorEuler_comp_horizDiv, add_zero] at h
  exact h.symm

/-- For $1 \le s$, the kernel of `interiorEuler m q s` equals the range of `horizDiv m q s`. -/
theorem ker_interiorEuler_eq_range_horizDiv (m q s : ℕ) (hs : 1 ≤ s) :
    LinearMap.ker (interiorEuler m q s) = LinearMap.range (horizDiv m q s) := by
  ext ω
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun hω ↦ ?_, ?_⟩
  · rcases exists_horizDiv_eq_sub_interiorEuler hs ω with ⟨η, hη⟩
    rw [hω, zero_add] at hη
    exact ⟨η, hη.symm⟩
  · rintro ⟨η, rfl⟩
    exact interiorEuler_comp_horizDiv η

/-- Submodule $\mathcal{F}^s(J^\infty) = \mathrm{im}(I_s) \subseteq \Omega^{0,s}(J^\infty)$ of
functional vertical $s$-forms. -/
noncomputable def functionalForms (m q s : ℕ) : Submodule ℝ (TopVertForm m q s) :=
  LinearMap.range (interiorEuler m q s)

/-- Characterization of functional forms as fixed points of `interiorEuler m q s` for $1 \le s$. -/
theorem mem_functionalForms_iff {m q s : ℕ} (hs : 1 ≤ s) (ω : TopVertForm m q s) :
    ω ∈ functionalForms m q s ↔ interiorEuler m q s ω = ω := by
  refine ⟨?_, fun hω ↦ ⟨ω, hω⟩⟩
  rintro ⟨ξ, rfl⟩
  exact interiorEuler_idem hs ξ

/-- Direct-sum complementarity between functional $s$-forms and horizontal divergences for
$1 \le s$. -/
theorem isCompl_functionalForms_range_horizDiv (m q s : ℕ) (hs : 1 ≤ s) :
    IsCompl (functionalForms m q s) (LinearMap.range (horizDiv m q s)) := by
  rw [← ker_interiorEuler_eq_range_horizDiv m q s hs]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    ext ω
    simp only [Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_ker]
    refine ⟨fun ⟨hF, hK⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨zero_mem _, map_zero _⟩⟩
    rw [mem_functionalForms_iff hs ω] at hF
    exact hF.symm.trans hK
  · rw [codisjoint_iff]
    ext ω
    simp only [Submodule.mem_top, iff_true]
    rcases exists_horizDiv_eq_sub_interiorEuler hs ω with ⟨η, hη⟩
    rw [hη]
    exact Submodule.add_mem_sup ⟨ω, rfl⟩ (by simp)

end TopVertForms

/-! ### 3. Vertical & variational differentials and the Euler–Lagrange complex -/

section VariationalComplex

/-- Vertical exterior derivative $d_V : \Omega^{0,s}(J^\infty) \to \Omega^{0,s+1}(J^\infty)$ on
homogeneous vertical $s$-forms. -/
noncomputable def vertDerivTop (m q s : ℕ) :
    TopVertForm m q s →ₗ[ℝ] TopVertForm m q (s + 1) where
  toFun ω := ⟨vertDeriv (ω : ContactAlgebra m q), vertDeriv_mem_exteriorPower ω.2⟩
  map_add' ω₁ ω₂ := Subtype.ext (by simp)
  map_smul' c ω := Subtype.ext (by simp)

/-- Coercion of `vertDerivTop m q s ω` to `ContactAlgebra m q`. -/
@[simp] theorem coe_vertDerivTop {m q s : ℕ} (ω : TopVertForm m q s) :
    (vertDerivTop m q s ω : ContactAlgebra m q) = vertDeriv (ω : ContactAlgebra m q) := by rfl

/-- Nilpotency $d_V^2 = 0$ on homogeneous vertical $s$-forms. -/
@[simp] theorem vertDerivTop_comp_vertDerivTop {m q s : ℕ} (ω : TopVertForm m q s) :
    vertDerivTop m q (s + 1) (vertDerivTop m q s ω) = 0 :=
  Subtype.ext (by simp)

/-- Commutativity of `vertDerivTop` and `formTotalDerivTop`: $d_V \circ D_j = D_j \circ d_V$. -/
theorem vertDerivTop_formTotalDerivTop {m q s : ℕ} (j : Fin m) (ω : TopVertForm m q s) :
    vertDerivTop m q s (formTotalDerivTop m q s j ω) =
      formTotalDerivTop m q (s + 1) j (vertDerivTop m q s ω) :=
  Subtype.ext (by simp [vertDeriv_formTotalDeriv])

/-- Commutativity of `vertDerivTop` with horizontal divergence. -/
theorem vertDerivTop_horizDiv {m q s : ℕ} (η : Fin m → TopVertForm m q s) :
    vertDerivTop m q s (horizDiv m q s η) =
      horizDiv m q (s + 1) (fun j ↦ vertDerivTop m q s (η j)) := by
  simp [horizDiv_apply, map_sum, vertDerivTop_formTotalDerivTop]

/-- Variational differential $\delta = I_{s+1} \circ d_V : \Omega^{0,s}(J^\infty) \to
\Omega^{0,s+1}(J^\infty)$ of the Euler–Lagrange complex. -/
noncomputable def variationalDeriv (m q s : ℕ) :
    TopVertForm m q s →ₗ[ℝ] TopVertForm m q (s + 1) :=
  (interiorEuler m q (s + 1)).comp (vertDerivTop m q s)

/-- Evaluation formula for `variationalDeriv`. -/
@[simp] theorem variationalDeriv_apply {m q s : ℕ} (ω : TopVertForm m q s) :
    variationalDeriv m q s ω = interiorEuler m q (s + 1) (vertDerivTop m q s ω) := by rfl

/-- Values of `variationalDeriv m q s` lie in `functionalForms m q (s + 1)`. -/
theorem variationalDeriv_mem_functionalForms {m q s : ℕ} (ω : TopVertForm m q s) :
    variationalDeriv m q s ω ∈ functionalForms m q (s + 1) :=
  ⟨vertDerivTop m q s ω, rfl⟩

/-- The variational differential annihilates every horizontal total derivative. -/
theorem variationalDeriv_formTotalDerivTop {m q s : ℕ} (j : Fin m)
    (ω : TopVertForm m q s) :
    variationalDeriv m q s (formTotalDerivTop m q s j ω) = 0 := by
  simp [variationalDeriv_apply, vertDerivTop_formTotalDerivTop]

/-- The variational differential annihilates every horizontal divergence. -/
theorem variationalDeriv_horizDiv {m q s : ℕ} (η : Fin m → TopVertForm m q s) :
    variationalDeriv m q s (horizDiv m q s η) = 0 := by
  rw [variationalDeriv_apply, vertDerivTop_horizDiv, interiorEuler_comp_horizDiv]

/-- Euler–Lagrange complex identity $\delta \circ \delta = 0$ on `TopVertForm m q s`. -/
theorem variationalDeriv_comp_variationalDeriv {m q s : ℕ} (ω : TopVertForm m q s) :
    variationalDeriv m q (s + 1) (variationalDeriv m q s ω) = 0 := by
  rcases exists_horizDiv_eq_sub_interiorEuler (Nat.succ_pos s) (vertDerivTop m q s ω)
    with ⟨η, hη⟩
  have hsub : interiorEuler m q (s + 1) (vertDerivTop m q s ω) =
      vertDerivTop m q s ω - horizDiv m q (s + 1) η :=
    eq_sub_of_add_eq hη.symm
  rw [variationalDeriv_apply, variationalDeriv_apply, hsub, map_sub,
    vertDerivTop_comp_vertDerivTop, zero_sub, map_neg, vertDerivTop_horizDiv,
    interiorEuler_comp_horizDiv, neg_zero]

/-- Canonical embedding of a smooth jet function `f : JetSmoothRing m q` as a homogeneous
vertical $0$-form in `TopVertForm m q 0`. -/
noncomputable def topVertFormZeroOfRing {m q : ℕ} (f : JetSmoothRing m q) : TopVertForm m q 0 :=
  ⟨algebraMap (JetSmoothRing m q) (ContactAlgebra m q) f, by
    rw [Algebra.algebraMap_eq_smul_one, ← contactAlgBasis_empty m q]
    exact Submodule.smul_mem _ f (contactAlgBasis_mem_exteriorPower ∅)⟩

/-- Coercion of `topVertFormZeroOfRing f` to `ContactAlgebra m q`. -/
@[simp] theorem coe_topVertFormZeroOfRing {m q : ℕ} (f : JetSmoothRing m q) :
    (topVertFormZeroOfRing f : ContactAlgebra m q) =
      algebraMap (JetSmoothRing m q) (ContactAlgebra m q) f := by rfl

/-- `topVertFormZeroOfRing` intertwines `totalDerivOp j` with `formTotalDerivTop m q 0 j`. -/
theorem topVertFormZeroOfRing_totalDerivOp {m q : ℕ} (j : Fin m) (f : JetSmoothRing m q) :
    topVertFormZeroOfRing (totalDerivOp j f) =
      formTotalDerivTop m q 0 j (topVertFormZeroOfRing f) := by
  apply Subtype.ext
  simp [Algebra.algebraMap_eq_smul_one, formTotalDeriv_smul_ring]

/-- On $0$-forms, the variational differential recovers the classical Euler–Lagrange operator:
$$\delta(f) = \sum_{\alpha=1}^q E_\alpha^0(f)\, \theta^\alpha_0.$$ -/
theorem coe_variationalDeriv_zero_eq_higherEuler {m q : ℕ} (f : JetSmoothRing m q) :
    (variationalDeriv m q 0 (topVertFormZeroOfRing f) : ContactAlgebra m q) =
      ∑ α : Fin q, higherEuler α 0 f • contactForm α 0 := by
  classical
  rcases exists_finset_vertPartial_eq_zero f with ⟨S, hS⟩
  let gen : Fin q × MultiIndex m → ContactGen m q := fun p ↦ ⟨p.1, p.2⟩
  have hgen_inj : Function.Injective gen := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    cases h; rfl
  let T : Finset (ContactGen m q) := S.image gen
  have hT : ∀ g ∉ T, vertPartial g.fiber g.jet f = 0 := fun g hg ↦
    hS (g.fiber, g.jet) fun hp ↦ hg (Finset.mem_image.mpr ⟨(g.fiber, g.jet), hp, rfl⟩)
  have hvd : vertDeriv (algebraMap (JetSmoothRing m q) (ContactAlgebra m q) f) =
      ∑ g ∈ T, vertPartial g.fiber g.jet f • contactForm g.fiber g.jet := by
    rw [Algebra.algebraMap_eq_smul_one, ← contactAlgBasis_empty m q,
      vertDeriv_smul_basis_eq_sum f ∅ T hT]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [contactAlgBasis_empty, mul_smul_comm, mul_one]
  rw [variationalDeriv_apply, coe_interiorEuler, coe_vertDerivTop, coe_topVertFormZeroOfRing,
    hvd, map_sum]
  have hterm : ∀ g ∈ T, interiorEulerAlg 1 (vertPartial g.fiber g.jet f •
        contactForm g.fiber g.jet) =
      signedIteratedTotalDeriv g.jet (vertPartial g.fiber g.jet f) •
        contactForm g.fiber 0 := fun g _ ↦
    interiorEulerAlg_smul_contactForm (vertPartial g.fiber g.jet f) g.fiber g.jet
  rw [Finset.sum_congr rfl hterm, Finset.sum_image (fun a _ b _ h ↦ hgen_inj h)]
  have hhigher : ∀ α : Fin q, higherEuler α 0 f =
      ∑ J ∈ S.image Prod.snd, signedIteratedTotalDeriv J (vertPartial α J f) := by
    intro α
    rw [higherEuler_eq_sum_of_support α 0 f S hS]
    have hfilt : (S.image Prod.snd).filter (fun J : MultiIndex m ↦ (0 : MultiIndex m) ≤ J) =
        S.image Prod.snd := Finset.filter_true_of_mem fun J _ _ ↦ Nat.zero_le _
    rw [hfilt]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hsub : J - (0 : MultiIndex m) = J := funext fun i ↦ Nat.sub_zero (J i)
    simp [hsub]
  simp_rw [hhigher, Finset.sum_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_subset (fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_univ p.1,
    Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩) fun p _ hpS ↦ ?_
  rw [hS p hpS, LinearMap.map_zero, zero_smul]

end VariationalComplex

end Manifold
