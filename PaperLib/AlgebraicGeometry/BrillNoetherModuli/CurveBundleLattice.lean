module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BundleLatticeTensor

/-!
# Adelic Bundle Lattices, Saturated Sublattices, and Plücker Semistability on Curves

Let `C` be a proper integral curve over a field `k` whose codimension-one local rings are discrete
valuation rings. Together with `DvrMatrixFactor`, `BundleLatticeSheaf`, and `BundleLatticeTensor`
(all publicly re-exported by this module), this file completes the adelic bundle-lattice dictionary
for vector bundles on `C`: Plücker valuations, saturated sublattices, saturation dominance for
subbundle monomorphisms, and the adelic Plücker characterization of Mumford semistability.

## Main declarations

* `BundleLattice.pluckerOrd`, `BundleLattice.pluckerOrd_le`,
  `BundleLattice.exists_ord_pluckerVec_eq_pluckerOrd`,
  `BundleLattice.exists_col_echelon_for_lattice`: minimum Plücker valuation and local column
  echelon reduction for a subspace `im(B) ⊆ K^r`.
* `BundleLattice.sublatticeOfBasis`, `BundleLattice.detDivisor_sublatticeOfBasis`,
  `BundleLattice.sublatticeOfBasisIncl`: saturated rank-`s` sublattice along `im(B)` and its
  Plücker determinant-divisor formula.
* `BundleLattice.exists_sublattice_detDivisor_ge_of_mono`,
  `BundleLattice.exists_sublattice_ge_degree_of_mono`: saturation dominance for monomorphisms into
  `Λ.toSheaf`.
* `BundleLattice.isMumfordSemistable_toFixedRank_iff_plucker`,
  `BundleLattice.exists_bundleLattice_isMumfordSemistable_iff`: adelic Plücker characterization of
  Mumford semistability for bundle lattices and arbitrary constant-rank vector bundles.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Order TopologicalSpace Opposite Matrix
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
open TauCeti.AlgebraicGeometry.KempfFlag

namespace TauCeti.AlgebraicGeometry.CurveBundleLattice

universe u

noncomputable section

/-! ### Section 6: Saturated Sublattices, Plücker Valuation Formula, and Semistability Bridge -/

namespace BundleLattice

section PluckerSublattice

variable {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
  [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]

/-- Ultrametric inequality for finite sums of rational functions at a codimension-one point:
if every nonzero summand has `ord_x ≥ m` and the sum is nonzero, then `ord_x (∑ f) ≥ m`. -/
private lemma ord_sum_ge_of_forall_ge {ι : Type*} {s : Finset ι} {f : ι → C.functionField}
    {x : CodimensionOnePoint C} {m : ℤ}
    (hsum : ∑ i ∈ s, f i ≠ 0) (hf : ∀ i ∈ s, f i ≠ 0 → m ≤ C.ord (f i) (x : C)) :
    m ≤ C.ord (∑ i ∈ s, f i) (x : C) := by
  classical
  obtain ⟨u, hu⟩ := SchemeWeilDivisor.exists_orderAt_eq (X := C) x (-m)
  let uK : C.functionFieldˣ := Additive.toMul u
  have hu_ord : C.ord (uK : C.functionField) (x : C) = -m := by
    simpa [uK, SchemeWeilDivisor.orderAt_apply] using hu
  have hterm : ∀ i ∈ s, ∃ a : C.presheaf.stalk (x : C),
      algebraMap (C.presheaf.stalk (x : C)) C.functionField a = (uK : C.functionField) * f i := by
    intro i hi
    rcases eq_or_ne (f i) 0 with h0 | hne
    · exact ⟨0, by simp [h0]⟩
    · have hord : 0 ≤ C.ord ((uK : C.functionField) * f i) (x : C) := by
        rw [C.ord_mul (Units.ne_zero uK) hne, hu_ord]
        have := hf i hi hne
        omega
      exact Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg hord
  choose a ha using fun i : s ↦ hterm i.1 i.2
  have hsum_alg : algebraMap (C.presheaf.stalk (x : C)) C.functionField (∑ i : s, a i) =
      (uK : C.functionField) * ∑ i ∈ s, f i := by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_attach s (fun i ↦ (uK : C.functionField) * f i)]
    exact Finset.sum_congr rfl fun i _ ↦ ha i
  have hnonneg : 0 ≤ C.ord ((uK : C.functionField) * ∑ i ∈ s, f i) (x : C) := by
    rw [← hsum_alg, Scheme.ord_algebraMap_stalk x.property]
    exact Int.natCast_nonneg _
  rw [C.ord_mul (Units.ne_zero uK) hsum, hu_ord] at hnonneg
  omega

/-- Integral matrices of determinant order `0` are unimodular (by Cramer's rule / adjugate). -/
private lemma isUnimodularAt_of_isIntegralMatrix_of_ord_det_eq_zero {s : ℕ}
    {x : CodimensionOnePoint C} {g : GL (Fin s) C.functionField}
    (hg : IsIntegralMatrix g.1 x) (hdet : C.ord g.1.det (x : C) = 0) :
    IsUnimodularAt g x := by
  refine ⟨hg, fun i j ↦ ?_⟩
  have hinv : g⁻¹.1 = g.1.det⁻¹ • g.1.adjugate := by
    have hmul : g.1 * (g.1.det⁻¹ • g.1.adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (det_gl_ne_zero g),
        one_smul]
    calc g⁻¹.1
        = g⁻¹.1 * (g.1 * (g.1.det⁻¹ • g.1.adjugate)) := by rw [hmul, Matrix.mul_one]
      _ = (g⁻¹.1 * g.1) * (g.1.det⁻¹ • g.1.adjugate) := by rw [Matrix.mul_assoc]
      _ = g.1.det⁻¹ • g.1.adjugate := by rw [Units.inv_mul, Matrix.one_mul]
  rw [hinv, Matrix.smul_apply, smul_eq_mul]
  rcases eq_or_ne (g.1.adjugate i j) 0 with hadj | hadj
  · simp [hadj]
  · rw [C.ord_mul (inv_ne_zero (det_gl_ne_zero g)) hadj, Scheme.ord_inv, hdet, neg_zero, zero_add]
    rw [Matrix.adjugate_apply]
    have hsub : IsIntegralMatrix (g.1.updateRow j (Pi.single i 1)) x := fun a b ↦ by
      by_cases ha : a = j
      · subst ha
        rw [Matrix.updateRow_self]
        by_cases hb : b = i
        · subst hb; simp
        · simp [Pi.single_eq_of_ne hb]
      · rw [Matrix.updateRow_ne ha]; exact hg a b
    exact ord_det_nonneg_of_isIntegralMatrix hsub

/-- For an integral matrix `M` over `O_{C, x}`, every entry of `pluckerVec M` has `ord_x ≥ 0`. -/
private lemma ord_pluckerVec_nonneg {r s : ℕ} {x : CodimensionOnePoint C}
    {M : Matrix (Fin r) (Fin s) C.functionField} (hM : IsIntegralMatrix M x)
    (I : PluckerIdx r s) : 0 ≤ C.ord (pluckerVec M I) (x : C) :=
  ord_det_nonneg_of_isIntegralMatrix fun i j ↦ hM (I.emb i) j

/-- Minimum valuation of the nonzero Plücker coordinates of `(Λ.frame x)⁻¹ * B` at `x`:
`pluckerOrd Λ B hB x = min { C.ord (pluckerVec ((Λ.frame x)⁻¹ * B) I) x | ... ≠ 0 }`. -/
def pluckerOrd {r s : ℕ} (Λ : BundleLattice C r) (B : Matrix (Fin r) (Fin s) C.functionField)
    (hB : Function.Injective B.mulVec) (x : CodimensionOnePoint C) : ℤ := by
  classical
  let v := pluckerVec ((Λ.frame x)⁻¹.1 * B)
  have hv_ne : v ≠ 0 := by
    apply pluckerVec_ne_zero_of_injective_mulVec
    intro u₁ u₂ hu
    apply hB
    have h1 := congrArg ((Λ.frame x).1.mulVec) hu
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] using h1
  let S : Finset (PluckerIdx r s) := Finset.univ.filter fun I ↦ v I ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv_ne
    funext I
    by_contra hI
    have hmem : I ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩
    rw [h] at hmem
    exact Finset.notMem_empty I hmem
  exact (S.image fun I ↦ C.ord (v I) (x : C)).min' (hS.image _)

omit [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))] in
/-- `pluckerOrd Λ B hB x` is a lower bound for the valuation of every nonzero Plücker coordinate
of `(Λ.frame x)⁻¹ * B` at `x`. -/
lemma pluckerOrd_le {r s : ℕ} (Λ : BundleLattice C r)
    {B : Matrix (Fin r) (Fin s) C.functionField} (hB : Function.Injective B.mulVec)
    (x : CodimensionOnePoint C) {I : PluckerIdx r s}
    (hI : pluckerVec ((Λ.frame x)⁻¹.1 * B) I ≠ 0) :
    Λ.pluckerOrd B hB x ≤ C.ord (pluckerVec ((Λ.frame x)⁻¹.1 * B) I) (x : C) := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, rfl⟩)

omit [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))] in
/-- Some nonzero Plücker coordinate of `(Λ.frame x)⁻¹ * B` achieves the minimum valuation
`pluckerOrd Λ B hB x`. -/
lemma exists_ord_pluckerVec_eq_pluckerOrd {r s : ℕ} (Λ : BundleLattice C r)
    {B : Matrix (Fin r) (Fin s) C.functionField} (hB : Function.Injective B.mulVec)
    (x : CodimensionOnePoint C) :
    ∃ I : PluckerIdx r s,
      pluckerVec ((Λ.frame x)⁻¹.1 * B) I ≠ 0 ∧
      C.ord (pluckerVec ((Λ.frame x)⁻¹.1 * B) I) (x : C) = Λ.pluckerOrd B hB x := by
  classical
  have hmem := Finset.min'_mem
    ((Finset.univ.filter fun I : PluckerIdx r s ↦
      pluckerVec ((Λ.frame x)⁻¹.1 * B) I ≠ 0).image fun I ↦
      C.ord (pluckerVec ((Λ.frame x)⁻¹.1 * B) I) (x : C))
    (by
      have hv_ne : pluckerVec ((Λ.frame x)⁻¹.1 * B) ≠ 0 := by
        apply pluckerVec_ne_zero_of_injective_mulVec
        intro u₁ u₂ hu
        apply hB
        have h1 := congrArg ((Λ.frame x).1.mulVec) hu
        simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Units.mul_inv,
          Matrix.one_mul] using h1
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at h
      apply hv_ne; funext I; by_contra hI
      have hm : I ∈ Finset.univ.filter (fun J : PluckerIdx r s ↦
          pluckerVec ((Λ.frame x)⁻¹.1 * B) J ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩
      rw [h] at hm; exact Finset.notMem_empty I hm)
  obtain ⟨I, hI, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨I, (Finset.mem_filter.mp hI).2, heq⟩

/-- Unimodular row reduction and saturating column frame at `x` for `(Λ.frame x)⁻¹ * B`. -/
lemma exists_col_echelon_for_lattice {r s : ℕ} (Λ : BundleLattice C r)
    {B : Matrix (Fin r) (Fin s) C.functionField} (hB : Function.Injective B.mulVec)
    (x : CodimensionOnePoint C) :
    ∃ (P : GL (Fin r) C.functionField) (h : GL (Fin s) C.functionField),
      IsUnimodularAt P x ∧
        P.1 * ((Λ.frame x)⁻¹.1 * B) * h.1 = stdInclMatrix C.functionField r s := by
  refine exists_col_echelon ((Λ.frame x)⁻¹.1 * B) fun u₁ u₂ hu ↦ hB ?_
  have h1 := congrArg ((Λ.frame x).1.mulVec) hu
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] using h1

/-- Key Plücker identity: if `P * A * h = stdInclMatrix K r s` with `P` unimodular at `x`, then
`-C.ord h.1.det x` equals the minimum valuation of the nonzero Plücker coordinates of `A`. -/
private lemma neg_ord_det_eq_pluckerOrd_of_col_echelon {r s : ℕ} (Λ : BundleLattice C r)
    {B : Matrix (Fin r) (Fin s) C.functionField} (hB : Function.Injective B.mulVec)
    {x : CodimensionOnePoint C} {P : GL (Fin r) C.functionField} {h : GL (Fin s) C.functionField}
    (hP : IsUnimodularAt P x)
    (heq : P.1 * ((Λ.frame x)⁻¹.1 * B) * h.1 = stdInclMatrix C.functionField r s) :
    -C.ord h.1.det (x : C) = Λ.pluckerOrd B hB x := by
  let A := (Λ.frame x)⁻¹.1 * B
  have hAh : A * h.1 = P⁻¹.1 * stdInclMatrix C.functionField r s := by
    calc A * h.1 = P⁻¹.1 * (P.1 * A * h.1) := by simp [Matrix.mul_assoc]
      _ = P⁻¹.1 * stdInclMatrix C.functionField r s := by rw [heq]
  have hstd_int : IsIntegralMatrix (stdInclMatrix C.functionField r s) x := fun i j ↦ by
    rw [stdInclMatrix_apply]; split_ifs <;> simp
  have hAh_int : IsIntegralMatrix (A * h.1) x := by
    rw [hAh]; exact isIntegralMatrix_mul hP.2 hstd_int
  have hle : -C.ord h.1.det (x : C) ≤ Λ.pluckerOrd B hB x := by
    obtain ⟨I, hIne, hIeq⟩ := Λ.exists_ord_pluckerVec_eq_pluckerOrd hB x
    rw [← hIeq]
    have h0 := ord_pluckerVec_nonneg hAh_int I
    rw [pluckerVec_mul, Pi.smul_apply, smul_eq_mul, C.ord_mul (det_gl_ne_zero h) hIne] at h0
    omega
  have hge : Λ.pluckerOrd B hB x ≤ -C.ord h.1.det (x : C) := by
    have hsr : s ≤ r := by
      have hne := pluckerVec_ne_zero_of_injective_mulVec hB
      by_contra hgt
      have hempty : IsEmpty (PluckerIdx r s) := ⟨fun I ↦ by
        have hle := Fintype.card_le_of_injective I.emb I.emb.injective
        simp only [Fintype.card_fin] at hle; omega⟩
      exact hne (funext fun I ↦ hempty.elim I)
    let emb₀ : Fin s ↪o Fin r :=
      ⟨⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hsr⟩,
        fun _ _ hab ↦ Fin.ext (by simpa using hab)⟩, Iff.rfl⟩
    let I₀ : PluckerIdx r s := ⟨Finset.univ.map emb₀.toEmbedding, by simp⟩
    have hI₀_emb : (I₀.emb : Fin s → Fin r) = emb₀ :=
      (Finset.orderEmbOfFin_unique I₀.2
        (fun j ↦ Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩) emb₀.strictMono).symm
    have hstd_I₀ : pluckerVec (stdInclMatrix C.functionField r s) I₀ = 1 := by
      change ((stdInclMatrix C.functionField r s).submatrix I₀.emb id).det = 1
      have hsub : (stdInclMatrix C.functionField r s).submatrix I₀.emb id = 1 := by
        ext i j
        rw [Matrix.submatrix_apply, id_eq, hI₀_emb]
        simp [emb₀, stdInclMatrix_apply, Matrix.one_apply, Fin.ext_iff]
        rfl
      rw [hsub, Matrix.det_one]
    have hcb : (compoundMatrix s P.1).mulVec (pluckerVec (A * h.1)) I₀ = 1 := by
      rw [compoundMatrix_mulVec_pluckerVec, ← Matrix.mul_assoc, heq, hstd_I₀]
    by_contra hlt
    push Not at hlt
    have hsum_pos :
        1 ≤ C.ord ((compoundMatrix s P.1).mulVec (pluckerVec (A * h.1)) I₀) (x : C) := by
      rw [Matrix.mulVec, dotProduct]
      refine ord_sum_ge_of_forall_ge (by simpa [Matrix.mulVec, dotProduct] using
          (show (compoundMatrix s P.1).mulVec (pluckerVec (A * h.1)) I₀ ≠ 0 by
            rw [hcb]; exact one_ne_zero)) fun J _ hne ↦ ?_
      have hcne : compoundMatrix s P.1 I₀ J ≠ 0 := left_ne_zero_of_mul hne
      have hAne : pluckerVec A J ≠ 0 := by
        intro hA0
        apply right_ne_zero_of_mul hne
        rw [pluckerVec_mul, Pi.smul_apply, smul_eq_mul, hA0, mul_zero]
      have hterm : pluckerVec (A * h.1) J = h.1.det * pluckerVec A J := by
        rw [pluckerVec_mul]; rfl
      rw [hterm, C.ord_mul hcne (mul_ne_zero (det_gl_ne_zero h) hAne),
        C.ord_mul (det_gl_ne_zero h) hAne]
      have hPord := ord_compoundMatrix_nonneg hP.1 I₀ J
      have hJle : Λ.pluckerOrd B hB x ≤ C.ord (pluckerVec A J) (x : C) := Λ.pluckerOrd_le hB x hAne
      omega
    rw [hcb, Scheme.ord_one, Pi.zero_apply] at hsum_pos
    omega
  exact le_antisymm hle hge

/-- **Saturated sublattice** of `Λ : BundleLattice C r` along an `s`-dimensional subspace
`im(B) ⊆ K^r` given by an injective basis matrix `B : Matrix (Fin r) (Fin s) K`. At every
codimension-one point `x`, its frame `h_x ∈ GL_s(K)` satisfies
`P_x * ((Λ.frame x)⁻¹ * B) * h_x = stdInclMatrix K r s` for a unimodular `P_x`. -/
def sublatticeOfBasis {r s : ℕ} (Λ : BundleLattice C r)
    (B : Matrix (Fin r) (Fin s) C.functionField) (hB : Function.Injective B.mulVec) :
    BundleLattice C s where
  frame x := (Λ.exists_col_echelon_for_lattice hB x).choose_spec.choose
  finite_nonunimodular := by
    classical
    obtain ⟨I₀, hI₀⟩ : ∃ I₀ : PluckerIdx r s, pluckerVec B I₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact pluckerVec_ne_zero_of_injective_mulVec hB (funext hall)
    let S_bad : Set (CodimensionOnePoint C) :=
      {x | ¬ IsUnimodularAt (Λ.frame x) x} ∪ {x | ¬ IsIntegralMatrix B x} ∪
        {x | ¬ 0 ≤ C.ord (pluckerVec B I₀) (x : C)} ∪
        {x | ¬ 0 ≤ C.ord (pluckerVec B I₀)⁻¹ (x : C)}
    have hS_fin : S_bad.Finite :=
      ((Λ.finite_nonunimodular.union (finite_not_isIntegralMatrix B)).union
        (finite_ord_neg (pluckerVec B I₀))).union (finite_ord_neg (pluckerVec B I₀)⁻¹)
    refine hS_fin.subset fun x hx ↦ ?_
    by_contra hnot
    have hΛx : IsUnimodularAt (Λ.frame x) x := by
      by_contra h; exact hnot (Or.inl (Or.inl (Or.inl h)))
    have hBx : IsIntegralMatrix B x := by
      by_contra h; exact hnot (Or.inl (Or.inl (Or.inr h)))
    have hord_ge : 0 ≤ C.ord (pluckerVec B I₀) (x : C) := by
      by_contra h; exact hnot (Or.inl (Or.inr h))
    have hinv_ge : 0 ≤ C.ord (pluckerVec B I₀)⁻¹ (x : C) := by
      by_contra h; exact hnot (Or.inr h)
    rw [Scheme.ord_inv] at hinv_ge
    have hI₀_ord : C.ord (pluckerVec B I₀) (x : C) = 0 := by omega
    set P := (Λ.exists_col_echelon_for_lattice hB x).choose
    set h := (Λ.exists_col_echelon_for_lattice hB x).choose_spec.choose
    have hspec := (Λ.exists_col_echelon_for_lattice hB x).choose_spec.choose_spec
    have hP : IsUnimodularAt P x := hspec.1
    have heq : P.1 * ((Λ.frame x)⁻¹.1 * B) * h.1 = stdInclMatrix C.functionField r s := hspec.2
    have hPA_int : IsIntegralMatrix (P.1 * ((Λ.frame x)⁻¹.1 * B)) x :=
      isIntegralMatrix_mul hP.1 (isIntegralMatrix_mul hΛx.2 hBx)
    have hsr : s ≤ r := by
      by_contra hgt
      have hempty : IsEmpty (PluckerIdx r s) := ⟨fun I ↦ by
        have hle := Fintype.card_le_of_injective I.emb I.emb.injective
        simp only [Fintype.card_fin] at hle; omega⟩
      exact hempty.elim I₀
    have hhinv_int : IsIntegralMatrix h⁻¹.1 x := fun i j ↦ by
      have hentry :
          (P.1 * ((Λ.frame x)⁻¹.1 * B)) ⟨i.1, lt_of_lt_of_le i.2 hsr⟩ j = h⁻¹.1 i j := by
        have hmul :
            P.1 * ((Λ.frame x)⁻¹.1 * B) = stdInclMatrix C.functionField r s * h⁻¹.1 := by
          calc P.1 * ((Λ.frame x)⁻¹.1 * B)
              = (P.1 * ((Λ.frame x)⁻¹.1 * B) * h.1) * h⁻¹.1 := by simp [Matrix.mul_assoc]
            _ = stdInclMatrix C.functionField r s * h⁻¹.1 := by rw [heq]
        rw [hmul, Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · simp [stdInclMatrix_apply]
        · intro k _ hki
          simp [stdInclMatrix_apply, show (⟨i.1, lt_of_lt_of_le i.2 hsr⟩ : Fin r).1 ≠ k.1 from
            fun he ↦ hki (Fin.ext he.symm)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [← hentry]
      exact hPA_int ⟨i.1, lt_of_lt_of_le i.2 hsr⟩ j
    have hpl_ge : 0 ≤ Λ.pluckerOrd B hB x := by
      obtain ⟨I, _, hIeq⟩ := Λ.exists_ord_pluckerVec_eq_pluckerOrd hB x
      rw [← hIeq]
      exact ord_pluckerVec_nonneg (isIntegralMatrix_mul hΛx.2 hBx) I
    have hpl_le : Λ.pluckerOrd B hB x ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hcb : pluckerVec B I₀ =
          (compoundMatrix s (Λ.frame x).1).mulVec (pluckerVec ((Λ.frame x)⁻¹.1 * B)) I₀ := by
        rw [compoundMatrix_mulVec_pluckerVec, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      have hge1 : 1 ≤ C.ord (pluckerVec B I₀) (x : C) := by
        rw [hcb, Matrix.mulVec, dotProduct]
        refine ord_sum_ge_of_forall_ge (by
            change (compoundMatrix s (Λ.frame x).1).mulVec
              (pluckerVec ((Λ.frame x)⁻¹.1 * B)) I₀ ≠ 0
            rw [← hcb]; exact hI₀) fun J _ hne ↦ ?_
        have hcne : compoundMatrix s (Λ.frame x).1 I₀ J ≠ 0 := left_ne_zero_of_mul hne
        have hAne : pluckerVec ((Λ.frame x)⁻¹.1 * B) J ≠ 0 := right_ne_zero_of_mul hne
        rw [C.ord_mul hcne hAne]
        have h1 := ord_compoundMatrix_nonneg hΛx.1 I₀ J
        have h2 := Λ.pluckerOrd_le hB x hAne
        omega
      omega
    have hord_hinv : C.ord h⁻¹.1.det (x : C) = 0 := by
      have hneg := Λ.neg_ord_det_eq_pluckerOrd_of_col_echelon hB hP heq
      have hdet_inv : h⁻¹.1.det = h.1.det⁻¹ := by
        have h1 : h.1.det * h⁻¹.1.det = 1 := by
          rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
        exact eq_inv_of_mul_eq_one_right h1
      rw [hdet_inv, Scheme.ord_inv]
      omega
    exact hx (isUnimodularAt_inv (isUnimodularAt_of_isIntegralMatrix_of_ord_det_eq_zero
      hhinv_int hord_hinv))

/-- At every codimension-one point `x`, the negative determinant order of the saturated sublattice
frame `(Λ.sublatticeOfBasis B hB).frame x` equals `Λ.pluckerOrd B hB x`. -/
@[simp]
lemma neg_ord_det_sublatticeOfBasis_frame {r s : ℕ} (Λ : BundleLattice C r)
    (B : Matrix (Fin r) (Fin s) C.functionField) (hB : Function.Injective B.mulVec)
    (x : CodimensionOnePoint C) :
    -C.ord ((Λ.sublatticeOfBasis B hB).frame x).1.det (x : C) = Λ.pluckerOrd B hB x := by
  have hspec := (Λ.exists_col_echelon_for_lattice hB x).choose_spec.choose_spec
  exact Λ.neg_ord_det_eq_pluckerOrd_of_col_echelon hB hspec.1 hspec.2

/-- **Plücker determinant-divisor formula**: at every codimension-one point `x`, the coefficient
of `(Λ.sublatticeOfBasis B hB).detDivisor` equals `Λ.pluckerOrd B hB x`. -/
lemma detDivisor_sublatticeOfBasis {r s : ℕ} (Λ : BundleLattice C r)
    (B : Matrix (Fin r) (Fin s) C.functionField) (hB : Function.Injective B.mulVec)
    (x : CodimensionOnePoint C) :
    WeilDivisor.coeff (Λ.sublatticeOfBasis B hB).detDivisor x = Λ.pluckerOrd B hB x := by
  rw [detDivisor_apply, neg_ord_det_sublatticeOfBasis_frame]

/-- Canonical monomorphism `(Λ.sublatticeOfBasis B hB).toSheaf ⟶ Λ.toSheaf` induced by
multiplication by the basis matrix `B`. -/
def sublatticeOfBasisIncl {r s : ℕ} (Λ : BundleLattice C r)
    (B : Matrix (Fin r) (Fin s) C.functionField) (hB : Function.Injective B.mulVec) :
    (Λ.sublatticeOfBasis B hB).toSheaf ⟶ Λ.toSheaf :=
  Λ.submodule.lift ((Λ.sublatticeOfBasis B hB).ι ≫ rationalVecMulMat B) fun U t ↦ by
    induction U using Opposite.rec with | op U =>
    rw [submodule_obj_unop]
    intro x hx _
    let t' : Γ((Λ.sublatticeOfBasis B hB).toSheaf, U) := t
    have hvec : rationalVecEquiv U
        (Scheme.Modules.Hom.app (rationalVecMulMat B) U
          (Scheme.Modules.Hom.app (Λ.sublatticeOfBasis B hB).ι U t')) =
        B *ᵥ (Λ.sublatticeOfBasis B hB).sectionVec U t' :=
      rationalVecEquiv_mulMat_app B U _
    change ∀ i : Fin r, 0 ≤ C.ord (((Λ.frame x)⁻¹.1 *ᵥ
      rationalVecEquiv U (Scheme.Modules.Hom.app (rationalVecMulMat B) U
        (Scheme.Modules.Hom.app (Λ.sublatticeOfBasis B hB).ι U t'))) i) (x : C)
    rw [hvec]
    set P := (Λ.exists_col_echelon_for_lattice hB x).choose
    set h := (Λ.exists_col_echelon_for_lattice hB x).choose_spec.choose
    have hspec := (Λ.exists_col_echelon_for_lattice hB x).choose_spec.choose_spec
    have hAh_int : IsIntegralMatrix ((Λ.frame x)⁻¹.1 * B * h.1) x := by
      have hstd : IsIntegralMatrix (stdInclMatrix C.functionField r s) x := fun i j ↦ by
        rw [stdInclMatrix_apply]; split_ifs <;> simp
      have hmul : (Λ.frame x)⁻¹.1 * B * h.1 = P⁻¹.1 * stdInclMatrix C.functionField r s := by
        calc (Λ.frame x)⁻¹.1 * B * h.1
            = P⁻¹.1 * (P.1 * ((Λ.frame x)⁻¹.1 * B) * h.1) := by simp [Matrix.mul_assoc]
          _ = P⁻¹.1 * stdInclMatrix C.functionField r s := by rw [hspec.2]
      rw [hmul]
      exact isIntegralMatrix_mul hspec.1.2 hstd
    have hrew : (Λ.frame x)⁻¹.1 *ᵥ (B *ᵥ (Λ.sublatticeOfBasis B hB).sectionVec U t') =
        ((Λ.frame x)⁻¹.1 * B * h.1) *ᵥ
          (((Λ.sublatticeOfBasis B hB).frame x)⁻¹.1 *ᵥ
            (Λ.sublatticeOfBasis B hB).sectionVec U t') := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      change (Λ.frame x)⁻¹.1 * B = (Λ.frame x)⁻¹.1 * B * h.1 * h⁻¹.1
      simp [Matrix.mul_assoc]
    rw [hrew]
    exact fun i ↦ ord_mulVec_nonneg hAh_int
      ((Λ.sublatticeOfBasis B hB).sectionVec_ord_nonneg t' hx) i

/-- The canonical inclusion `sublatticeOfBasisIncl` is a monomorphism. -/
instance instMonoSublatticeOfBasisIncl {r s : ℕ} (Λ : BundleLattice C r)
    (B : Matrix (Fin r) (Fin s) C.functionField) (hB : Function.Injective B.mulVec) :
    Mono (Λ.sublatticeOfBasisIncl B hB) := by
  have hcomp : Λ.sublatticeOfBasisIncl B hB ≫ Λ.ι =
      (Λ.sublatticeOfBasis B hB).ι ≫ rationalVecMulMat B :=
    SheafOfModules.Submodule.lift_ι _ _ _
  have hmono_B : Mono (rationalVecMulMat (C := C) B) := by
    refine ⟨fun {Z} f₁ f₂ hf ↦ Scheme.Modules.hom_ext _ _ fun U ↦ ?_⟩
    ext z
    rcases isEmpty_or_nonempty U with hempty | hne
    · have hbot : U = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
      exact (subsingleton_rationalVec (C := C) (r := s) U hbot).elim _ _
    · apply (rationalVecEquiv U).injective
      apply hB
      have h1 := ConcreteCategory.congr_hom (congrArg (fun η ↦ Scheme.Modules.Hom.app η U) hf) z
      have h2 := congrArg (rationalVecEquiv U) h1
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        rationalVecEquiv_mulMat_app] using h2
  have : Mono (Λ.sublatticeOfBasisIncl B hB ≫ Λ.ι) := by rw [hcomp]; exact mono_comp _ _
  exact mono_of_mono (Λ.sublatticeOfBasisIncl B hB) Λ.ι

/-- **Saturation dominance**: if `φ : Λ₁.toSheaf ⟶ Λ.toSheaf` is a monomorphism of lattice sheaves
on an integral Noetherian scheme `C` of dimension `≤ 1` with DVR codimension-one stalks, then `φ`
is represented by an injective basis matrix `B : Matrix (Fin r) (Fin s) K` with
`Λ₁.detDivisor ≤ (Λ.sublatticeOfBasis B hB).detDivisor` pointwise. -/
theorem exists_sublattice_detDivisor_ge_of_mono
    (hdim : ∀ y : C, coheight y ≤ 1) {r s : ℕ}
    (Λ₁ : BundleLattice C s) (Λ : BundleLattice C r)
    (φ : Λ₁.toSheaf ⟶ Λ.toSheaf) [Mono φ] :
    ∃ (B : Matrix (Fin r) (Fin s) C.functionField) (hB : Function.Injective B.mulVec),
      Λ₁.detDivisor ≤ (Λ.sublatticeOfBasis B hB).detDivisor := by
  classical
  let U₀ : C.Opens := openComplFinset hdim Λ₁.finite_nonunimodular.toFinset
  have hU₀_ne : Nonempty U₀ := by
    refine ⟨⟨genericPoint C, (mem_openComplFinset_iff hdim _ _).mpr fun x _ h ↦ ?_⟩⟩
    have hco : coheight (genericPoint C) = 0 :=
      Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
    have hx1 : coheight (x : C) = 1 := x.property
    rw [h, hco] at hx1
    exact zero_ne_one hx1
  have hU₀ : ∀ x : CodimensionOnePoint C, (x : C) ∈ U₀ →
      IsUnimodularAt ((1 : GL (Fin s) C.functionField)⁻¹ * Λ₁.frame x) x := fun x hx ↦ by
    rw [inv_one, one_mul]
    by_contra h
    exact (mem_openComplFinset_iff hdim _ _).mp hx x
      (Λ₁.finite_nonunimodular.mem_toFinset.mpr h) rfl
  let B : Matrix (Fin r) (Fin s) C.functionField :=
    fun i j ↦ Λ.sectionVec U₀
      (Scheme.Modules.Hom.app φ U₀ (Λ₁.frameColSection 1 hU₀ j)) i
  have hφ_vec : ∀ (V : C.Opens) [Nonempty V] (t : Γ(Λ₁.toSheaf, V)),
      Λ.sectionVec V (Scheme.Modules.Hom.app φ V t) = B *ᵥ Λ₁.sectionVec V t := by
    intro V _ t
    have hne : Nonempty (V ⊓ U₀ : C.Opens) :=
      ⟨⟨genericPoint C,
        ((genericPoint_spec C).mem_open_set_iff V.isOpen).mpr
          ⟨‹Nonempty V›.some.1, Set.mem_univ _, ‹Nonempty V›.some.2⟩,
        ((genericPoint_spec C).mem_open_set_iff U₀.isOpen).mpr
          ⟨hU₀_ne.some.1, Set.mem_univ _, hU₀_ne.some.2⟩⟩⟩
    have hVU₀ : ∀ x : CodimensionOnePoint C, (x : C) ∈ V ⊓ U₀ →
        IsUnimodularAt ((1 : GL (Fin s) C.functionField)⁻¹ * Λ₁.frame x) x :=
      fun x hx ↦ hU₀ x hx.2
    let t' : Γ(Λ₁.toSheaf, V ⊓ U₀) := Λ₁.toSheaf.presheaf.map (homOfLE inf_le_left).op t
    obtain ⟨a, ha⟩ := (Λ₁.sectionsEquivOfFrame (fun z _ ↦ hdim z) 1 hVU₀).surjective t'
    have ht'_vec :
        Λ₁.sectionVec (V ⊓ U₀) t' = fun j ↦ C.germToFunctionField (V ⊓ U₀) (a j) := by
      rw [← ha, sectionsEquivOfFrame_apply, sectionVec_sum]
      ext j
      simp only [Finset.sum_apply, sectionVec_smul, Pi.smul_apply, smul_eq_mul,
        sectionVec_frameColSection, Units.val_one, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hcol_res : ∀ j : Fin s,
        Λ₁.toSheaf.presheaf.map (homOfLE inf_le_right : V ⊓ U₀ ⟶ U₀).op
          (Λ₁.frameColSection 1 hU₀ j) = Λ₁.frameColSection 1 hVU₀ j := fun j ↦
      Λ₁.sectionVec_injective (V ⊓ U₀) (by
        rw [Λ₁.sectionVec_map, Λ₁.sectionVec_frameColSection,
          Λ₁.sectionVec_frameColSection])
    have hnat {W₁ W₂ : C.Opens} (i : W₂ ⟶ W₁) (u : Γ(Λ₁.toSheaf, W₁)) :
        Scheme.Modules.Hom.app φ W₂ (Λ₁.toSheaf.presheaf.map i.op u) =
          Λ.toSheaf.presheaf.map i.op (Scheme.Modules.Hom.app φ W₁ u) :=
      φ.mapPresheaf.naturality_apply i.op u
    rw [← Λ.sectionVec_map (homOfLE inf_le_left : V ⊓ U₀ ⟶ V),
      ← hnat (homOfLE inf_le_left),
      ← Λ₁.sectionVec_map (homOfLE inf_le_left : V ⊓ U₀ ⟶ V)]
    change Λ.sectionVec (V ⊓ U₀) (Scheme.Modules.Hom.app φ (V ⊓ U₀) t') =
      B *ᵥ Λ₁.sectionVec (V ⊓ U₀) t'
    rw [ht'_vec, ← ha, sectionsEquivOfFrame_apply, map_sum, sectionVec_sum]
    ext i
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Scheme.Modules.Hom.app_smul, sectionVec_smul, Pi.smul_apply, smul_eq_mul, ← hcol_res j,
      hnat (homOfLE inf_le_right), Λ.sectionVec_map, mul_comm]
  have hB : Function.Injective B.mulVec := by
    intro w₁ w₂ hw
    suffices h0 : ∀ w : Fin s → C.functionField, B *ᵥ w = 0 → w = 0 by
      have hd : B *ᵥ (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, hw, sub_self]
      exact sub_eq_zero.mp (h0 _ hd)
    intro w hBw
    by_contra hw0
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin s, w j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    have : Nonempty (Fin s) := ⟨j₀⟩
    let badPts : Finset (CodimensionOnePoint C) :=
      Λ₁.finite_nonunimodular.toFinset ∪
        Finset.univ.biUnion fun j : Fin s ↦ (finite_ord_neg (w j)).toFinset
    let V : C.Opens := openComplFinset hdim badPts
    have hV_ne : Nonempty V := by
      refine ⟨⟨genericPoint C, (mem_openComplFinset_iff hdim _ _).mpr fun x _ h ↦ ?_⟩⟩
      have hco : coheight (genericPoint C) = 0 :=
        Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
      have hx1 : coheight (x : C) = 1 := x.property
      rw [h, hco] at hx1; exact zero_ne_one hx1
    let degAt (x : CodimensionOnePoint C) : ℤ :=
      -(Finset.univ.image fun j : Fin s ↦ C.ord (((Λ₁.frame x)⁻¹.1 *ᵥ w) j) (x : C)).min'
        (Finset.univ_nonempty.image _)
    let scaleAt (x : CodimensionOnePoint C) : C.functionFieldˣ :=
      if x ∈ badPts then
        Additive.toMul
          (SchemeWeilDivisor.exists_orderAt_eq (X := C) x (max (degAt x) 0)).choose
      else 1
    have hscale_ord : ∀ x : CodimensionOnePoint C,
        ∀ j : Fin s, 0 ≤ C.ord (scaleAt x : C.functionField) (x : C) +
          C.ord (((Λ₁.frame x)⁻¹.1 *ᵥ w) j) (x : C) := fun x j ↦ by
      by_cases hx : x ∈ badPts
      · have hord_s : C.ord (scaleAt x : C.functionField) (x : C) = max (degAt x) 0 := by
          have hs :=
            (SchemeWeilDivisor.exists_orderAt_eq (X := C) x (max (degAt x) 0)).choose_spec
          simpa [scaleAt, hx, SchemeWeilDivisor.orderAt_apply] using hs
        have hmin : -degAt x ≤ C.ord (((Λ₁.frame x)⁻¹.1 *ᵥ w) j) (x : C) := by
          simp only [degAt, neg_neg]
          exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        rw [hord_s]; omega
      · simp only [scaleAt, hx, ↓reduceIte, Units.val_one, Scheme.ord_one, Pi.zero_apply, zero_add]
        have hxU : IsUnimodularAt (Λ₁.frame x) x := by
          by_contra h
          exact hx (Finset.mem_union_left _ (Λ₁.finite_nonunimodular.mem_toFinset.mpr h))
        have hwx : ∀ i : Fin s, 0 ≤ C.ord (w i) (x : C) := fun i ↦ by
          by_contra hlt
          exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ _, (finite_ord_neg (w i)).mem_toFinset.mpr hlt⟩))
        exact ord_mulVec_nonneg hxU.2 hwx j
    let L : BundleLattice C 1 :=
      { frame := fun x ↦ diagGL (fun _ ↦ scaleAt x)
        finite_nonunimodular := by
          refine badPts.finite_toSet.subset fun x hx ↦ ?_
          by_contra hnot
          have hxnot : x ∉ badPts := fun h ↦ hnot (Finset.mem_coe.mpr h)
          have h1 : diagGL (fun _ : Fin 1 ↦ scaleAt x) = 1 := by
            ext i j; fin_cases i; fin_cases j; simp [scaleAt, hxnot]
          exact hx (h1 ▸ isUnimodularAt_one x) }
    let Wmat : Matrix (Fin s) (Fin 1) C.functionField := fun i _ ↦ w i
    have hψ_mem : ∀ (U : C.Opensᵒᵖ) (t : L.toSheaf.val.obj U),
        (L.ι ≫ rationalVecMulMat Wmat).val.app U t ∈ Λ₁.submodule.toSubmodule.obj U := by
      intro U t
      induction U using Opposite.rec with | op U =>
      rw [submodule_obj_unop]
      intro x hx _
      let t' : Γ(L.toSheaf, U) := t
      have hvec : rationalVecEquiv U
          (Scheme.Modules.Hom.app (rationalVecMulMat Wmat) U
            (Scheme.Modules.Hom.app L.ι U t')) =
          Wmat *ᵥ L.sectionVec U t' :=
        rationalVecEquiv_mulMat_app Wmat U _
      change ∀ i : Fin s, 0 ≤ C.ord (((Λ₁.frame x)⁻¹.1 *ᵥ
        rationalVecEquiv U (Scheme.Modules.Hom.app (rationalVecMulMat Wmat) U
          (Scheme.Modules.Hom.app L.ι U t'))) i) (x : C)
      rw [hvec]
      set c := L.sectionVec U t' 0
      have hc : 0 ≤ C.ord ((scaleAt x : C.functionField)⁻¹ * c) (x : C) := by
        have h0 := L.sectionVec_ord_nonneg t' hx 0
        simpa [L, Matrix.mulVec, dotProduct, c] using h0
      intro i
      have hmul : ((Λ₁.frame x)⁻¹.1 *ᵥ (Wmat *ᵥ L.sectionVec U t')) i =
          ((scaleAt x : C.functionField)⁻¹ * c) *
            ((scaleAt x : C.functionField) * ((Λ₁.frame x)⁻¹.1 *ᵥ w) i) := by
        have hW : Wmat *ᵥ L.sectionVec U t' = c • w := by
          ext j; simp [Wmat, Matrix.mulVec, dotProduct, c, mul_comm]
        rw [hW, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        field_simp [Units.ne_zero (scaleAt x)]
      rw [hmul]
      rcases eq_or_ne ((scaleAt x : C.functionField)⁻¹ * c) 0 with h1 | h1
      · rw [h1, zero_mul, Scheme.ord_zero]; exact le_refl 0
      · rcases eq_or_ne (((Λ₁.frame x)⁻¹.1 *ᵥ w) i) 0 with h2 | h2
        · rw [h2, mul_zero, mul_zero, Scheme.ord_zero]; exact le_refl 0
        · rw [C.ord_mul h1 (mul_ne_zero (Units.ne_zero _) h2),
            C.ord_mul (Units.ne_zero _) h2]
          have h3 := hscale_ord x i
          omega
    let ψ : L.toSheaf ⟶ Λ₁.toSheaf :=
      Λ₁.submodule.lift (L.ι ≫ rationalVecMulMat Wmat) hψ_mem
    have hψφ : ψ ≫ φ = 0 := by
      refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
      ext t
      rcases isEmpty_or_nonempty U with hempty | hne
      · have hbot : U = ⊥ := by ext y; simpa using fun hy ↦ hempty.elim ⟨y, hy⟩
        have hsubV := subsingleton_rationalVec (C := C) (r := r) U hbot
        exact (Λ.ι_app_injective U).subsingleton.elim _ _
      · apply Λ.sectionVec_injective U
        change Λ.sectionVec U (Scheme.Modules.Hom.app φ U (Scheme.Modules.Hom.app ψ U t)) =
          Λ.sectionVec U 0
        rw [hφ_vec U, sectionVec_zero]
        have hψv : Λ₁.sectionVec U (Scheme.Modules.Hom.app ψ U t) =
            L.sectionVec U t 0 • w := by
          have hl : ψ ≫ Λ₁.ι = L.ι ≫ rationalVecMulMat Wmat :=
            SheafOfModules.Submodule.lift_ι _ _ _
          have happ : Scheme.Modules.Hom.app Λ₁.ι U (Scheme.Modules.Hom.app ψ U t) =
              Scheme.Modules.Hom.app (rationalVecMulMat Wmat) U
                (Scheme.Modules.Hom.app L.ι U t) := by
            simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using
              ConcreteCategory.congr_hom (congrArg (fun η ↦ Scheme.Modules.Hom.app η U) hl) t
          change rationalVecEquiv U
            (Scheme.Modules.Hom.app Λ₁.ι U (Scheme.Modules.Hom.app ψ U t)) = _
          rw [happ, rationalVecEquiv_mulMat_app]
          ext j
          change (Wmat *ᵥ L.sectionVec U t) j = L.sectionVec U t 0 * w j
          simp [Wmat, Matrix.mulVec, dotProduct, mul_comm]
        rw [hψv, Matrix.mulVec_smul, hBw, smul_zero]
    have hψ0 : ψ = 0 := (cancel_mono φ).mp (by simpa using hψφ)
    have hVL : ∀ x : CodimensionOnePoint C, (x : C) ∈ V →
        IsUnimodularAt ((1 : GL (Fin 1) C.functionField)⁻¹ * L.frame x) x := fun x hx ↦ by
      have hxnot : x ∉ badPts := fun hmem ↦
        (mem_openComplFinset_iff hdim _ _).mp hx x hmem rfl
      have h1 : L.frame x = 1 := by
        ext i j; fin_cases i; fin_cases j; simp [L, scaleAt, hxnot]
      simp [h1]
    let e0 : Γ(L.toSheaf, V) := L.frameColSection 1 hVL 0
    have he0_zero : Scheme.Modules.Hom.app ψ V e0 = 0 := by
      have h0 := ConcreteCategory.congr_hom
        (congrArg (fun η ↦ Scheme.Modules.Hom.app η V) hψ0) e0
      simpa using h0
    have hl : ψ ≫ Λ₁.ι = L.ι ≫ rationalVecMulMat Wmat :=
      SheafOfModules.Submodule.lift_ι _ _ _
    have happ : Scheme.Modules.Hom.app Λ₁.ι V (Scheme.Modules.Hom.app ψ V e0) =
        Scheme.Modules.Hom.app (rationalVecMulMat Wmat) V
          (Scheme.Modules.Hom.app L.ι V e0) := by
      simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom (congrArg (fun η ↦ Scheme.Modules.Hom.app η V) hl) e0
    have hw_zero : w j₀ = 0 := by
      have h1 := congrFun (congrArg (rationalVecEquiv V) happ) j₀
      rw [he0_zero, map_zero, map_zero, rationalVecEquiv_mulMat_app] at h1
      have he0_vec : L.sectionVec V e0 = fun _ ↦ 1 := by
        ext i; fin_cases i; simp [e0, sectionVec_frameColSection]
      change 0 = (Wmat *ᵥ L.sectionVec V e0) j₀ at h1
      rw [he0_vec] at h1
      simpa [Wmat, Matrix.mulVec, dotProduct] using h1.symm
    exact hj₀ hw_zero
  refine ⟨B, hB, ?_⟩
  intro x
  change WeilDivisor.coeff Λ₁.detDivisor x ≤
    WeilDivisor.coeff (Λ.sublatticeOfBasis B hB).detDivisor x
  rw [detDivisor_apply, detDivisor_apply]
  obtain ⟨Ux, hxU, hUx⟩ := Λ₁.exists_frame_open_at hdim x
  have : Nonempty Ux := ⟨⟨x, hxU⟩⟩
  have hBA_int : IsIntegralMatrix ((Λ.frame x)⁻¹.1 * B * (Λ₁.frame x).1) x := fun i j ↦ by
    let col : Γ(Λ₁.toSheaf, Ux) := Λ₁.frameColSection (Λ₁.frame x) hUx j
    have hvec := hφ_vec Ux col
    have hord := Λ.sectionVec_ord_nonneg (Scheme.Modules.Hom.app φ Ux col) hxU i
    rw [hvec, sectionVec_frameColSection, Matrix.mulVec_mulVec] at hord
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hord
  set P := (Λ.exists_col_echelon_for_lattice hB x).choose
  set h := (Λ.exists_col_echelon_for_lattice hB x).choose_spec.choose
  have hspec := (Λ.exists_col_echelon_for_lattice hB x).choose_spec.choose_spec
  have hsr : s ≤ r := by
    by_contra hgt
    have hempty : IsEmpty (PluckerIdx r s) := ⟨fun I ↦ by
      have hle := Fintype.card_le_of_injective I.emb I.emb.injective
      simp only [Fintype.card_fin] at hle; omega⟩
    exact pluckerVec_ne_zero_of_injective_mulVec hB (funext fun I ↦ hempty.elim I)
  have hPBA_int : IsIntegralMatrix (P.1 * ((Λ.frame x)⁻¹.1 * B * (Λ₁.frame x).1)) x :=
    isIntegralMatrix_mul hspec.1.1 hBA_int
  have htrans_int : IsIntegralMatrix (h⁻¹ * Λ₁.frame x).1 x := fun i j ↦ by
    have hmul : P.1 * ((Λ.frame x)⁻¹.1 * B * (Λ₁.frame x).1) =
        stdInclMatrix C.functionField r s * (h⁻¹ * Λ₁.frame x).1 := by
      calc P.1 * ((Λ.frame x)⁻¹.1 * B * (Λ₁.frame x).1)
          = (P.1 * ((Λ.frame x)⁻¹.1 * B) * h.1) * (h⁻¹ * Λ₁.frame x).1 := by
              simp [Matrix.mul_assoc]
        _ = stdInclMatrix C.functionField r s * (h⁻¹ * Λ₁.frame x).1 := by rw [hspec.2]
    have hentry : (P.1 * ((Λ.frame x)⁻¹.1 * B * (Λ₁.frame x).1))
        ⟨i.1, lt_of_lt_of_le i.2 hsr⟩ j = (h⁻¹ * Λ₁.frame x).1 i j := by
      rw [hmul, Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · simp [stdInclMatrix_apply]
      · intro k _ hki
        simp [stdInclMatrix_apply, show (⟨i.1, lt_of_lt_of_le i.2 hsr⟩ : Fin r).1 ≠ k.1 from
          fun he ↦ hki (Fin.ext he.symm)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← hentry]
    exact hPBA_int ⟨i.1, lt_of_lt_of_le i.2 hsr⟩ j
  have hdet_nonneg : 0 ≤ C.ord (h⁻¹ * Λ₁.frame x).1.det (x : C) :=
    ord_det_nonneg_of_isIntegralMatrix htrans_int
  have hdet_inv : h⁻¹.1.det = h.1.det⁻¹ := by
    have h1 : h.1.det * h⁻¹.1.det = 1 := by
      rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_right h1
  rw [Units.val_mul, Matrix.det_mul, hdet_inv,
    C.ord_mul (inv_ne_zero (det_gl_ne_zero h)) (det_gl_ne_zero _), Scheme.ord_inv] at hdet_nonneg
  change -C.ord (Λ₁.frame x).1.det (x : C) ≤ -C.ord h.1.det (x : C)
  omega

end PluckerSublattice

section SemistabilityBridge

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
  [IsNoetherian C]
  [∀ x : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (x : C))]

/-- Every constant-rank subbundle `F ↪ Λ.toSheaf` on a proper integral curve `C` over `k` with
DVR stalks is dominated in degree by the saturated sublattice `Λ.sublatticeOfBasis B hB` of
some `s`-dimensional subspace `im(B) ⊆ K^r`. -/
theorem exists_sublattice_ge_degree_of_mono {r s : ℕ} (Λ : BundleLattice C r)
    (F : FixedRank C s) (i : F.obj.obj ⟶ Λ.toSheaf) [Mono i] :
    ∃ (B : Matrix (Fin r) (Fin s) C.functionField) (hB : Function.Injective B.mulVec),
      vectorBundleDegree k F ≤ (Λ.sublatticeOfBasis B hB).latticeDegree k := by
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  obtain ⟨Λ₁, ⟨e₁⟩⟩ := exists_bundleLattice_iso hdim F
  have : Mono (e₁.inv ≫ i) := mono_comp _ _
  obtain ⟨B, hB, hle⟩ := exists_sublattice_detDivisor_ge_of_mono hdim Λ₁ Λ (e₁.inv ≫ i)
  refine ⟨B, hB, ?_⟩
  rw [vectorBundleDegree_congr k (F := Λ₁.toFixedRank hdim) e₁,
    vectorBundleDegree_toFixedRank k Λ₁, latticeDegree_def, latticeDegree_def]
  have hsub : 0 ≤ SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of k))
      ((Λ.sublatticeOfBasis B hB).detDivisor - Λ₁.detDivisor) :=
    SchemeWeilDivisor.relativeDegree_nonneg _ (sub_nonneg.mpr hle)
  rw [map_sub] at hsub
  omega

/-- **Adelic Plücker characterization of Mumford semistability**: a bundle lattice
`Λ : BundleLattice C r` defines a Mumford semistable vector bundle over `k` if and only if `0 < r`
and every `s`-dimensional subspace `im(B) ⊆ K^r` (`s > 0`) satisfies the Plücker-degree
inequality `(Λ.sublatticeOfBasis B hB).latticeDegree k * r ≤ Λ.latticeDegree k * s`. -/
theorem isMumfordSemistable_toFixedRank_iff_plucker {r : ℕ} (Λ : BundleLattice C r) :
    IsMumfordSemistable k (Λ.toFixedRank (Scheme.IsCurveOver.coheight_le_one (k := k))) ↔
      0 < r ∧ ∀ (s : ℕ), 0 < s →
        ∀ (B : Matrix (Fin r) (Fin s) C.functionField) (hB : Function.Injective B.mulVec),
          (Λ.sublatticeOfBasis B hB).latticeDegree k * (r : ℤ) ≤
            Λ.latticeDegree k * (s : ℤ) := by
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  constructor
  · rintro ⟨hr, hss⟩
    refine ⟨hr, fun s hs B hB ↦ ?_⟩
    have hmono : Mono (Λ.sublatticeOfBasisIncl B hB) := inferInstance
    have hdet := @hss s hs ((Λ.sublatticeOfBasis B hB).toFixedRank hdim)
      (Λ.sublatticeOfBasisIncl B hB) hmono
    rw [mumfordSlopeDet_def, vectorBundleDegree_toFixedRank k,
      vectorBundleDegree_toFixedRank k] at hdet
    omega
  · rintro ⟨hr, hpl⟩
    refine ⟨hr, ?_⟩
    intro s hs F i hi
    obtain ⟨B, hB, hdeg⟩ := @exists_sublattice_ge_degree_of_mono k _ C _ _ _ _ r s Λ F i hi
    have hle := hpl s hs B hB
    rw [mumfordSlopeDet_def, vectorBundleDegree_toFixedRank k Λ]
    have hmul : vectorBundleDegree k F * (r : ℤ) ≤
        (Λ.sublatticeOfBasis B hB).latticeDegree k * (r : ℤ) :=
      mul_le_mul_of_nonneg_right hdeg (Int.natCast_nonneg r)
    omega

/-- **Adelic Plücker criterion for arbitrary constant-rank vector bundles**: every
`E : FixedRank C r` on a proper integral curve `C` over `k` with DVR stalks is realized by a
`Λ : BundleLattice C r` whose Plücker-degree inequalities characterize `IsMumfordSemistable k E`. -/
theorem exists_bundleLattice_isMumfordSemistable_iff {r : ℕ} (E : FixedRank C r) :
    ∃ (Λ : BundleLattice C r) (_ : Nonempty (E.obj.obj ≅ Λ.toSheaf)),
      (IsMumfordSemistable k E ↔
        0 < r ∧ ∀ (s : ℕ), 0 < s →
          ∀ (B : Matrix (Fin r) (Fin s) C.functionField) (hB : Function.Injective B.mulVec),
            (Λ.sublatticeOfBasis B hB).latticeDegree k * (r : ℤ) ≤
              Λ.latticeDegree k * (s : ℤ)) := by
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  obtain ⟨Λ, ⟨e⟩⟩ := exists_bundleLattice_iso hdim E
  refine ⟨Λ, ⟨e⟩, ?_⟩
  rw [← isMumfordSemistable_toFixedRank_iff_plucker k Λ]
  constructor
  · rintro ⟨hr, hE⟩
    refine ⟨hr, ?_⟩
    intro s hs F i hi
    let i' : F.obj.obj ⟶ Λ.toSheaf := i
    have hi' : Mono i' := hi
    have hmono : Mono (i' ≫ e.inv) := ⟨fun f g h ↦ hi'.right_cancellation f g (by
      calc f ≫ i' = f ≫ (i' ≫ (e.inv ≫ e.hom)) := by rw [e.inv_hom_id, Category.comp_id]
        _ = (f ≫ (i' ≫ e.inv)) ≫ e.hom := by rw [Category.assoc, Category.assoc]
        _ = (g ≫ (i' ≫ e.inv)) ≫ e.hom := congrArg (· ≫ e.hom) h
        _ = g ≫ (i' ≫ (e.inv ≫ e.hom)) := by rw [Category.assoc, Category.assoc]
        _ = g ≫ i' := by rw [e.inv_hom_id, Category.comp_id])⟩
    have h := @hE s hs F (i' ≫ e.inv) hmono
    rwa [mumfordSlopeDet_congr k (F₁ := F) (F₂ := F) (E₁ := E) (E₂ := Λ.toFixedRank hdim)
      (Iso.refl F.obj.obj) e] at h
  · rintro ⟨hr, hΛ⟩
    refine ⟨hr, ?_⟩
    intro s hs F i hi
    have hmono : Mono (i ≫ e.hom) := ⟨fun f g h ↦ hi.right_cancellation f g (by
      calc f ≫ i = f ≫ (i ≫ (e.hom ≫ e.inv)) := by rw [e.hom_inv_id, Category.comp_id]
        _ = (f ≫ (i ≫ e.hom)) ≫ e.inv := by rw [Category.assoc, Category.assoc]
        _ = (g ≫ (i ≫ e.hom)) ≫ e.inv := congrArg (· ≫ e.inv) h
        _ = g ≫ (i ≫ (e.hom ≫ e.inv)) := by rw [Category.assoc, Category.assoc]
        _ = g ≫ i := by rw [e.hom_inv_id, Category.comp_id])⟩
    have h := @hΛ s hs F (i ≫ e.hom) hmono
    rwa [mumfordSlopeDet_congr k (F₁ := F) (F₂ := F) (E₁ := Λ.toFixedRank hdim) (E₂ := E)
      (Iso.refl F.obj.obj) e.symm] at h

end SemistabilityBridge

end BundleLattice

end

end TauCeti.AlgebraicGeometry.CurveBundleLattice
