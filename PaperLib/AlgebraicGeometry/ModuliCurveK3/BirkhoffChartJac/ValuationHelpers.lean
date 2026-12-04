module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianFlatLift
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Gluing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Jacobian
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Presentation
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuation-Ring Lifting and Truncated-Polynomial Helpers for Birkhoff Charts

Provides the algebraic infrastructure used in the smooth-open and node-open chart Jacobian
contradictions for the formal Birkhoff deformation of a rational comb:

1. **Valuation-ring lifting**: `exists_birkhoff_hom_to_valuationSubring` lifts any field
   specialization `q : BirkhoffAlg hr cK hcK →+* F` into a valuation subring `V ⊆ F` whenever
   `q (birkhoffT ...) ∈ V` and `R` maps into `V`, via integral dependence over the characteristic
   polynomial of multiplication matrices.
2. **Truncated polynomial conversion**: `mvToTrunc` (together with `mvToTrunc_C`, `mvToTrunc_X`,
   `mvToTrunc_map_truncC`, `mvToTrunc_surjective`, `truncPoly_one_eq`) and partial-derivative
   commutation `pderiv_map_comm`.
3. **Chart Jacobian minor extraction**: `chart_jac_zero_of_birkhoff_hom` deduces vanishing of
   all `(r - 1) × (r - 1)` chart Jacobian minors from vanishing on `birkhoffJacIdeal`.

## Main declarations

* `AlgebraicGeometry.exists_birkhoff_hom_to_valuationSubring`: lifts a specialization of
  `BirkhoffAlg` over `K` to a valuation subring `V ⊆ F` when the parameter `T` lands in `V`.
* `AlgebraicGeometry.mvToTrunc`, `AlgebraicGeometry.mvToTrunc_C`, `AlgebraicGeometry.mvToTrunc_X`,
  `AlgebraicGeometry.mvToTrunc_map_truncC`, `AlgebraicGeometry.mvToTrunc_surjective`: canonical
  surjection `MvPolynomial (Fin r) (TruncPoly k n) →+* TruncPoly (MvPolynomial (Fin r) k) n`.
* `AlgebraicGeometry.truncPoly_one_eq`: first-order decomposition in `TruncPoly A 1 = A[ε]/(ε²)`.
* `AlgebraicGeometry.pderiv_map_comm`: commutation of `MvPolynomial.pderiv` with coefficient-ring
  homomorphisms `MvPolynomial.map`.
* `AlgebraicGeometry.chart_jac_zero_of_birkhoff_hom`: vanishing of chart `(r - 1) × (r - 1)`
  Jacobian minors under a homomorphism annihilating `birkhoffJacIdeal`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

section ValuationHelpers

/-- Every root in `F` of a monic polynomial over a valuation subring `V ⊆ F` lies in `V`. -/
private theorem mem_valuationSubring_of_monic_root {F : Type*} [Field F]
    (V : ValuationSubring F) {p : V[X]} (hp : p.Monic) {x : F}
    (hx : p.eval₂ V.subtype x = 0) : x ∈ V := by
  by_contra hnot
  have hinv_mem : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hnot
  have hx0 : x ≠ 0 := fun h ↦ hnot (h ▸ V.zero_mem)
  let n := p.natDegree
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hn0
    rw [hp1, Polynomial.eval₂_one] at hx
    exact one_ne_zero hx
  have heval : p.eval₂ V.subtype x =
      x ^ n + ∑ i ∈ Finset.range n, (p.coeff i : F) * x ^ i := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      show p.coeff n = 1 from hp.leadingCoeff, map_one, one_mul, add_comm]
    rfl
  rw [heval] at hx
  have hmul := congrArg (fun z : F ↦ (x⁻¹) ^ (n - 1) * z) hx
  simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
  have hlead : (x⁻¹) ^ (n - 1) * x ^ n = x := by
    have hsplit : x ^ n = x ^ (n - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hn_pos]
    rw [hsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, one_mul]
  rw [hlead] at hmul
  have hx_eq : x = - ∑ i ∈ Finset.range n, (p.coeff i : F) * (x⁻¹) ^ (n - 1 - i) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hmul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
    have hpow : (x⁻¹) ^ (n - 1) * x ^ i = (x⁻¹) ^ (n - 1 - i) := by
      have hs : (x⁻¹) ^ (n - 1) = (x⁻¹) ^ (n - 1 - i) * (x⁻¹) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi_le]
      rw [hs, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one]
    rw [← hpow]
    ring
  apply hnot
  rw [hx_eq]
  refine V.toSubring.neg_mem (V.toSubring.sum_mem fun i _ ↦ ?_)
  exact V.toSubring.mul_mem (p.coeff i).2 (V.toSubring.pow_mem hinv_mem _)

/-- Lift a specialization `q : BirkhoffAlg hr cK hcK →+* F` to `V` when `q (birkhoffT) ∈ V`. -/
theorem exists_birkhoff_hom_to_valuationSubring {R K F : Type*}
    [CommRing R] [Field K] [Algebra R K] [Field F] {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c)
    (q : BirkhoffAlg hr (birkhoffMapConst (algebraMap R K) c)
      (IsBirkhoffConst.map (algebraMap R K) hc) →+* F)
    (V : ValuationSubring F) (fV : R →+* V)
    (hfV : ∀ a : R, (fV a : F) = q (algebraMap K _ (algebraMap R K a)))
    (ht : q (birkhoffT hr (IsBirkhoffConst.map (algebraMap R K) hc)) ∈ V) :
    ∃ qV : BirkhoffAlg hr c hc →+* V,
      ∀ x : BirkhoffAlg hr c hc,
        (qV x : F) = q (birkhoffAlgMap hr hc (algebraMap R K) x) := by
  let d := khoslaDegree r s
  let hcK := IsBirkhoffConst.map (algebraMap R K) hc
  let A_K := BirkhoffAlg hr (birkhoffMapConst (algebraMap R K) c) hcK
  let tV : V := ⟨q (birkhoffT hr hcK), ht⟩
  let v : Fin d → F := fun l ↦ q (birkhoffGen hr hcK l)
  have hv0 : v ⟨0, khoslaDegree_pos hr⟩ = 1 := by
    dsimp only [v]
    rw [birkhoffGen_zero, map_one]
  have heval_poly : ∀ (p : R[X]),
      (Polynomial.eval₂RingHom fV tV p : F) =
        q (algebraMap K[X] A_K (p.map (algebraMap R K))) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      change V.subtype (Polynomial.eval₂RingHom fV tV (p₁ + p₂)) = _
      rw [map_add, map_add, Polynomial.map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hp₁ hp₂
    | monomial n a =>
      change V.subtype (Polynomial.eval₂ fV tV (Polynomial.monomial n a)) = _
      rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.map_monomial,
        ← aeval_birkhoffT, Polynomial.aeval_monomial, map_mul, map_pow]
      change (fV a : F) * (tV : F) ^ n = _
      rw [hfV a]
  have hv_mem : ∀ i : Fin d, v i ∈ V := by
    intro i
    let B : Matrix (Fin d) (Fin d) V :=
      Matrix.of fun j l ↦ Polynomial.eval₂RingHom fV tV (c i j l)
    have hmul_vec : (Matrix.scalar (Fin d) (v i) - B.map V.subtype).mulVec v = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.map_apply, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        have hgen := congrArg q (birkhoffGen_mul (hr := hr) (hc := hcK) i j)
        rw [map_mul, map_sum] at hgen
        rw [sub_eq_zero]
        change v i * v j = ∑ l : Fin d, (B j l : F) * v l
        rw [hgen]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul]
        dsimp only [B, v]
        rw [Matrix.of_apply, heval_poly (c i j l), birkhoffMapConst_apply]
      · intro l _ hlj; simp only [hlj.symm, ↓reduceIte, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hdet0 : (Matrix.scalar (Fin d) (v i) - B.map V.subtype).det = 0 := by
      let M := Matrix.scalar (Fin d) (v i) - B.map V.subtype
      have h1 : (M.adjugate * M).mulVec v = 0 := by
        rw [← Matrix.mulVec_mulVec, hmul_vec, Matrix.mulVec_zero]
      rw [Matrix.adjugate_mul] at h1
      have h0 := congrFun h1 ⟨0, khoslaDegree_pos hr⟩
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hv0,
        mul_one, Pi.zero_apply] at h0
      exact h0
    have hroot : B.charpoly.eval₂ V.subtype (v i) = 0 := by
      change (Polynomial.eval₂RingHom V.subtype (v i)) B.charpoly = 0
      rw [Matrix.charpoly, RingHom.map_det]
      have hmat : (Polynomial.eval₂RingHom V.subtype (v i)).mapMatrix B.charmatrix =
          Matrix.scalar (Fin d) (v i) - B.map V.subtype := by
        ext a b
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix,
          Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, map_sub,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        split_ifs <;> simp
      rw [hmat, hdet0]
    exact mem_valuationSubring_of_monic_root V B.charpoly_monic hroot
  let toV : BirkhoffAlg hr c hc → V := fun x ↦
    ∑ l : Fin d, Polynomial.eval₂RingHom fV tV (x.coord l) * ⟨v l, hv_mem l⟩
  have htoV_coe : ∀ x : BirkhoffAlg hr c hc,
      (toV x : F) = q (birkhoffAlgMap hr hc (algebraMap R K) x) := fun x ↦ by
    change V.subtype (toV x) = _
    dsimp only [toV]
    rw [map_sum]
    conv_rhs => rw [birkhoffAlg_eq_sum (birkhoffAlgMap hr hc (algebraMap R K) x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, map_mul, birkhoffAlgMap_coord]
    change (Polynomial.eval₂RingHom fV tV (x.coord l) : F) * v l = _
    rw [heval_poly]
  refine ⟨{
    toFun := toV
    map_one' := Subtype.ext (by rw [htoV_coe, map_one, map_one]; rfl)
    map_mul' := fun x y ↦ Subtype.ext (by
      change (toV (x * y) : F) = V.subtype (toV x * toV y)
      rw [htoV_coe, map_mul, map_mul, map_mul]
      exact congrArg₂ (· * ·) (htoV_coe x).symm (htoV_coe y).symm)
    map_zero' := Subtype.ext (by rw [htoV_coe, map_zero, map_zero]; rfl)
    map_add' := fun x y ↦ Subtype.ext (by
      change (toV (x + y) : F) = V.subtype (toV x + toV y)
      rw [htoV_coe, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) (htoV_coe x).symm (htoV_coe y).symm) }, htoV_coe⟩

/-- Canonical homomorphism
`MvPolynomial (Fin r) (TruncPoly k n) →+* TruncPoly (MvPolynomial (Fin r) k) n`. -/
noncomputable def mvToTrunc (k : Type*) [CommRing k] (r n : ℕ) :
    MvPolynomial (Fin r) (TruncPoly k n) →+* TruncPoly (MvPolynomial (Fin r) k) n :=
  MvPolynomial.eval₂Hom (truncMap MvPolynomial.C n)
    (fun j ↦ truncC (MvPolynomial (Fin r) k) n (MvPolynomial.X j))

@[simp]
theorem mvToTrunc_C {k : Type*} [CommRing k] (r n : ℕ) (a : TruncPoly k n) :
    mvToTrunc k r n (MvPolynomial.C a) = truncMap MvPolynomial.C n a :=
  MvPolynomial.eval₂Hom_C _ _ a

@[simp]
theorem mvToTrunc_X {k : Type*} [CommRing k] (r n : ℕ) (j : Fin r) :
    mvToTrunc k r n (MvPolynomial.X j) = truncC (MvPolynomial (Fin r) k) n (MvPolynomial.X j) :=
  MvPolynomial.eval₂Hom_X' _ _ j

/-- Applying `mvToTrunc` to a polynomial with constant truncated coefficients recovers `truncC`. -/
theorem mvToTrunc_map_truncC {k : Type*} [CommRing k] {r n : ℕ}
    (g : MvPolynomial (Fin r) k) :
    mvToTrunc k r n (MvPolynomial.map (truncC k n) g) = truncC (MvPolynomial (Fin r) k) n g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.map_C, mvToTrunc_C, truncMap_truncC]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.map_X, hp, mvToTrunc_X]

/-- The canonical map `mvToTrunc k r n` is surjective. -/
theorem mvToTrunc_surjective {k : Type*} [CommRing k] (r n : ℕ) :
    Function.Surjective (mvToTrunc k r n) := by
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    obtain ⟨f₁, hf₁⟩ := hp₁
    obtain ⟨f₂, hf₂⟩ := hp₂
    exact ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂, map_add]⟩
  | monomial m g =>
    refine ⟨MvPolynomial.C (truncEps k n ^ m) * MvPolynomial.map (truncC k n) g, ?_⟩
    rw [map_mul, mvToTrunc_map_truncC]
    have hC : mvToTrunc k r n (MvPolynomial.C (truncEps k n ^ m)) =
        truncEps (MvPolynomial (Fin r) k) n ^ m := by
      simp only [mvToTrunc_C, map_pow, truncMap_truncEps]
    rw [hC, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_comm]
    rfl

/-- Every element of `TruncPoly A 1 = A[ε] / (ε ^ 2)` decomposes as
`truncC A 1 (truncToBase A 1 z) + truncEps A 1 * truncC A 1 R` for some `R : A`. -/
theorem truncPoly_one_eq {A : Type*} [CommRing A] (z : TruncPoly A 1) :
    ∃ R : A, z = truncC A 1 (truncToBase A 1 z) + truncEps A 1 * truncC A 1 R := by
  induction z using Quotient.inductionOn with
  | h p =>
    refine ⟨p.divX.coeff 0, ?_⟩
    have hsplit : p = Polynomial.C (p.coeff 0) +
        Polynomial.X * Polynomial.C (p.divX.coeff 0) +
        Polynomial.X ^ (1 + 1) * p.divX.divX := by
      have h1 := Polynomial.X_mul_divX_add p
      have h2 := Polynomial.X_mul_divX_add p.divX
      have hp : p = Polynomial.X * (Polynomial.X * p.divX.divX + Polynomial.C (p.divX.coeff 0)) +
          Polynomial.C (p.coeff 0) := by
        rw [h2]; exact h1.symm
      conv_lhs => rw [hp]
      ring
    have hmk : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X]) ^ (1 + 1)}) p =
        truncC A 1 (p.coeff 0) + truncEps A 1 * truncC A 1 (p.divX.coeff 0) := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_add, map_mul]
      have h0 : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X]) ^ (1 + 1)})
          (Polynomial.X ^ (1 + 1) * p.divX.divX) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      rw [h0, add_zero]
      rfl
    have hbase : truncToBase A 1
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X]) ^ (1 + 1)}) p) = p.coeff 0 := by
      rw [hmk, map_add, map_mul, truncToBase_truncC, truncToBase_truncEps, zero_mul, add_zero]
    change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X]) ^ (1 + 1)}) p =
      truncC A 1 (truncToBase A 1
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : A[X]) ^ (1 + 1)}) p)) +
      truncEps A 1 * truncC A 1 (p.divX.coeff 0)
    rw [hbase, hmk]

/-- Partial differentiation commutes with coefficient-ring homomorphisms on `MvPolynomial`. -/
theorem pderiv_map_comm {R S : Type*} [CommRing R] [CommRing S] {σ : Type*}
    (φ : R →+* S) (i : σ) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.map φ p) =
      MvPolynomial.map φ (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.map_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_mul, hp, map_add,
      MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, map_one]
    · simp only [hji, ↓reduceIte, map_zero]

/-- Extract `(r - 1) × (r - 1)` Jacobian minor vanishing on chart `U₀` or `U₁`. -/
theorem chart_jac_zero_of_birkhoff_hom {k E : Type*} [Field k] [CommRing E]
    {r s : ℕ} (hr : 2 ≤ r)
    {c₀ : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → k[X]}
    (hc₀ : IsBirkhoffConst r s c₀) (I : Ideal (MvPolynomial (Fin r) k))
    (eBase : BirkhoffAlg hr c₀ hc₀ ≃+* (MvPolynomial (Fin r) k ⧸ I))
    (eEmb : Fin r ↪ Fin (khoslaDegree r s))
    (heEmb : ∀ j : Fin r,
      eBase (birkhoffPres hr hc₀ (MvPolynomial.X (eEmb j))) =
        Ideal.Quotient.mk I (MvPolynomial.X j))
    (heC : ∀ a : k, eBase (algebraMap k _ a) = Ideal.Quotient.mk I (MvPolynomial.C a))
    (qE : BirkhoffAlg hr c₀ hc₀ →+* E)
    (hqE_jac : ∀ x ∈ birkhoffJacIdeal hr hc₀, qE x = 0)
    (f : Fin (r - 1) → MvPolynomial (Fin r) k) (hf : ∀ a, f a ∈ I)
    (cols : Fin (r - 1) → Fin r) :
    (Matrix.of fun a b ↦
      qE (eBase.symm (Ideal.Quotient.mk I (MvPolynomial.pderiv (cols b) (f a))))).det = 0 := by
  let πRing : MvPolynomial (Fin r) k →+* BirkhoffAlg hr c₀ hc₀ :=
    eBase.symm.toRingHom.comp (Ideal.Quotient.mk I)
  have hπ_C : ∀ a : k, πRing (MvPolynomial.C a) = algebraMap k _ a := fun a ↦ by
    change eBase.symm (Ideal.Quotient.mk I (MvPolynomial.C a)) = algebraMap k _ a
    rw [← heC a, RingEquiv.symm_apply_apply]
  let π : MvPolynomial (Fin r) k →ₐ[k] BirkhoffAlg hr c₀ hc₀ :=
    { toRingHom := πRing, commutes' := hπ_C }
  have hπ_X : ∀ j : Fin r,
      π (MvPolynomial.X j) = birkhoffPres hr hc₀ (MvPolynomial.X (eEmb j)) := fun j ↦ by
    change eBase.symm (Ideal.Quotient.mk I (MvPolynomial.X j)) = _
    rw [← heEmb j, RingEquiv.symm_apply_apply]
  have hlift : ∀ m : Fin (khoslaDegree r s), m ∉ Set.range eEmb →
      ∃ Q : MvPolynomial (Fin r) k, π Q = birkhoffPres hr hc₀ (MvPolynomial.X m) := by
    intro m _
    obtain ⟨Q, hQ⟩ :=
      Ideal.Quotient.mk_surjective (eBase (birkhoffPres hr hc₀ (MvPolynomial.X m)))
    refine ⟨Q, ?_⟩
    change eBase.symm (Ideal.Quotient.mk I Q) = _
    rw [hQ, RingEquiv.symm_apply_apply]
  have hπ_f : ∀ a, π (f a) = 0 := fun a ↦ by
    change eBase.symm (Ideal.Quotient.mk I (f a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hf a), map_zero]
  have hmem := det_jac_block_mem_birkhoffJacIdeal eEmb π hπ_X hlift f hπ_f cols
  have h0 := hqE_jac _ hmem
  rw [RingHom.map_det] at h0
  exact h0

end ValuationHelpers

end AlgebraicGeometry
